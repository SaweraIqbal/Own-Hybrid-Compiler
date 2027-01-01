"""Phase 3: Full Semantic Analyser (AST builder + Type Checker + Control-Flow Analyser) for HC."""

BASE_TYPES = {"atom", "real", "text", "state"}
NUMERIC = {"atom", "real"}
BUILTINS = {
    "length": {"params": ["chain"], "ret": "atom"},
    "root": {"params": ["number"], "ret": "real"},
    "absval": {"params": ["number"], "ret": "same"},
    "halt": {"params": ["atom"], "ret": "vacuum"},
}


def is_chain(t):
    return isinstance(t, str) and t.startswith("chain<") and t.endswith(">")


def parse_chain(t):
    """'chain<atom,3>' -> ('atom', 3)"""
    if not is_chain(t):
        return None
    inner = t[6:-1]
    parts = [p.strip() for p in inner.split(",")]
    if len(parts) != 2:
        return None
    try:
        return parts[0], int(parts[1])
    except ValueError:
        return None


def compatible(expected, actual):
    """HC implicit conversion rule: only atom -> real widening is allowed."""
    if expected == actual or "?" in (expected, actual):   # '?' = unknown after a syntax error
        return True
    if expected == "real" and actual == "atom":
        return True
    return False


def numeric_result(t1, t2):
    if t1 in NUMERIC and t2 in NUMERIC:
        return "real" if "real" in (t1, t2) else "atom"
    return None


def changed_chain_params(toks, funcs):
    """{(formula, parameter number)} of the chain parameters whose elements a formula changes.
    Chains are passed by reference, so a constant chain must not be given to them."""
    word = [t["lexeme"] for t in toks] + [""] * 3
    changed, passed, current = set(), [], None
    for i, w in enumerate(word):
        if w in ("formula", "genesis"): current = word[i + 1] if w == "formula" else None
        if current not in funcs: continue
        names = [p[0] for p in funcs[current]["params"]]
        if w not in names or not is_chain(funcs[current]["params"][names.index(w)][1]): continue
        me = (current, names.index(w))
        if word[i + 1] == "@" and word[i - 1] in ("shuru", "~", "khatam", "absorb"): changed.add(me)
        if word[i - 1] in ("[", ",") and word[i + 1] in ("]", ","):         # given to another formula
            depth, number, j = 0, 0, i - 1
            while j > 0 and not (word[j] == "[" and depth == 0):
                depth += (word[j] in ("]", "|>")) - (word[j] in ("[", "<|"))
                number += word[j] == "," and depth == 0
                j -= 1
            passed.append((me, (word[j - 1], number)))
        if word[i + 1] == "<~" and word[i - 1] in ("shuru", "~", "khatam"): changed.add(me)
    while True:
        more = {me for me, target in passed if target in changed} - changed
        if not more: return changed
        changed |= more


def analyze(toks, symbols_ok=True):
    """Run full Phase 3 semantic analysis on lexed & syntactically valid tokens.
    Returns dict: {"errors": [...], "checks": [...], "trace": [...]}.
    """
    errors = []
    trace = []
    n = len(toks)
    pos = 0

    def cur():
        return toks[pos] if pos < n else {"lexeme": "$", "term": "$", "type": "EOF", "line": toks[-1]["line"] if toks else 1, "col": 1}

    def peek(k=0):
        idx = pos + k
        return toks[idx] if 0 <= idx < n else {"lexeme": "$", "term": "$", "type": "EOF", "line": toks[-1]["line"] if toks else 1, "col": 1}

    def eat(expected_term=None):
        t = cur()
        if expected_term is not None and t["term"] != expected_term:
            raise RuntimeError(f"Expected {expected_term} got {t['term']} at line {t['line']}")
        nonlocal pos
        pos += 1
        return t

    def err(tok, msg):
        errors.append(("Semantic", tok["line"], tok["col"], msg))

    def log(tok, construct, typ, ok=True):
        if len(trace) < 400:
            trace.append([tok["line"], construct, typ or "—", "OK" if ok else "Error"])

    # Scopes & global symbol maps
    scopes = [{}]  # list of dict: name -> {"kind": ..., "type": ..., "mutable": bool, "params": ...}
    funcs = {}     # name -> {"params": [(name, type)], "ret": type, "tok": tok}

    def lookup(name):
        for s in reversed(scopes):
            if name in s:
                return s[name] if s[name]["type"] != "?" else None
        return None

    def declare(name, info):
        scopes[-1][name] = info

    # ---------- First pass: collect all global formula signatures & inert constants ----------
    def read_type_at(i):
        t = toks[i]
        if t["lexeme"] == "chain":
            j = i
            while j < n and toks[j]["lexeme"] != ">":
                j += 1
            return "".join(toks[k]["lexeme"] for k in range(i, min(j + 1, n))), j + 1
        return t["lexeme"], i + 1

    i = 0
    while i < n:
        w = toks[i]["lexeme"]
        if w == "formula" and i + 1 < n and toks[i + 1]["term"] == "ID":
            fname = toks[i + 1]["lexeme"]
            ftok = toks[i + 1]
            j = i + 3  # after '['
            params = []
            while j < n and toks[j]["lexeme"] != "]":
                if toks[j]["term"] == "ID" and j + 1 < n and toks[j + 1]["lexeme"] == ":":
                    pname = toks[j]["lexeme"]
                    ptyp, j = read_type_at(j + 2)
                    params.append((pname, ptyp, toks[j - 1]))
                else:
                    j += 1
            # skip ']' '->'
            if j < n and toks[j]["lexeme"] == "]":
                j += 1
            if j < n and toks[j]["lexeme"] == "->":
                j += 1
            ret_type, j = read_type_at(j) if j < n else ("vacuum", j)
            if fname in funcs:
                pass  # duplicate already reported by symbols()
            else:
                funcs[fname] = {"params": params, "ret": ret_type, "tok": ftok}
                scopes[0][fname] = {"kind": "Function", "type": ret_type, "mutable": False}
            i = j
        elif w == "genesis":
            break
        else:
            i += 1

    changed_params = changed_chain_params(toks, funcs)

    # ---------- Recursive-descent AST walker with type inference ----------
    in_function = None  # current formula name or None
    loop_depth = 0
    check_counts = {
        "types": 0,
        "ops": 0,
        "conditions": 0,
        "chains": 0,
        "calls": 0,
        "returns": 0,
    }

    def parse_type():
        t = cur()
        if t["lexeme"] == "chain":
            eat("chain")
            eat("<")
            base = eat()["lexeme"]
            eat(",")
            num = eat("NUM")["lexeme"]
            eat(">")
            return f"chain<{base},{num}>"
        return eat()["lexeme"]

    def parse_expr():
        return parse_or()

    def parse_or():
        left_t, left_tok = parse_and()
        while cur()["term"] == "or":
            op = eat("or")
            right_t, _ = parse_and()
            check_counts["ops"] += 1
            if left_t is not None and right_t is not None:
                if left_t != "state" or right_t != "state":
                    err(op, f"Operator 'or' requires 'state' operands, got '{left_t}' and '{right_t}'")
                    log(op, "or", "error", False)
            left_t = "state"
        return left_t, left_tok

    def parse_and():
        left_t, left_tok = parse_eq()
        while cur()["term"] == "and":
            op = eat("and")
            right_t, _ = parse_eq()
            check_counts["ops"] += 1
            if left_t is not None and right_t is not None:
                if left_t != "state" or right_t != "state":
                    err(op, f"Operator 'and' requires 'state' operands, got '{left_t}' and '{right_t}'")
                    log(op, "and", "error", False)
            left_t = "state"
        return left_t, left_tok

    def parse_eq():
        left_t, left_tok = parse_rel()
        while cur()["term"] in ("==:", "!=:", "~=:"):
            op = eat()
            right_t, _ = parse_rel()
            check_counts["ops"] += 1
            if left_t is not None and right_t is not None:
                if op["term"] == "~=:":
                    if left_t not in NUMERIC or right_t not in NUMERIC:
                        err(op, f"Operator '~=:' requires 'real' operands (with optional 'atom' widening), got '{left_t}' and '{right_t}'")
                        log(op, op["lexeme"], "error", False)
                    elif left_t == "atom" and right_t == "atom":
                        err(op, "Operator '~=:' requires at least one 'real' operand, got 'atom' and 'atom'")
                        log(op, op["lexeme"], "error", False)
                else:
                    if is_chain(left_t) or is_chain(right_t) or left_t == "vacuum" or right_t == "vacuum":
                        err(op, f"Operator '{op['lexeme']}' cannot compare '{left_t}' and '{right_t}'")
                        log(op, op["lexeme"], "error", False)
                    elif not (compatible(left_t, right_t) or compatible(right_t, left_t)):
                        err(op, f"Type mismatch in '{op['lexeme']}': cannot compare '{left_t}' with '{right_t}'")
                        log(op, op["lexeme"], "error", False)
            left_t = "state"
        return left_t, left_tok

    def parse_rel():
        left_t, left_tok = parse_add()
        while cur()["term"] in ("<:", "<=:", ">:", ">=:"):
            op = eat()
            right_t, _ = parse_add()
            check_counts["ops"] += 1
            if left_t is not None and right_t is not None:
                if left_t not in NUMERIC or right_t not in NUMERIC:
                    err(op, f"Operator '{op['lexeme']}' requires numeric operands ('atom' or 'real'), got '{left_t}' and '{right_t}'")
                    log(op, op["lexeme"], "error", False)
            left_t = "state"
        return left_t, left_tok

    def parse_add():
        left_t, left_tok = parse_mul()
        while cur()["term"] in ("+:", "-:"):
            op = eat()
            right_t, _ = parse_mul()
            check_counts["ops"] += 1
            if left_t is None or right_t is None:
                left_t = None
                continue
            if op["term"] == "+:" and left_t == "text" and right_t == "text":
                left_t = "text"
            else:
                res = numeric_result(left_t, right_t)
                if res is None:
                    err(op, f"Type mismatch in '{op['lexeme']}': incompatible operands '{left_t}' and '{right_t}'")
                    log(op, op["lexeme"], "error", False)
                    left_t = None
                else:
                    left_t = res
        return left_t, left_tok

    def eval_const(start_i, end_i):
        """Value of a constant expression, or None when it is not constant."""
        p_i = start_i
        def ec_add():
            v = ec_mul()
            while p_i < end_i and toks[p_i]["term"] in ("+:", "-:"):
                op_t = toks[p_i]["term"]; nonlocal_inc()
                r = ec_mul()
                if v is None or r is None: v = None
                else: v = v + r if op_t == "+:" else v - r
            return v
        def nonlocal_inc():
            nonlocal p_i
            p_i += 1
        def ec_mul():
            v = ec_pow()
            while p_i < end_i and toks[p_i]["term"] in ("*:", "/:", "%:"):
                op_t = toks[p_i]["term"]; nonlocal_inc()
                r = ec_pow()
                if v is None or r is None or (op_t in ("/:", "%:") and r == 0): v = None
                elif op_t == "*:": v = v * r
                elif op_t == "/:": v = (abs(v) // abs(r) * (1 if (v < 0) == (r < 0) else -1)) if (type(v) is int and type(r) is int) else v / r
                else: v = v % r
            return v
        def ec_pow():
            v = ec_unary()
            if p_i < end_i and toks[p_i]["term"] == "^:":
                nonlocal_inc()
                r = ec_pow()
                if v is None or r is None or abs(r) > 64 or abs(v) > 10**6: return None
                return v ** r
            return v
        def ec_unary():
            if p_i < end_i and toks[p_i]["term"] == "-":
                nonlocal_inc()
                v = ec_unary()
                return -v if v is not None else None
            if p_i >= end_i: return None
            tk = toks[p_i]
            if tk["term"] == "NUM": nonlocal_inc(); return int(tk["lexeme"])
            if tk["term"] == "REAL": nonlocal_inc(); return float(tk["lexeme"])
            if tk["term"] == "ID" and (p_i + 1 >= end_i or toks[p_i + 1]["term"] not in ("[", "@")):
                nonlocal_inc()
                return (lookup(tk["lexeme"]) or {}).get("val")      # an inert constant has a known value
            if tk["term"] == "[":
                nonlocal_inc()
                v = ec_add()
                if p_i < end_i and toks[p_i]["term"] == "]": nonlocal_inc()
                return v
            return None
        try:
            res_v = ec_add()
            return res_v if p_i == end_i else None
        except Exception:
            return None

    def parse_mul():
        left_t, left_tok = parse_pow()
        while cur()["term"] in ("*:", "/:", "%:"):
            op = eat()
            rhs_start = pos
            right_t, _ = parse_pow()
            if op["term"] in ("/:", "%:") and left_t in NUMERIC and right_t in NUMERIC:
                rhs_val = eval_const(rhs_start, pos)
                if rhs_val is not None and rhs_val == 0:
                    err(op, "Division by zero" if op["term"] == "/:" else "Modulo by zero")
                    log(op, op["lexeme"], "error", False)
                    left_t = None
                    continue
            check_counts["ops"] += 1
            if left_t is None or right_t is None:
                left_t = None
                continue
            if op["term"] == "%:":
                if left_t != "atom" or right_t != "atom":
                    err(op, f"Operator '%:' requires 'atom' operands, got '{left_t}' and '{right_t}'")
                    log(op, "%:", "error", False)
                    left_t = None
                else:
                    left_t = "atom"
            else:
                res = numeric_result(left_t, right_t)
                if res is None:
                    err(op, f"Type mismatch in '{op['lexeme']}': incompatible operands '{left_t}' and '{right_t}'")
                    log(op, op["lexeme"], "error", False)
                    left_t = None
                else:
                    left_t = res
        return left_t, left_tok

    def parse_pow():
        left_t, left_tok = parse_unary()
        if cur()["term"] == "^:":
            op = eat("^:")
            rhs_start = pos
            right_t, _ = parse_pow()
            power = eval_const(rhs_start, pos)
            check_counts["ops"] += 1
            if left_t is not None and right_t is not None:
                res = numeric_result(left_t, right_t)
                if res is None:
                    err(op, f"Operator '^:' requires numeric operands, got '{left_t}' and '{right_t}'")
                    log(op, "^:", "error", False)
                    return None, op
                if power is not None and power < 0:
                    res = "real"          # 2 ^: -1 is 0.5
                return res, left_tok
            return None, left_tok
        return left_t, left_tok

    def parse_unary():
        if cur()["term"] == "-":
            op = eat("-")
            t, _ = parse_unary()
            check_counts["ops"] += 1
            if t is not None and t not in NUMERIC:
                err(op, f"Unary '-' requires numeric operand ('atom' or 'real'), got '{t}'")
                log(op, "unary -", "error", False)
                return None, op
            return t, op
        if cur()["term"] == "not":
            op = eat("not")
            t, _ = parse_unary()
            check_counts["ops"] += 1
            if t is not None and t != "state":
                err(op, f"Operator 'not' requires 'state' operand, got '{t}'")
                log(op, "not", "error", False)
                return None, op
            return "state", op
        return parse_primary()

    def parse_call_args(name, tok, is_stmt=False):
        eat("[")
        args = []
        if cur()["term"] != "]":
            args.append(parse_expr())
            while cur()["term"] == ",":
                eat(",")
                args.append(parse_expr())
        eat("]")
        check_counts["calls"] += 1

        if name in BUILTINS:
            spec = BUILTINS[name]
            expected_params = spec["params"]
            if len(args) != len(expected_params):
                err(tok, f"Built-in '{name}' expects {len(expected_params)} argument(s), got {len(args)}")
                log(tok, f"{name}[...]", "error", False)
                return spec["ret"] if spec["ret"] != "same" else None
            arg_t, arg_tok = args[0]
            ep = expected_params[0]
            if arg_t is not None:
                if ep == "chain" and not is_chain(arg_t):
                    err(arg_tok, f"Built-in 'length' expects a 'chain' argument, got '{arg_t}'")
                    log(tok, f"{name}[...]", "error", False)
                elif ep == "number" and arg_t not in NUMERIC:
                    err(arg_tok, f"Built-in '{name}' expects a numeric argument ('atom' or 'real'), got '{arg_t}'")
                    log(tok, f"{name}[...]", "error", False)
                elif ep == "atom" and arg_t != "atom":
                    err(arg_tok, f"Built-in 'halt' expects 'atom' argument, got '{arg_t}'")
                    log(tok, f"{name}[...]", "error", False)
            ret = arg_t if spec["ret"] == "same" else spec["ret"]
            log(tok, f"{name}[...]", ret, True)
            return ret

        if name in funcs:
            finfo = funcs[name]
            params = finfo["params"]
            if len(args) != len(params):
                err(tok, f"Formula '{name}' expects {len(params)} argument(s), got {len(args)}")
                log(tok, f"{name}[...]", "error", False)
            else:
                for idx, ((arg_t, arg_tok), (pname, ptyp, _)) in enumerate(zip(args, params)):
                    if arg_t is not None and not compatible(ptyp, arg_t):
                        if is_chain(ptyp):
                            err(arg_tok, f"Argument {idx + 1} for '{name}' ('{pname}'): expected exact '{ptyp}', got '{arg_t}'")
                        else:
                            err(arg_tok, f"Argument {idx + 1} for '{name}' ('{pname}'): cannot pass '{arg_t}' as '{ptyp}'")
                        log(arg_tok, f"arg {idx + 1} of {name}", "error", False)
                    elif is_chain(ptyp) and (name, idx) in changed_params:
                        given = lookup(arg_tok["lexeme"]) if arg_tok["term"] == "ID" else None
                        if given and given["kind"] == "Constant":
                            err(arg_tok, f"Cannot pass constant '{arg_tok['lexeme']}' to '{name}': the formula changes its elements")
                            log(arg_tok, f"arg {idx + 1} of {name}", "error", False)
            return finfo["ret"] if finfo["ret"] != "?" else None

        info = lookup(name)
        if info is not None and info["kind"] != "Function":
            hint = f"; an element is written {name}@[...]" if is_chain(info["type"]) else ""
            err(tok, f"Cannot call '{name}': it is a {info['kind'].lower()} of type '{info['type']}', not a formula{hint}")
            log(tok, f"{name}[...]", "error", False)
        return None

    def parse_primary():
        t = cur()
        if t["term"] == "NUM":
            eat("NUM")
            return ("atom" if t["lexeme"] != "?" else None), t
        if t["term"] == "REAL":
            eat("REAL")
            return "real", t
        if t["term"] == "STR":
            eat("STR")
            return "text", t
        if t["term"] in ("on", "off"):
            eat()
            return "state", t
        if t["term"] == "[":
            eat("[")
            et, _ = parse_expr()
            eat("]")
            return et, t
        if t["term"] == "<|":
            eat("<|")
            elems = [parse_expr()]
            while cur()["term"] == ",":
                eat(",")
                elems.append(parse_expr())
            eat("|>")
            check_counts["chains"] += 1
            elem_type = None
            for et, etok in elems:
                if et is None:
                    continue
                if is_chain(et):
                    err(etok, "Nested chains are not allowed inside a chain literal")
                    return None, t
                if elem_type is None:
                    elem_type = et
                elif compatible(elem_type, et):
                    pass
                elif compatible(et, elem_type):
                    elem_type = et
                else:
                    err(etok, f"Inconsistent chain literal element: expected '{elem_type}', got '{et}'")
            if elem_type is None:
                return None, t
            return f"chain<{elem_type},{len(elems)}>", t
        if t["term"] == "ID":
            id_tok = eat("ID")
            name = id_tok["lexeme"]
            if cur()["term"] == "[":
                return parse_call_args(name, id_tok, is_stmt=False), id_tok
            if cur()["term"] == "@":
                eat("@")
                eat("[")
                idx_t, idx_tok = parse_expr()
                eat("]")
                check_counts["chains"] += 1
                info = lookup(name)
                if idx_t is not None and idx_t != "atom":
                    err(idx_tok, f"Chain index must be 'atom', got '{idx_t}'")
                if info is None:
                    return None, id_tok
                if not is_chain(info["type"]):
                    err(id_tok, f"Cannot index non-chain variable '{name}' of type '{info['type']}'")
                    return None, id_tok
                base, _ = parse_chain(info["type"])
                return base, id_tok
            info = lookup(name)
            return (info["type"] if info else None), id_tok
        # Unexpected token recovery
        eat()
        return None, t

    def parse_block(push_scope=True):
        """Parse shuru ... khatam. Returns True if every path definitely yields."""
        eat("shuru")
        if push_scope:
            scopes.append({})
        always_yields = False
        terminated = False
        reported_unreachable = False
        while cur()["term"] not in ("khatam", "$"):
            stmt_tok = cur()
            if terminated and not reported_unreachable:
                err(stmt_tok, f"Unreachable code starting at '{stmt_tok['lexeme']}'")
                log(stmt_tok, "unreachable code", "error", False)
                reported_unreachable = True
            prev_term = stmt_tok["term"]
            y = parse_stmt()
            if y:
                always_yields = True
                if in_function is not None:
                    terminated = True
            elif (prev_term in ("skip", "ruko") and loop_depth > 0) or (prev_term == "ID" and stmt_tok["lexeme"] == "halt"):
                terminated = True
        if cur()["term"] == "khatam":
            eat("khatam")
        if push_scope:
            scopes.pop()
        return always_yields

    def check_chain_literal_assign(target_type, rhs_type, tok, label):
        tc = parse_chain(target_type)
        rc = parse_chain(rhs_type)
        if tc and rc:
            t_base, t_len = tc
            r_base, r_len = rc
            check_counts["chains"] += 1
            if r_len != t_len:
                err(tok, f"Chain size mismatch in {label}: expected {t_len} element(s), got {r_len}")
                log(tok, label, "error", False)
                return False
            if not compatible(t_base, r_base):
                err(tok, f"Chain element type mismatch in {label}: expected '{t_base}', got '{r_base}'")
                log(tok, label, "error", False)
                return False
            return True
        err(tok, f"Type mismatch in {label}: cannot assign '{rhs_type}' to '{target_type}'")
        log(tok, label, "error", False)
        return False

    def parse_if():
        eat("agar")
        cond_t, cond_tok = parse_expr()
        check_counts["conditions"] += 1
        if cond_t is not None and cond_t != "state":
            err(cond_tok, f"'agar' condition must be 'state', got '{cond_t}'")
            log(cond_tok, "agar condition", "error", False)
        eat("tu")
        then_yields = parse_block()
        if cur()["term"] == "warna":
            eat("warna")
            if cur()["term"] == "agar":
                else_yields = parse_if()
            else:
                else_yields = parse_block()
            return then_yields and else_yields
        return False

    def parse_stmt():
        nonlocal loop_depth
        t = cur()
        w = t["term"]

        if w == "mix":
            eat("mix")
            names = [eat("ID")]
            while cur()["term"] == ",":
                eat(",")
                names.append(eat("ID"))
            eat(":")
            typ = parse_type()
            if cur()["term"] == "<~":
                eq = eat("<~")
                rhs_t, _ = parse_expr()
                check_counts["types"] += 1
                vname = names[0]["lexeme"]
                if rhs_t is not None:
                    if is_chain(typ):
                        check_chain_literal_assign(typ, rhs_t, eq, f"mix '{vname}'")
                    elif not compatible(typ, rhs_t):
                        err(eq, f"Type mismatch: cannot initialize '{vname}' of type '{typ}' with '{rhs_t}'")
                        log(eq, f"mix {vname} : {typ}", "error", False)
                    else:
                        log(eq, f"mix {vname} : {typ}", rhs_t, True)
            for nt in names:
                declare(nt["lexeme"], {"kind": "Variable", "type": typ, "mutable": True})
            if cur()["term"] == "~":
                eat("~")
            return False

        if w == "ID":
            id_tok = eat("ID")
            name = id_tok["lexeme"]
            if cur()["term"] == "[":
                parse_call_args(name, id_tok, is_stmt=True)
                if cur()["term"] == "~":
                    eat("~")
                return False
            if cur()["term"] == "@":
                eat("@")
                eat("[")
                idx_t, idx_tok = parse_expr()
                eat("]")
                eq = eat("<~")
                rhs_t, _ = parse_expr()
                check_counts["types"] += 1
                check_counts["chains"] += 1
                info = lookup(name)
                if idx_t is not None and idx_t != "atom":
                    err(idx_tok, f"Chain index must be 'atom', got '{idx_t}'")
                if info is not None:
                    if not is_chain(info["type"]):
                        err(id_tok, f"Cannot index non-chain variable '{name}' of type '{info['type']}'")
                    elif rhs_t is not None:
                        base, _ = parse_chain(info["type"])
                        if not compatible(base, rhs_t):
                            err(eq, f"Type mismatch: cannot assign '{rhs_t}' to '{name}@[...]' of element type '{base}'")
                            log(eq, f"{name}@[...] <~ ...", "error", False)
                        else:
                            log(eq, f"{name}@[...] <~ ...", rhs_t, True)
                if cur()["term"] == "~":
                    eat("~")
                return False
            if cur()["term"] == "<~":
                eq = eat("<~")
                rhs_t, _ = parse_expr()
                check_counts["types"] += 1
                info = lookup(name)
                if info is not None and rhs_t is not None and info["mutable"]:
                    if is_chain(info["type"]):
                        check_chain_literal_assign(info["type"], rhs_t, eq, f"assignment to '{name}'")
                    elif not compatible(info["type"], rhs_t):
                        err(eq, f"Type mismatch: cannot assign '{rhs_t}' to '{name}' of type '{info['type']}'")
                        log(eq, f"{name} <~ ...", "error", False)
                    else:
                        log(eq, f"{name} <~ ...", rhs_t, True)
                if cur()["term"] == "~":
                    eat("~")
                return False
            return False

        if w in ("boost", "decline"):
            op = eat()
            id_tok = eat("ID")
            check_counts["ops"] += 1
            info = lookup(id_tok["lexeme"])
            if info is not None and info["mutable"] and info["type"] not in NUMERIC:
                err(id_tok, f"'{op['lexeme']}' requires numeric variable ('atom' or 'real'), got '{info['type']}'")
                log(id_tok, f"{op['lexeme']} {id_tok['lexeme']}", "error", False)
            if cur()["term"] == "~":
                eat("~")
            return False

        if w == "agar":
            return parse_if()

        if w == "jabtak":
            eat("jabtak")
            cond_t, cond_tok = parse_expr()
            check_counts["conditions"] += 1
            if cond_t is not None and cond_t != "state":
                err(cond_tok, f"'jabtak' condition must be 'state', got '{cond_t}'")
                log(cond_tok, "jabtak condition", "error", False)
            loop_depth += 1
            parse_block()
            loop_depth -= 1
            return False

        if w == "karo":
            eat("karo")
            loop_depth += 1
            parse_block()
            loop_depth -= 1
            if cur()["term"] == "jabtak":
                eat("jabtak")
                cond_t, cond_tok = parse_expr()
                check_counts["conditions"] += 1
                if cond_t is not None and cond_t != "state":
                    err(cond_tok, f"'karo … jabtak' condition must be 'state', got '{cond_t}'")
                    log(cond_tok, "karo jabtak condition", "error", False)
            if cur()["term"] == "~":
                eat("~")
            return False

        if w == "cycle":
            eat("cycle")
            id_tok = eat("ID")
            eat("from")
            s_t, s_tok = parse_expr()
            eat("till")
            e_t, e_tok = parse_expr()
            check_counts["conditions"] += 1
            if s_t is not None and s_t != "atom":
                err(s_tok, f"'cycle' start value must be 'atom', got '{s_t}'")
            if e_t is not None and e_t != "atom":
                err(e_tok, f"'cycle' end value must be 'atom', got '{e_t}'")
            scopes.append({id_tok["lexeme"]: {"kind": "Loop variable", "type": "atom", "mutable": False}})
            loop_depth += 1
            parse_block(push_scope=False)
            loop_depth -= 1
            scopes.pop()
            return False

        if w in ("skip", "ruko"):
            eat()
            if cur()["term"] == "~":
                eat("~")
            return False

        if w == "yield":
            ytok = eat("yield")
            check_counts["returns"] += 1
            has_val = cur()["term"] != "~"
            val_t = None
            val_tok = ytok
            if has_val:
                val_t, val_tok = parse_expr()
            if cur()["term"] == "~":
                eat("~")
            if in_function is not None and in_function in funcs:
                ret_t = funcs[in_function]["ret"]
                if ret_t == "vacuum":
                    if has_val:
                        err(val_tok, f"Vacuum formula '{in_function}' cannot yield a value (use 'yield~')")
                        log(ytok, f"yield in {in_function}", "error", False)
                else:
                    if not has_val:
                        err(ytok, f"Formula '{in_function}' must yield a value of type '{ret_t}'")
                        log(ytok, f"yield in {in_function}", "error", False)
                    elif val_t is not None and not compatible(ret_t, val_t):
                        err(val_tok, f"Return type mismatch in '{in_function}': expected '{ret_t}', got '{val_t}'")
                        log(ytok, f"yield in {in_function}", "error", False)
                    else:
                        log(ytok, f"yield in {in_function}", val_t, True)
            return True

        if w in ("emit", "emitln"):
            etok = eat()
            if cur()["term"] != "~":
                while True:
                    arg_t, arg_tok = parse_expr()
                    if arg_t == "vacuum":
                        err(arg_tok, f"Cannot pass 'vacuum' value to '{etok['lexeme']}'")
                        log(arg_tok, etok["lexeme"], "error", False)
                    elif is_chain(arg_t):
                        err(arg_tok, f"Cannot print entire chain directly with '{etok['lexeme']}'; print elements with '@[i]'")
                        log(arg_tok, etok["lexeme"], "error", False)
                    if cur()["term"] == ",":
                        eat(",")
                    else:
                        break
            if cur()["term"] == "~":
                eat("~")
            return False

        if w == "absorb":
            atok = eat("absorb")
            id_tok = eat("ID")
            info = lookup(id_tok["lexeme"])
            has_idx = False
            if cur()["term"] == "@":
                has_idx = True
                eat("@")
                eat("[")
                idx_t, idx_tok = parse_expr()
                eat("]")
                if idx_t is not None and idx_t != "atom":
                    err(idx_tok, f"Chain index must be 'atom', got '{idx_t}'")
                if info is not None and not is_chain(info["type"]):
                    err(id_tok, f"Cannot index non-chain variable '{id_tok['lexeme']}' of type '{info['type']}'")
            elif info is not None and is_chain(info["type"]):
                err(id_tok, f"Cannot absorb into entire chain '{id_tok['lexeme']}'; read an element with '@[i]'")
            elif info is not None and info["type"] == "vacuum":
                err(id_tok, f"Cannot absorb into 'vacuum' '{id_tok['lexeme']}'")
            if cur()["term"] == "~":
                eat("~")
            return False

        if w == "hypothesis":
            htok = eat("hypothesis")
            cond_t, cond_tok = parse_expr()
            check_counts["conditions"] += 1
            if cond_t is not None and cond_t != "state":
                err(cond_tok, f"'hypothesis' condition must be 'state', got '{cond_t}'")
                log(cond_tok, "hypothesis", "error", False)
            if cur()["term"] == ",":
                eat(",")
                eat("STR")
            if cur()["term"] == "~":
                eat("~")
            return False

        eat()
        return False

    # ---------- Run top-level program ----------
    try:
        while cur()["term"] in ("inert", "formula"):
            if cur()["term"] == "inert":
                eat("inert")
                id_tok = eat("ID")
                eat(":")
                typ = parse_type()
                eq = eat("<~")
                value_start = pos
                rhs_t, _ = parse_expr()
                value = eval_const(value_start, pos) if typ in NUMERIC and rhs_t in NUMERIC else None
                check_counts["types"] += 1
                if rhs_t is not None:
                    if is_chain(typ):
                        check_chain_literal_assign(typ, rhs_t, eq, f"inert '{id_tok['lexeme']}'")
                    elif not compatible(typ, rhs_t):
                        err(eq, f"Type mismatch: cannot initialize constant '{id_tok['lexeme']}' of type '{typ}' with '{rhs_t}'")
                        log(eq, f"inert {id_tok['lexeme']} : {typ}", "error", False)
                    else:
                        log(eq, f"inert {id_tok['lexeme']} : {typ}", rhs_t, True)
                declare(id_tok["lexeme"], {"kind": "Constant", "type": typ, "mutable": False, "val": value})
                if cur()["term"] == "~":
                    eat("~")
            else:
                eat("formula")
                ftok = eat("ID")
                fname = ftok["lexeme"]
                eat("[")
                fscope = {}
                if cur()["term"] != "]":
                    while True:
                        pt = eat("ID")
                        eat(":")
                        ptyp = parse_type()
                        fscope[pt["lexeme"]] = {"kind": "Parameter", "type": ptyp, "mutable": True}
                        if cur()["term"] == ",":
                            eat(",")
                        else:
                            break
                eat("]")
                eat("->")
                ret_type = parse_type()
                if is_chain(ret_type):
                    err(ftok, f"Formula '{fname}' cannot return a chain type ('{ret_type}')")
                    log(ftok, f"formula {fname}", "error", False)
                in_function = fname
                scopes.append(fscope)
                always_yields = parse_block(push_scope=False)
                scopes.pop()
                in_function = None
                if ret_type != "vacuum" and not always_yields:
                    check_counts["returns"] += 1
                    err(ftok, f"Not all control paths in formula '{fname}' yield a value of type '{ret_type}'")
                    log(ftok, f"return path check ({fname})", "error", False)

        if cur()["term"] == "genesis":
            eat("genesis")
            eat("[")
            eat("]")
            parse_block(push_scope=True)
    except Exception as exc:
        tok = cur()
        err(tok, f"Internal semantic analysis error ({type(exc).__name__}): {exc}")

    def cat_status(label_keywords):
        bad = sum(1 for _, _, _, m in errors if any(k in m.lower() for k in label_keywords))
        return "fail" if bad else "pass", bad

    checks = [
        ("Type initialization & assignment", check_counts["types"], *cat_status(["type mismatch", "cannot initialize", "cannot assign"])),
        ("Operators & operands", check_counts["ops"], *cat_status(["operator", "unary", "boost", "decline"])),
        ("Conditions (state required)", check_counts["conditions"], *cat_status(["condition", "cycle' start", "cycle' end"])),
        ("Chains (size, element type, index)", check_counts["chains"], *cat_status(["chain", "index"])),
        ("Function calls & built-ins", check_counts["calls"], *cat_status(["expects", "argument", "built-in", "cannot call"])),
        ("Returns / yield & unreachable code", check_counts["returns"], *cat_status(["yield", "return", "control paths", "unreachable"])),
    ]
    checks_out = [
        {"name": name, "checked": cnt, "status": st, "errors": bad}
        for name, cnt, st, bad in checks
    ]

    return {
        "errors": errors,
        "checks": checks_out,
        "trace": trace,
    }
