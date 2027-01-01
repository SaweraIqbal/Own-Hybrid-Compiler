"""SDD (Syntax Directed Definition) for HC.

Runs on the bottom-up parse tree and returns three things:
  1. the annotated (decorated) parse tree,
  2. the AST, every node carrying its semantic values,
  3. the semantic rules in the order they were applied.

Attributes:  synthesized -> type, val, node, names, list
             inherited   -> env (scopes), ret (expected yield type), loop
Errors are still reported by semantic.py; here a bad node gets type 'error'.
"""
from semantic import BUILTINS, NUMERIC, compatible, numeric_result, is_chain, parse_chain

# HC operator -> (usual symbol, semantic action, meaning)
OPERATORS = {
    "+:": ("+", "add / concat", "number + number gives atom or real; text + text joins them"),
    "-:": ("-", "sub", "numeric subtraction"),
    "*:": ("*", "mul", "numeric multiplication"),
    "/:": ("/", "div", "numeric division"),
    "%:": ("%", "mod", "remainder, atom operands only"),
    "^:": ("^", "pow", "power, groups right to left"),
    "==:": ("==", "eq", "equality test, result is state"),
    "!=:": ("!=", "neq", "inequality test, result is state"),
    "~=:": ("≈", "approx", "approximate equality, at least one real"),
    "<:": ("<", "lt", "less than, result is state"),
    "<=:": ("<=", "le", "less than or equal, result is state"),
    ">:": (">", "gt", "greater than, result is state"),
    ">=:": (">=", "ge", "greater than or equal, result is state"),
    "<~": ("=", "assign", "store right side into left side"),
    "@": ("[i]", "index", "element of a chain"),
    "and": ("&&", "and", "both state operands on"),
    "or": ("||", "or", "either state operand on"),
    "not": ("!", "not", "flips a state"),
    "-": ("-", "neg", "unary minus on a number"),
    "boost": ("++", "inc", "add 1 to a numeric variable"),
    "decline": ("--", "dec", "subtract 1 from a numeric variable"),
}

def _binary(head, op, left, right, check):
    return (f"{head}.node = Node('{OPERATORS[op][1]}', {left}1.node, {right}.node); "
            f"{head}.type = {check}({left}1.type, {right}.type)").replace("..", ".")

RULES = {
 "P -> Globals genesis [ ] Block": "P.node = Node('Program', Globals.list, Node('Genesis', Block.node))",
 "Globals -> Global Globals": "Globals.list = [Global.node] + Globals1.list",
 "Globals -> ε": "Globals.list = []",
 "Global -> inert ID : Type <~ E ~": "addSymbol(ID.lexeme, Type.type, constant); check compatible(Type.type, E.type); Global.node = Node('Const', E.node)",
 "Global -> formula ID [ Params ] -> Ret Block": "addSymbol(ID.lexeme, function, Params.list, Ret.type); Block.ret = Ret.type; Global.node = Node('Formula', Params.list, Block.node)",
 "Params -> ParamL": "Params.list = ParamL.list",
 "Params -> ε": "Params.list = []",
 "ParamL -> ParamL , ID : Type": "addSymbol(ID.lexeme, Type.type); ParamL.list = ParamL1.list + [Param]",
 "ParamL -> ID : Type": "addSymbol(ID.lexeme, Type.type); ParamL.list = [Param]",
 "Ret -> Type": "Ret.type = Type.type",
 "Ret -> vacuum": "Ret.type = vacuum",
 "Type -> Base": "Type.type = Base.type",
 "Type -> chain < Base , NUM >": "Type.type = chain<Base.type, NUM.val>",
 "Base -> atom": "Base.type = atom", "Base -> real": "Base.type = real",
 "Base -> text": "Base.type = text", "Base -> state": "Base.type = state",
 "Block -> shuru Stmts khatam": "enterScope(); Block.node = Node('Block', Stmts.list); exitScope()",
 "Stmts -> Stmt Stmts": "Stmts.list = [Stmt.node] + Stmts1.list",
 "Stmts -> ε": "Stmts.list = []",
 "Stmt -> mix ID MixTail ~": "for n in [ID] + MixTail.names: addSymbol(n, MixTail.type); Stmt.node = Node('Declare', MixTail.node)",
 "MixTail -> , ID NamesTail : Type": "MixTail.names = [ID] + NamesTail.names; MixTail.type = Type.type",
 "MixTail -> : Type Init": "MixTail.names = []; MixTail.type = Type.type; check compatible(Type.type, Init.type)",
 "NamesTail -> , ID NamesTail": "NamesTail.names = [ID] + NamesTail1.names",
 "NamesTail -> ε": "NamesTail.names = []",
 "Init -> <~ E": "Init.node = E.node; Init.type = E.type",
 "Init -> ε": "Init.node = null",
 "Stmt -> ID <~ E ~": "check mutable(ID) and compatible(ID.type, E.type); Stmt.node = Node('assign', Id, E.node)",
 "Stmt -> ID @ [ E ] <~ E ~": "check E1.type = atom and compatible(elem(ID.type), E2.type); Stmt.node = Node('assign', Node('index', Id, E1.node), E2.node)",
 "Stmt -> ID [ Args ] ~": "check Args against signature(ID); Stmt.node = Node('Call', Args.list)",
 "Stmt -> boost ID ~": "check ID.type is numeric; Stmt.node = Node('inc', Id)",
 "Stmt -> decline ID ~": "check ID.type is numeric; Stmt.node = Node('dec', Id)",
 "Stmt -> If": "Stmt.node = If.node",
 "If -> agar E tu Block Else": "check E.type = state; If.node = Node('If', E.node, Block.node, Else.node)",
 "Else -> warna ElseT": "Else.node = Node('Else', ElseT.node)",
 "Else -> ε": "Else.node = null",
 "ElseT -> If": "ElseT.node = If.node", "ElseT -> Block": "ElseT.node = Block.node",
 "Stmt -> jabtak E Block": "check E.type = state; Block.loop = true; Stmt.node = Node('While', E.node, Block.node)",
 "Stmt -> karo Block jabtak E ~": "Block.loop = true; check E.type = state; Stmt.node = Node('DoWhile', Block.node, E.node)",
 "Stmt -> cycle ID from E till E Block": "check E1.type = E2.type = atom; addSymbol(ID, atom, loopvar); Stmt.node = Node('For', Id, E1.node, E2.node, Block.node)",
 "Stmt -> skip ~": "check loop = true; Stmt.node = Node('Continue')",
 "Stmt -> ruko ~": "check loop = true; Stmt.node = Node('Break')",
 "Stmt -> yield Opt ~": "check compatible(ret, Opt.type); Stmt.node = Node('Return', Opt.node)",
 "Opt -> E": "Opt.node = E.node; Opt.type = E.type", "Opt -> ε": "Opt.type = vacuum",
 "Stmt -> emit ArgL ~": "check each argument is printable; Stmt.node = Node('Print', ArgL.list)",
 "Stmt -> emitln Args ~": "check each argument is printable; Stmt.node = Node('PrintLine', Args.list)",
 "Stmt -> absorb ID Index ~": "check ID is a mutable scalar or chain element; Stmt.node = Node('Input', Id, Index.node)",
 "Index -> @ [ E ]": "check E.type = atom; Index.node = E.node", "Index -> ε": "Index.node = null",
 "Stmt -> hypothesis E Msg ~": "check E.type = state; Stmt.node = Node('Assert', E.node, Msg.node)",
 "Msg -> , STR": "Msg.node = Leaf(STR)", "Msg -> ε": "Msg.node = null",
 "Args -> ArgL": "Args.list = ArgL.list", "Args -> ε": "Args.list = []",
 "ArgL -> ArgL , E": "ArgL.list = ArgL1.list + [E.node]", "ArgL -> E": "ArgL.list = [E.node]",
 "E -> E or A": _binary("E", "or", "E", "A", "logic"),
 "A -> A and C": _binary("A", "and", "A", "C", "logic"),
 "C -> C ==: R": _binary("C", "==:", "C", "R", "equality"),
 "C -> C !=: R": _binary("C", "!=:", "C", "R", "equality"),
 "C -> C ~=: R": _binary("C", "~=:", "C", "R", "approx"),
 "R -> R <: S": _binary("R", "<:", "R", "S", "relation"),
 "R -> R <=: S": _binary("R", "<=:", "R", "S", "relation"),
 "R -> R >: S": _binary("R", ">:", "R", "S", "relation"),
 "R -> R >=: S": _binary("R", ">=:", "R", "S", "relation"),
 "S -> S +: T": _binary("S", "+:", "S", "T", "plus"),
 "S -> S -: T": _binary("S", "-:", "S", "T", "arith"),
 "T -> T *: U": _binary("T", "*:", "T", "U", "arith"),
 "T -> T /: U": _binary("T", "/:", "T", "U", "arith"),
 "T -> T %: U": _binary("T", "%:", "T", "U", "integer"),
 "U -> V ^: U": "U.node = Node('pow', V.node, U1.node); U.type = arith(V.type, U1.type)",
 "V -> - V": "V.node = Node('neg', V1.node); V.type = numeric(V1.type)",
 "V -> not V": "V.node = Node('not', V1.node); V.type = logic(V1.type)",
 "F -> NUM": "F.node = Leaf(NUM); F.type = atom; F.val = NUM.lexval",
 "F -> REAL": "F.node = Leaf(REAL); F.type = real; F.val = REAL.lexval",
 "F -> STR": "F.node = Leaf(STR); F.type = text; F.val = STR.lexval",
 "F -> on": "F.node = Leaf(on); F.type = state; F.val = on",
 "F -> off": "F.node = Leaf(off); F.type = state; F.val = off",
 "F -> ID Suffix": "s = lookup(ID.lexeme); F.type and F.node come from s and Suffix (name, call or index)",
 "F -> [ E ]": "F.node = E.node; F.type = E.type; F.val = E.val",
 "F -> <| ArgL |>": "F.type = chain<common(ArgL), count(ArgL)>; F.node = Node('Chain', ArgL.list)",
 "Suffix -> [ Args ]": "Suffix.kind = call; Suffix.list = Args.list",
 "Suffix -> @ [ E ]": "Suffix.kind = index; Suffix.node = E.node",
 "Suffix -> ε": "Suffix.kind = name",
}
COPY = ["E -> A", "A -> C", "C -> R", "R -> S", "S -> T", "T -> U", "U -> V", "V -> F"]
for p in COPY:
    h, b = p.split(" -> ")
    RULES[p] = f"{h}.node = {b}.node; {h}.type = {b}.type; {h}.val = {b}.val   (copy rule)"

def rule_table(G0):
    """[number, production, semantic rule], numbered like r1..rn of the LR parsers."""
    out, k = [], 1
    for head, alts in G0.items():
        for alt in alts:
            key = f"{head} -> {' '.join(alt) or 'ε'}"
            out.append([k, key, RULES.get(key, "")]); k += 1
    return out

def node(label, *kids, type=None, val=None, info=None, line=None):
    return {"label": label, "type": type, "val": val, "info": info, "line": line,
            "kids": [k for k in kids if k]}

def show(v):
    if v is None: return None
    if v is True: return "on"
    if v is False: return "off"
    if isinstance(v, str): return '"%s"' % v
    return str(v)

def fold(op, a, b):
    """Compile-time value, only when both operands are constants."""
    if a is None or b is None: return None
    try:
        if op in ("/:", "%:") and b == 0: return None
        ints = type(a) is int and type(b) is int
        if ints and op in ("/:", "%:") and (a < 0 or b < 0): return None
        if op == "^:" and (abs(b) > 64 or abs(a) > 10**6 or (a == 0 and b < 0) or (a < 0 and type(b) is float)): return None
        f = {"+:": lambda: a + b, "-:": lambda: a - b, "*:": lambda: a * b,
             "/:": lambda: a // b if ints else a / b, "%:": lambda: a % b,
             "^:": lambda: a ** b, "==:": lambda: a == b, "!=:": lambda: a != b,
             "<:": lambda: a < b, "<=:": lambda: a <= b, ">:": lambda: a > b,
             ">=:": lambda: a >= b, "and": lambda: a and b, "or": lambda: a or b}.get(op)
        return f() if f else None
    except Exception:
        return None

def result_type(op, a, b):
    if "error" in (a, b): return "error"
    if op in ("and", "or"): return "state" if a == b == "state" else "error"
    if op in ("==:", "!=:"):
        ok = not (is_chain(a) or is_chain(b) or "vacuum" in (a, b)) and (compatible(a, b) or compatible(b, a))
        return "state" if ok else "error"
    if op == "~=:": return "state" if a in NUMERIC and b in NUMERIC and "real" in (a, b) else "error"
    if op in ("<:", "<=:", ">:", ">=:"): return "state" if a in NUMERIC and b in NUMERIC else "error"
    if op == "%:": return "atom" if a == b == "atom" else "error"
    if op == "+:" and a == b == "text": return "text"
    return numeric_result(a, b) or "error"

def analyze(tree, toks, G0):
    numbers = {key: n for n, key, _ in rule_table(G0)}
    stream = iter(toks)
    applied = []

    # ---- annotate the raw [head, kids...] tree; leaves take their token in order ----
    def wrap(raw):
        if len(raw) == 1:
            if raw[0] == "ε": return {"sym": "ε", "kids": [], "a": {}}
            t = next(stream)
            a = {"lexval": t["lexeme"]} if t["term"] in ("ID", "NUM", "REAL", "STR") else {}
            return {"sym": t["term"], "lex": t["lexeme"], "line": t["line"], "kids": [], "a": a}
        kids = [wrap(c) for c in raw[1:]]
        body = " ".join(k["sym"] for k in kids)
        return {"sym": raw[0], "kids": kids, "a": {}, "key": f"{raw[0]} -> {body}"}

    root = wrap(tree)
    scopes, funcs = [{}], {}

    def lookup(name):
        for s in reversed(scopes):
            if name in s: return s[name]
        return {"type": "error", "kind": "undeclared", "val": None}

    def add(name, typ, kind, val=None):
        scopes[-1][name] = {"type": typ, "kind": kind, "val": val}

    def line_of(p):
        if "line" in p: return p["line"]
        return next((n for n in map(line_of, p["kids"]) if n), None)

    def source(p):
        """The words of the program under this node."""
        return [p["lex"]] if "lex" in p else [w for c in p["kids"] for w in source(c)]

    def done(p):
        """Record that the rule of this parse node has been applied."""
        shown = []
        for k in ("type", "val", "names", "kind"):
            v = p["a"].get(k)
            if v is not None and v != []:
                shown.append(f"{k} = {show(v) if k == 'val' else v}")
        applied.append([len(applied) + 1, numbers.get(p["key"], ""), p["key"],
                        RULES.get(p["key"], ""), ", ".join(shown)])

    def ident(tok, info=None):
        s = lookup(tok["lex"])
        tok["a"]["type"] = s["type"]
        return node(f"Id {tok['lex']}", type=s["type"], val=s["val"], info=info or s["kind"], line=tok["line"])

    def items(p):
        """Flatten the list non-terminals into AST node lists."""
        out = visit(p)
        return out if isinstance(out, list) else []

    def signature(head):
        """First pass over Globals so that formulas can be called before their definition."""
        if head["sym"] != "Globals" or len(head["kids"]) < 2: return
        g = head["kids"][0]
        if g["kids"][0]["sym"] == "formula":
            ret = g["kids"][6]["kids"][0]
            typ = "vacuum" if ret["sym"] == "vacuum" else type_text(ret)
            funcs[g["kids"][1]["lex"]] = typ
        signature(head["kids"][1])

    def type_text(t):
        k = t["kids"]
        if len(k) == 1: return k[0]["kids"][0]["sym"]
        return f"chain<{k[2]['kids'][0]['sym']},{k[4]['lex']}>"

    def call(name_tok, args):
        name = name_tok["lex"]
        if name in BUILTINS:
            typ = BUILTINS[name]["ret"]
            if typ == "same": typ = args[0]["type"] if args else "error"
        else:
            typ = funcs.get(name, "error")
        return node(f"Call {name}", *args, type=typ, line=name_tok["line"],
                    info="built-in" if name in BUILTINS else "formula call")

    def index(name_tok, i):
        s = lookup(name_tok["lex"])
        elem = parse_chain(s["type"])[0] if parse_chain(s["type"]) else "error"
        return node("index @", ident(name_tok), i, type=elem, info="chain element", line=name_tok["line"])

    def visit(p):
        k, key, a, head = p["kids"], p["key"], p["a"], p["sym"]
        body = key.split(" -> ")[1]
        ln = line_of(p)
        result = None

        if head == "P":
            signature(k[0])
            glob = items(k[0])
            result = node("Program", *glob, node("Genesis", visit(k[4]), info="entry point"), info="whole source", line=ln)
        elif head in ("Globals", "Stmts"):
            if body == "ε": result = []
            else:
                first = visit(k[0]); result = [first] + items(k[1])
        elif head == "Global" and k[0]["sym"] == "inert":
            typ = visit(k[3]); value = visit(k[5])
            ok = value["type"] != "error" and (compatible(typ, value["type"]) or
                 (parse_chain(typ) and parse_chain(value["type"]) and parse_chain(typ)[1] == parse_chain(value["type"])[1]
                  and compatible(parse_chain(typ)[0], parse_chain(value["type"])[0])))
            val = value["val"] if ok else None
            if val is not None and typ == "real": val = float(val)
            add(k[1]["lex"], typ, "constant", val)
            a.update(type=typ, val=val)
            result = node(f"Const {k[1]['lex']}", value, type=typ, val=val, info="read only", line=ln)
        elif head == "Global":
            ret = visit(k[6])
            add(k[1]["lex"], ret, "function")
            scopes.append({})
            params = items(k[3])
            block = visit(k[7])
            scopes.pop()
            a["type"] = ret
            result = node(f"Formula {k[1]['lex']}", *params, block, type=ret, info="returns " + ret, line=ln)
        elif head in ("Params", "Args"):
            result = [] if body == "ε" else items(k[0])
        elif head == "ParamL":
            prev = items(k[0]) if k[0]["sym"] == "ParamL" else []
            name, typ = k[-3], visit(k[-1])
            add(name["lex"], typ, "parameter")
            result = prev + [node(f"Param {name['lex']}", type=typ, line=name["line"])]
        elif head == "ArgL":
            prev = items(k[0]) if len(k) == 3 else []
            result = prev + [visit(k[-1])]
        elif head in ("Ret", "Type", "Base"):
            if head == "Base": result = k[0]["sym"]
            elif body == "vacuum": result = "vacuum"
            elif len(k) == 1: result = visit(k[0])
            else: result = f"chain<{visit(k[2])},{k[4]['lex']}>"
            a["type"] = result
        elif head == "Block":
            scopes.append({})
            result = node("Block", *items(k[1]), info="new scope", line=ln)
            scopes.pop()
        elif head == "NamesTail":
            result = [] if body == "ε" else [k[1]] + visit(k[2])
            a["names"] = [t["lex"] for t in result]
        elif head == "MixTail":
            if k[0]["sym"] == ",":
                more = [k[1]] + visit(k[2]); typ = visit(k[4]); init = None
            else:
                more = []; typ = visit(k[1]); init = visit(k[2])
            a.update(type=typ, names=[t["lex"] for t in more])
            result = (more, typ, init)
        elif head == "Init":
            result = None if body == "ε" else visit(k[1])
            if result:
                result["init"] = True
                a.update(type=result["type"], val=result["val"])
        elif head == "Stmt":
            first = k[0]["sym"]
            if first == "mix":
                more, typ, init = visit(k[2])
                decls = []
                for t in [k[1]] + more:
                    add(t["lex"], typ, "variable")
                    decls.append(node(f"Id {t['lex']}", type=typ, info="variable", line=t["line"]))
                result = node("Declare", *decls, init, type=typ, info="allocate " + typ, line=ln)
            elif first == "ID" and k[1]["sym"] == "<~":
                left = ident(k[0]); right = visit(k[2])
                result = node("assign <~", left, right, type=left["type"], info="store", line=ln)
            elif first == "ID" and k[1]["sym"] == "@":
                i = visit(k[3]); left = index(k[0], i); right = visit(k[6])
                result = node("assign <~", left, right, type=left["type"], info="store element", line=ln)
            elif first == "ID":
                result = call(k[0], items(k[2]))
            elif first in ("boost", "decline"):
                target = ident(k[1])
                result = node(f"{OPERATORS[first][1]} {first}", target, type=target["type"], info=OPERATORS[first][2], line=ln)
            elif first == "If":
                result = visit(k[0])
            elif first == "jabtak":
                cond = visit(k[1])
                result = node("While", cond, visit(k[2]), info="test, then body", line=ln)
            elif first == "karo":
                block = visit(k[1])
                result = node("DoWhile", block, visit(k[3]), info="body, then test", line=ln)
            elif first == "cycle":
                start, end = visit(k[3]), visit(k[5])
                scopes.append({})
                add(k[1]["lex"], "atom", "loop variable")
                var = ident(k[1])
                result = node("For", var, start, end, visit(k[6]), info="counted loop", line=ln)
                scopes.pop()
            elif first in ("skip", "ruko"):
                result = node("Continue" if first == "skip" else "Break", info=first, line=ln)
            elif first == "yield":
                value = visit(k[1])
                result = node("Return", value, type=value["type"] if value else "vacuum", info="yield", line=ln)
            elif first in ("emit", "emitln"):
                result = node("Print" if first == "emit" else "PrintLine", *items(k[1]), info=first, line=ln)
            elif first == "absorb":
                i = visit(k[2])
                target = index(k[1], i) if i else ident(k[1])
                result = node("Input", target, type=target["type"], info="absorb", line=ln)
            else:
                cond = visit(k[1])
                result = node("Assert", cond, visit(k[2]), info="hypothesis", line=ln)
                result["src"] = " ".join(source(k[1]))
        elif head == "If":
            cond = visit(k[1]); then = visit(k[3])
            result = node("If", cond, then, visit(k[4]), info="agar", line=ln)
        elif head == "Else":
            result = None if body == "ε" else node("Else", visit(k[1]), info="warna", line=ln)
        elif head == "ElseT":
            result = visit(k[0])
        elif head == "Opt":
            result = None if body == "ε" else visit(k[0])
            a["type"] = result["type"] if result else "vacuum"
        elif head == "Index":
            result = None if body == "ε" else visit(k[2])
        elif head == "Msg":
            result = None if body == "ε" else node(f"STR {k[1]['lex']}", type="text", line=ln)
        elif head == "Suffix":
            if body == "ε": result = ("name", None)
            elif k[0]["sym"] == "[": result = ("call", items(k[1]))
            else: result = ("index", visit(k[2]))
            a["kind"] = result[0]
        else:
            result = expression(p)
            a.update(type=result["type"], val=result["val"])
        done(p)
        return result

    def expression(p):
        k = p["kids"]
        first = k[0]["sym"]
        if p["sym"] == "F":
            t = k[0]
            if first in ("NUM", "REAL", "STR", "on", "off"):
                typ, val = {"NUM": ("atom", None), "REAL": ("real", None), "STR": ("text", None),
                            "on": ("state", True), "off": ("state", False)}[first]
                if first == "NUM": val = int(t["lex"])
                if first == "REAL": val = float(t["lex"])
                if first == "STR": val = t["lex"][1:-1]
                t["a"]["type"] = typ
                return node(f"{'Const' if first in ('on', 'off') else first} {t['lex']}", type=typ, val=val, info="literal", line=t["line"])
            if first == "ID":
                kind, extra = visit(k[1])
                if kind == "call": return call(t, extra)
                if kind == "index": return index(t, extra)
                return ident(t)
            if first == "[":
                return visit(k[1])
            elems = items(k[1])
            typ = None
            for e in elems:
                et = e["type"]
                if et == "error" or is_chain(et): typ = "error"; break
                if typ is None or compatible(et, typ): typ = et
                elif not compatible(typ, et): typ = "error"; break
            return node("Chain <| |>", *elems, type="error" if typ == "error" else f"chain<{typ},{len(elems)}>", info="array literal", line=line_of(p))
        if len(k) == 1:
            return visit(k[0])
        if first in ("-", "not"):
            v = visit(k[1]); op = k[0]
            if first == "not":
                typ = "state" if v["type"] == "state" else "error"
                val = None if v["val"] is None or typ == "error" else not v["val"]
            else:
                typ = v["type"] if v["type"] in NUMERIC else "error"
                val = None if v["val"] is None or typ == "error" else -v["val"]
            return node(f"{OPERATORS[first][1]} {first}", v, type=typ, val=val, info=OPERATORS[first][2], line=op["line"])
        left = visit(k[0]); right = visit(k[2]); op = k[1]["lex"]
        typ = result_type(op, left["type"], right["type"])
        if op == "^:" and typ == "atom" and right["val"] is not None and right["val"] < 0: typ = "real"
        val = None if typ == "error" else fold(op, left["val"], right["val"])
        sym, action, meaning = OPERATORS[op]
        return node(f"{action.split(' /')[0] if typ != 'text' else 'concat'} {op}", left, right,
                    type=typ, val=val, info=meaning, line=k[1]["line"])

    ast = visit(root)

    # ---- shape both trees for the UI ----
    def clean(n):
        return {**n, "val": show(n["val"]), "kids": [clean(c) for c in n["kids"]]}

    def decorated(p):
        a = p["a"]
        attrs = [f"{k}={show(v) if k == 'val' else v}" for k, v in a.items()
                 if v is not None and v != [] and k != "lexval"]
        if "lexval" in a: attrs.insert(0, a["lexval"])
        return {"label": p["sym"], "attrs": attrs, "leaf": not p["kids"],
                "rule": numbers.get(p.get("key")), "kids": [decorated(c) for c in p["kids"]]}

    return {"ast": clean(ast), "tree": decorated(root), "steps": applied}

