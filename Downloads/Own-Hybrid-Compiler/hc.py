"""HC compiler: lexer, symbol table, recursive descent and LL(1). Run: python hc.py"""
import json, re, sys
sys.setrecursionlimit(20000)
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

# ---------- Phase 1: lexer ----------
KEYWORDS = set("genesis shuru khatam mix inert formula yield atom real text state vacuum chain on off agar tu warna "
               "karo jabtak cycle from till skip ruko emit emitln absorb boost decline hypothesis".split())
WORD_OPS = {"and", "or", "not"}
OPS = "<=: >=: ==: !=: ~=: +: -: *: /: %: ^: <: >: <~ @".split()
DELIMS = ["->", "<|", "|>", "~", ",", ":", "[", "]"]
BARE_OPS = {"+", "*", "/", "%", "^", "=", "!", "==", "!=", "~=", "<=", ">="}
SYMBOLS = sorted(OPS + DELIMS + ["-", "<", ">"] + list(BARE_OPS), key=len, reverse=True)
PATTERN = re.compile("|".join([
    r"(?P<comment>#\[[\s\S]*?\]#|##.*)", r"(?P<badcomment>#\[[\s\S]*)", r"(?P<space>\s+)",
    r'(?P<STR>"(?:\\[^\n]|[^"\\\n])*")', r'(?P<badstr>"(?:\\[^\n]|[^"\\\n])*)',
    r"(?P<badreal>\d+\.\d*\.\d*|\d+\.(?!\d)|(?<!\d)\.\d+)",
    r"(?P<REAL>\d+\.\d+)", r"(?P<badnum>\d+[A-Za-z_]\w*)", r"(?P<NUM>\d+)",
    r"(?P<word>[A-Za-z_]\w*)", "(?P<sym>%s)" % "|".join(map(re.escape, SYMBOLS)),
    r"(?P<bad>.)"]), re.ASCII)

MAX_ID_LEN = 64

# How recovery.py should read a symbol that is wrong in HC
REPAIR = {"(": "[", ")": "]", "{": "shuru", "}": "khatam", ";": "~", "!": "not", "=": "="}
WRONG_SYMBOL = {"(": "Round brackets '(' are not used in HC; use '['", ")": "Round brackets ')' are not used in HC; use ']'",
                "{": "'{' is not used in HC; a block opens with 'shuru'", "}": "'}' is not used in HC; a block closes with 'khatam'",
                ";": "';' is not used in HC; a statement ends with '~'", "&": "'&' is not used in HC; write 'and'",
                "|": "'|' is not used in HC; write 'or'"}
MAX_ATOM = 2 ** 63 - 1

def lex(src, stream=None):
    """stream, when given, also receives the wrong tokens, marked with 'bad', for error recovery."""
    tokens, errors, line, start, chain_state = [], [], 1, 0, 0

    def report(msg):
        errors.append(("Lexical", line, col, msg))

    for m in PATTERN.finditer(src):
        kind, val, col = m.lastgroup, m.group(), m.start() - start + 1
        term, cat, before = val, None, len(errors)
        if chain_state == 1 and val != "<" and kind not in ("space", "comment"):
            chain_state = 0
        if chain_state == 2 and val in ("~", "<~", "shuru"):
            chain_state = 0
        if kind == "word":
            if val in WORD_OPS: cat = "Operator"
            elif val in KEYWORDS: cat = "Keyword"
            else:
                term, cat = "ID", "Identifier"
                if len(val) > MAX_ID_LEN:
                    report(f"Identifier '{val[:20]}...' exceeds maximum length of {MAX_ID_LEN} characters")
            if val == "chain":
                if chain_state > 0:
                    report("Nested 'chain' type is not allowed")
                else:
                    chain_state = 1
        elif kind in ("NUM", "REAL", "STR"):
            term, cat = kind, {"NUM": "Integer", "REAL": "Real", "STR": "String"}[kind]
            if kind == "NUM" and int(val) > MAX_ATOM:
                report(f"Integer '{val}' is too big for 'atom' (largest is {MAX_ATOM})")
            if kind == "STR":
                i = 1
                while i < len(val) - 1:
                    if val[i] == "\\":
                        if val[i + 1] not in 'nt"\\':
                            report(f"Invalid escape sequence '\\{val[i + 1]}' (allowed: \\n, \\t, \\\", \\\\)")
                        i += 2
                    else:
                        i += 1
        elif kind == "sym":
            if val in ("<", ">"):
                if val == "<" and chain_state == 1:
                    cat = "Type bracket"; chain_state = 2
                elif val == ">" and chain_state == 2:
                    cat = "Type bracket"; chain_state = 0
                else:
                    report(f"'{val}' is not an operator, write '{val}:'")
            elif val == "=":
                report("Assignment is '<~' and equality is '==:' (there is no '=:' operator)")
            elif val == "!":
                report("Negation is 'not' and not-equal is '!=:' (there is no '!:' operator)")
            elif val == "-" and tokens and tokens[-1]["term"] in ("ID", "NUM", "REAL", "STR", "]"):
                report("Binary minus is '-:'")
            elif val in BARE_OPS:
                report(f"'{val}' is not an operator, write '{val}:'")
            elif val in DELIMS: cat = "Delimiter"
            else: cat = "Operator"
        elif kind.startswith("bad"):
            if kind == "badstr":
                msg = "Unclosed string literal"
            else:
                msg = {"badcomment": "Unclosed block comment",
                       "badreal": f"Invalid real literal '{val}' (digits required on both sides of '.')",
                       "badnum": f"Invalid number or name '{val}'"}.get(kind,
                       WRONG_SYMBOL.get(val, f"Unknown symbol '{val}'"))
            report(msg)
        if cat: tokens.append({"lexeme": val, "term": term, "type": cat, "line": line, "col": col})
        if stream is not None and (cat or len(errors) > before):
            tok = {"lexeme": val, "term": term, "type": cat or "Error", "line": line, "col": col}
            if len(errors) > before:
                tok["bad"] = "fixed"
                if val in REPAIR: tok["term"] = REPAIR[val]
                elif kind == "sym": tok["term"] = val + ":"
                elif kind == "badreal": tok["term"] = "REAL"
                elif kind == "badnum": tok["term"] = "ID"
                elif kind == "badstr": tok.update(term="STR", bad="unknown")
                elif kind == "badcomment": tok.update(term="BAD", bad="cut")
                elif kind == "bad": tok.update(term="BAD", bad="unknown")
                elif val == "chain": tok["bad"] = "unknown"
            stream.append(tok)
        if "\n" in val:
            line += val.count("\n"); start = m.start() + val.rindex("\n") + 1
    return tokens, errors

FLUSH = {"~", "shuru", "khatam", "mix", "inert", "agar", "jabtak", "karo", "cycle", "yield", "emit", "emitln", "absorb", "hypothesis"}

def undeclared(name, visible):
    near = recovery.suggest(name, sorted(visible)) or recovery.suggest(name, recovery.KEYWORDS)
    return f"'{name}' is not declared" + recovery.did_you_mean(near)

def symbols(toks):
    """One table per scope, each pointing to its parent (Dragon book: chained symbol tables)."""
    errors, lx = [], [t["lexeme"] for t in toks] + [""] * 4
    mk = lambda name, kind: {"name": name, "kind": kind, "parent": None, "entries": [], "sym": {}}
    glob = mk("Global", "global"); tables, scopes, pending, declared = [glob], [glob], None, set()
    builtins = {"length", "root", "absval", "halt"}
    def add(i, kind, typ, tb):
        name, line = lx[i], toks[i]["line"]
        declared.add(i)
        if kind == "Function" and name in builtins:
            errors.append(("Semantic", line, toks[i]["col"], f"Formula '{name}' cannot reuse a built-in function name"))
        if name in tb["sym"]: errors.append(("Semantic", line, toks[i]["col"], f"'{name}' is declared twice in {tb['name']}"))
        rec = {"name": name, "kind": kind, "type": typ, "line": line, "uses": []}
        tb["sym"][name] = rec; tb["entries"].append(rec)
    def type_at(j):
        if lx[j] != "chain": return lx[j]
        k = j
        while k < len(toks) and lx[k] != ">": k += 1
        if j + 4 < len(toks) and toks[j + 4]["term"] == "NUM" and int(lx[j + 4]) <= 0:
            errors.append(("Semantic", toks[j + 4]["line"], toks[j + 4]["col"], "Chain size must be a positive integer"))
        return "".join(lx[j:k + 1])
    for i, t in enumerate(toks):
        if lx[i] == "formula" and i + 1 < len(toks) and toks[i + 1]["term"] == "ID":
            k = i
            while k < len(toks) - 1 and lx[k] != "->": k += 1
            add(i + 1, "Function", type_at(k + 1), glob)
        elif lx[i] == "genesis":
            add(i, "Main function", "vacuum", glob)
    loop_stack, pending_loop, do_end = [], None, False
    pending_decls = []
    def flush_decls():
        for n_idx, d_kind, d_typ, d_tb in pending_decls:
            add(n_idx, d_kind, d_typ, d_tb)
        pending_decls.clear()
    for i, t in enumerate(toks):
        w = lx[i]
        if pending_decls and w in FLUSH:   # the name exists only after its own statement: mix a : atom <~ a~ is wrong
            flush_decls()
        if w in ("jabtak", "karo", "cycle"):
            if w == "jabtak" and do_end:
                do_end = False
            else:
                pending_loop = w
        if w == "genesis":
            pending = mk("genesis", "main")
        elif w == "shuru":
            if pending is None:
                pending = mk(f"block (line {t['line']})", "block")
            same = sum(x["name"].split(" #")[0] == pending["name"] for x in tables)
            if same: pending["name"] += f" #{same + 1}"      # two blocks opened on one line need different names
            pending["parent"] = scopes[-1]["name"]; scopes.append(pending); tables.append(pending); pending = None
            loop_stack.append(pending_loop); pending_loop = None
        elif w == "khatam" and len(scopes) > 1:
            scopes.pop()
            kind = loop_stack.pop() if loop_stack else None
            do_end = (kind == "karo")
        elif w in ("mix", "inert"):
            if w == "mix" and scopes[-1]["kind"] == "global":
                errors.append(("Semantic", t["line"], t["col"], "Global 'mix' variables are not allowed; use 'inert' or declare inside a block"))
            names, j = [], i + 1
            while j < len(toks) and (toks[j]["term"] == "ID" or lx[j] == ","):
                if lx[j] != ",": names.append(j)
                j += 1
            d_kind, d_typ = ("Constant" if w == "inert" else "Variable"), type_at(j + 1)
            for n in names:
                declared.add(n)
                pending_decls.append((n, d_kind, d_typ, scopes[-1]))
        elif w == "formula" and i + 1 < len(toks):
            pending, j = mk(f"function {lx[i + 1]}", "function"), i + 3
            while j < len(toks) and lx[j] != "]":
                if toks[j]["term"] == "ID" and lx[j + 1] == ":": add(j, "Parameter", type_at(j + 2), pending)
                j += 1
        elif w == "cycle" and i + 1 < len(toks):
            pending = mk(f"loop {lx[i + 1]} (line {t['line']})", "block"); add(i + 1, "Loop variable", "atom", pending)
        elif w == "yield":
            if not any(s["kind"] == "function" for s in scopes):
                errors.append(("Semantic", t["line"], t["col"], "'yield' is only allowed inside a formula"))
        elif w in ("skip", "ruko"):
            if not any(loop_stack):
                errors.append(("Semantic", t["line"], t["col"], f"'{w}' is only allowed inside a loop"))
        elif t["term"] == "ID" and i not in declared:
            rec = next((s["sym"][w] for s in reversed(scopes) if w in s["sym"]), None)
            is_stmt = i > 0 and lx[i - 1] in ("shuru", "~", "khatam")
            if rec:
                rec["uses"].append(t["line"])
                if rec["kind"] in ("Constant", "Loop variable"):
                    if lx[i + 1] == "<~" or lx[i + 1] == "@" and is_stmt:
                        errors.append(("Semantic", t["line"], t["col"], f"Cannot assign to {rec['kind'].lower()} '{w}'"))
                    elif i > 0 and lx[i - 1] in ("boost", "decline", "absorb"):
                        errors.append(("Semantic", t["line"], t["col"], f"Cannot modify {rec['kind'].lower()} '{w}' with '{lx[i - 1]}'"))
                elif rec["kind"] == "Function" and lx[i + 1] == "[":
                    if rec["type"] == "vacuum" and not is_stmt:
                        errors.append(("Semantic", t["line"], t["col"], f"Vacuum formula '{w}' cannot be used inside an expression"))
                    elif rec["type"] != "vacuum" and is_stmt:
                        errors.append(("Semantic", t["line"], t["col"], f"Return value of formula '{w}' ({rec['type']}) is unused"))
                elif rec["kind"] == "Function":
                    errors.append(("Semantic", t["line"], t["col"], f"'{w}' is a formula, not a variable; call it as {w}[...]"))
            elif w not in builtins:
                visible = {n for s in scopes for n in s["sym"]} - {"genesis"} | builtins
                errors.append(("Semantic", t["line"], t["col"], undeclared(w, visible)))
            elif lx[i + 1] != "[":
                errors.append(("Semantic", t["line"], t["col"], f"'{w}' is a built-in function, not a variable; call it as {w}[...]"))
            elif w != "halt" and is_stmt:
                errors.append(("Semantic", t["line"], t["col"], f"Return value of built-in '{w}' is unused"))
            elif w == "halt" and not is_stmt:
                errors.append(("Semantic", t["line"], t["col"], "'halt' returns nothing and cannot be used inside an expression"))
    flush_decls()
    dead = {t["name"] for t in tables if t["kind"] == "block" and not t["entries"]}
    parent = {t["name"]: t["parent"] for t in tables}
    out = [t for t in tables if t["name"] not in dead]
    for t in out:
        while t["parent"] in dead: t["parent"] = parent[t["parent"]]
    return [{k: t[k] for k in ("name", "kind", "parent", "entries")} for t in out], errors

# ---------- Phase 2: grammar and transformations ----------
AMBIGUOUS = "E -> E or E | E and E | E ==: E | E <: E | E +: E | E *: E | E ^: E | - E | not E | [ E ] | ID | NUM"
RAW = """P -> Globals genesis [ ] Block
Globals -> Global Globals | ε
Global -> inert ID : Type <~ E ~ | formula ID [ Params ] -> Ret Block
Params -> ParamL | ε
ParamL -> ParamL , ID : Type | ID : Type
Ret -> Type | vacuum
Type -> Base | chain < Base , NUM >
Base -> atom | real | text | state
Block -> shuru Stmts khatam
Stmts -> Stmt Stmts | ε
Stmt -> mix ID MixTail ~ | ID <~ E ~ | ID @ [ E ] <~ E ~ | ID [ Args ] ~ | boost ID ~ | decline ID ~ | If | jabtak E Block | karo Block jabtak E ~ | cycle ID from E till E Block | skip ~ | ruko ~ | yield Opt ~ | emit ArgL ~ | emitln Args ~ | absorb ID Index ~ | hypothesis E Msg ~
MixTail -> , ID NamesTail : Type | : Type Init
NamesTail -> , ID NamesTail | ε
Init -> <~ E | ε
If -> agar E tu Block Else
Else -> warna ElseT | ε
ElseT -> If | Block
Index -> @ [ E ] | ε
Opt -> E | ε
Msg -> , STR | ε
Args -> ArgL | ε
ArgL -> ArgL , E | E
E -> E or A | A
A -> A and C | C
C -> C ==: R | C !=: R | C ~=: R | R
R -> R <: S | R <=: S | R >: S | R >=: S | S
S -> S +: T | S -: T | T
T -> T *: U | T /: U | T %: U | U
U -> V ^: U | V
V -> - V | not V | F
F -> NUM | REAL | STR | on | off | ID Suffix | [ E ] | <| ArgL |>
Suffix -> [ Args ] | @ [ E ] | ε"""

def parse_grammar(text):
    g = {}
    for row in text.split("\n"):
        head, body = row.split(" -> ", 1)
        g[head] = [[] if a == "ε" else a.split() for a in body.split(" | ")]
    return g

def fresh(g, name):
    while name in g: name += "'"
    return name

def remove_left_recursion(g):
    out, notes = {}, []
    for a, alts in g.items():
        alpha = [x[1:] for x in alts if x[:1] == [a]]
        beta = [x for x in alts if x[:1] != [a]]
        if not alpha: out[a] = alts; continue
        n = fresh({**g, **out}, a + "'")
        out[a] = [b + [n] for b in beta]
        out[n] = [x + [n] for x in alpha] + [[]]
        notes.append(f"{a}: immediate left recursion removed using {n}")
    return out, notes

def left_factor(g):
    g, notes, work = dict(g), [], list(g)
    while work:
        a = work.pop(0)
        groups = {}
        for alt in g[a]: groups.setdefault(alt[0] if alt else None, []).append(alt)
        for first, group in groups.items():
            if first is None or len(group) < 2: continue
            k = 1
            while all(len(x) > k for x in group) and len({x[k] for x in group}) == 1: k += 1
            n = fresh(g, a + "'")
            g[n] = [x[k:] for x in group]
            g[a] = [x for x in g[a] if x not in group] + [group[0][:k] + [n]]
            notes.append(f"{a}: common prefix '{' '.join(group[0][:k])}' factored into {n}")
            work += [n, a]
            break
    return g, notes

G0 = parse_grammar(RAW)
G1, LR_NOTES = remove_left_recursion(G0)
G, LF_NOTES = left_factor(G1)
START = "P"

def first_of(seq, first):
    out = set()
    for s in seq:
        f = first[s] if s in G else {s}
        out |= f - {"ε"}
        if "ε" not in f: return out
    return out | {"ε"}

FIRST = {n: set() for n in G}
FOLLOW = {n: set() for n in G}
FOLLOW[START].add("$")
changed = True
while changed:
    size = sum(map(len, FIRST.values())) + sum(map(len, FOLLOW.values()))
    for a, alts in G.items():
        for alt in alts:
            FIRST[a] |= first_of(alt, FIRST)
            for i, s in enumerate(alt):
                if s in G:
                    rest = first_of(alt[i + 1:], FIRST)
                    FOLLOW[s] |= rest - {"ε"}
                    if "ε" in rest: FOLLOW[s] |= FOLLOW[a]
    changed = size != sum(map(len, FIRST.values())) + sum(map(len, FOLLOW.values()))

TABLE, CONFLICTS = {n: {} for n in G}, []
for a, alts in G.items():
    for alt in alts:
        f = first_of(alt, FIRST)
        for t in (f - {"ε"}) | (FOLLOW[a] if "ε" in f else set()):
            if t in TABLE[a]: CONFLICTS.append(f"M[{a}, {t}]")
            TABLE[a][t] = alt

def rule(a, alt): return f"{a} → {' '.join(alt) or 'ε'}"

def code_for(a):
    fn = lambda n: n.replace("'", "_p")
    lines = [f"def {fn(a)}():"]
    for alt in G[a]:
        if not alt: continue
        look = sorted(first_of(alt, FIRST) - {"ε"})
        lines.append(f"    {'if' if len(lines) == 1 else 'elif'} look in {look}:")
        lines += [f"        {fn(s)}()" + ("   # ↻ recursive call" if s == a else "") if s in G
                  else f"        match({s!r})" for s in alt]
    lines.append("    else:\n        " + ("return   # ε" if [] in G[a] else f"error({a!r})"))
    return "\n".join(lines)

def pseudo_for(a):
    """Clean notes-style pseudo-code for recursive descent."""
    lines = [f"{a}() {{"]
    branch = 0
    for alt in G[a]:
        if not alt: continue
        look = ", ".join(sorted(first_of(alt, FIRST) - {"ε"}))
        kw = "if" if branch == 0 else "else if"
        branch += 1
        lines.append(f"  {kw} (input in {{{look}}}) {{")
        for s in alt:
            if s in G:
                tag = "  // ↻ recursive call" if s == a else ""
                lines.append(f"    {s}();{tag}")
            else:
                lines.append(f"    match('{s}'); input++;")
        lines.append("  }")
    if [] in G[a]:
        lines.append("  else { return; }  // ε")
    else:
        lines.append("  else { error(); }")
    lines.append("}")
    return "\n".join(lines)

def reaches(a, target):
    seen, stack = set(), [a]
    while stack:
        for alt in G[stack.pop()]:
            for s in alt:
                if s == target: return True
                if s in G and s not in seen: seen.add(s); stack.append(s)
    return False

CALLS = {a: list(dict.fromkeys(s for alt in G[a] for s in alt if s in G)) for a in G}
RECURSIVE = {a for a in G if reaches(a, a)}

# ---------- Parsers ----------
def expected(a): return ", ".join(sorted(TABLE[a]))

def wanted(top):
    """Short description of what the LL(1) parser is waiting for."""
    if top not in G: return f"'{top}'"
    row = TABLE[top]
    if len(row) <= 8: return ", ".join(f"'{t}'" for t in sorted(row))
    if "mix" in row: return "a statement or 'khatam'"
    return "a value" if "NUM" in row and "~" not in row else "a value or '~'" if "NUM" in row else "an operator or the end of the expression ('~')"

def recursive_descent(toks):
    stream, pos, trace = [t["term"] for t in toks] + ["$"], 0, []
    call_edges = []
    call_counts = {}
    node_calls = {"main/genesis": 1}
    node_depths = {"main/genesis": 0}
    used_prods = {}
    active_stack = []
    recursive_functions = set()
    recursive_sites = set()
    max_tree_nodes = 1000
    call_tree = [{"id": 1, "name": "main/genesis", "parent": None, "depth": 0, "recursive": False}]
    total_calls = 1

    def parse(a, depth, parent_id=1):
        nonlocal pos, total_calls
        total_calls += 1
        call_id = total_calls
        is_rec_call = a in active_stack
        if len(call_tree) < max_tree_nodes:
            call_tree.append({"id": call_id, "name": a, "parent": parent_id, "depth": depth + 1, "recursive": is_rec_call})
        node_calls[a] = node_calls.get(a, 0) + 1
        if a not in node_depths:
            node_depths[a] = depth + 1
        active_stack.append(a)
        try:
            look = stream[pos]
            if look not in TABLE[a]: raise SyntaxError(f"in {a}(): expected one of {expected(a)}")
            alt = TABLE[a][look]
            used_prods.setdefault(a, [])
            if alt not in used_prods[a]:
                used_prods[a].append(alt)
            if len(trace) < 700: trace.append("│  " * depth + ("└─▶ " if depth else "") + f"{a}()   [{rule(a, alt)}]")
            for index, s in enumerate(alt):
                if s in G:
                    call_edges.append((a, s))
                    call_counts[(a, s)] = call_counts.get((a, s), 0) + 1
                    if s in active_stack:
                        recursive_functions.add(s)
                        recursive_sites.add((a, tuple(alt), index, s))
                    parse(s, depth + 1, call_id)
                elif stream[pos] == s:
                    if len(trace) < 700: trace.append("│  " * (depth + 1) + f"✓ match {toks[pos]['lexeme']}")
                    pos += 1
                else: raise SyntaxError(f"in {a}(): expected '{s}'")
        finally:
            active_stack.pop()

    try:
        parse(START, 0)
        if stream[pos] != "$": raise SyntaxError("extra input after the program")
        err = None
    except (SyntaxError, RecursionError) as e:
        err = str(e) or "input is nested too deeply"

    ordered_nodes = ["main/genesis"]
    if START not in ordered_nodes:
        ordered_nodes.append(START)
    unique_edges = [("main/genesis", START, 1, "call")]
    seen_edges = {("main/genesis", START)}
    for u, v in call_edges:
        if u not in ordered_nodes: ordered_nodes.append(u)
        if v not in ordered_nodes: ordered_nodes.append(v)
        if (u, v) not in seen_edges:
            seen_edges.add((u, v))
            kind = "self" if u == v else "call"
            unique_edges.append((u, v, call_counts[(u, v)], kind))

    input_pseudo = {}
    input_pseudo["main/genesis"] = (
        "genesis() {  // main entry\n"
        "  P();\n"
        "  if (input == '$') {\n"
        "    // parse tree is accepted\n"
        "  }\n"
        "}"
    )
    for node in ordered_nodes:
        if node == "main/genesis": continue
        alts = used_prods.get(node, G[node])
        lines = [f"{node}() {{"]
        b = 0
        for alt in alts:
            if not alt: continue
            look = ", ".join(sorted(first_of(alt, FIRST) - {"ε"}))
            kw = "if" if b == 0 else "else if"
            b += 1
            lines.append(f"  {kw} (input in {{{look}}}) {{")
            for index, s in enumerate(alt):
                if s in G:
                    tag = "  // ↻ recursive call" if (node, tuple(alt), index, s) in recursive_sites else ""
                    lines.append(f"    {s}();{tag}")
                else:
                    lines.append(f"    match('{s}'); input++;")
            lines.append("  }")
        if [] in alts or [] in G[node]:
            lines.append("  else { return; }  // ε")
        lines.append("}")
        input_pseudo[node] = "\n".join(lines)

    rd_graph = {
        "nodes": ordered_nodes,
        "depths": node_depths,
        "counts": node_calls,
        "edges": unique_edges,
        "pseudo": input_pseudo,
        "recursive": sorted(recursive_functions),
        "callTree": call_tree,
        "totalCalls": total_calls,
        "callTreeTruncated": total_calls > len(call_tree)
    }
    return trace, err, pos, rd_graph

def ll1(toks):
    stream = [t["term"] for t in toks] + ["$"]
    text = [t["lexeme"] for t in toks] + ["$"]
    stack, pos, rows = ["$", START], 0, []
    used_vars = []
    used_terms = []
    truncated = False
    while stack:
        top, look = stack[-1], stream[pos]
        record = len(rows) < 700
        if not record:
            truncated = True
        if top in G and look in TABLE[top]:
            if top not in used_vars: used_vars.append(top)
            if look not in used_terms: used_terms.append(look)
            alt = TABLE[top][look]
            if record:
                rows.append([" ".join(stack), " ".join(text[pos:pos + 8]), rule(top, alt)])
            stack.pop()
            stack += alt[::-1]
        elif top == look:
            if look not in used_terms: used_terms.append(look)
            if record:
                action = "Accepted" if top == "$" else f"pop ({text[pos]})"
                rows.append([" ".join(stack), " ".join(text[pos:pos + 8]), action])
            stack.pop()
            pos += 1
        else:
            want = wanted(top)
            if record:
                rows.append([" ".join(stack), " ".join(text[pos:pos + 8]), f"error: expected {want}"])
            return rows, f"expected {want}", min(pos, len(toks)), used_vars, used_terms, truncated
    return rows, None, pos, used_vars, used_terms, truncated

def ll1_tree(toks):
    """Build a top-down LL(1) parse tree rooted at START ('P')."""
    stream = [t["term"] for t in toks] + ["$"]
    text = [t["lexeme"] for t in toks] + ["$"]
    root = [START]
    stack = [("$", None), (START, root)]
    pos = 0
    while stack:
        top, node = stack[-1]
        look = stream[pos]
        if top in G and look in TABLE[top]:
            alt = TABLE[top][look]
            stack.pop()
            if not alt:
                node.append(["ε"])
            else:
                children = [[s] for s in alt]
                node.extend(children)
                for sym, child in reversed(list(zip(alt, children))):
                    stack.append((sym, child))
        elif top == look:
            stack.pop()
            if top != "$":
                node[0] = text[pos]
            pos += 1
        else:
            return None
    return root

def dfa(t):
    w, k = t["lexeme"], t["type"]
    if k in ("Identifier", "Integer"): to = [1] * len(w)
    elif k == "Real": to = [2 if c == "." else 3 if "." in w[:i] else 1 for i, c in enumerate(w)]
    elif k == "String": to = [1] * (len(w) - 1) + [2]
    else: to = list(range(1, len(w) + 1))
    return {"steps": [[c, to[i - 1] if i else 0, to[i]] for i, c in enumerate(w)], "accept": to[-1]}

import lr
import recovery
import semantic
import sdd
import run
import icg
import urllib.parse
STDIN = [""]
LR_P, LR_T, LR_INFO = lr.make(G0, START)

def bottom_up(toks):
    result, tree = {}, None
    for kind, (table, bad, states) in LR_T.items():
        rows, t = ([], None) if bad else lr.parse(LR_P, table, toks)
        tree = t or tree
        # Collect states visited during stack parse (if conflict-free) to show compact "Used only" table view
        used_states = []
        for r in rows:
            parts = r[0].split()
            for p in parts:
                if p.isdigit() and int(p) not in used_states:
                    used_states.append(int(p))
        result[kind] = {
            "states": states,
            "conflicts": bad,
            "rows": rows[:700],
            "usedStates": used_states[:40],
        }
    return {"lr": result, "tree": tree}

def recover(stream, errors):
    """Syntax errors and semantic errors of a broken program (see recovery.py)."""
    fixed = recovery.recover(stream)
    errors[:] = [e for e in errors if e[0] == "Lexical"] + fixed.errors
    sym = symbols(fixed.out)[1]
    known = {(e[1], e[2]) for e in sym}
    types = [e for e in semantic.analyze(fixed.out)["errors"] if (e[1], e[2]) not in known]
    return recovery.keep_real(sym + types, fixed)

def compile_source(src):
    stream = []
    toks, errors = lex(src, stream)
    table, sym_errs = symbols(toks)
    lexical_ok = not errors
    rd_trace, rows, rd_graph, used_vars, used_terms, truncated = [], [], {"nodes": [], "depths": {}, "counts": {}, "edges": [], "pseudo": {}, "recursive": []}, [], [], False
    sem_res = {"errors": [], "checks": [], "trace": []}
    syntax_ok = False
    if lexical_ok:
        rd_trace, rd_err, _, rd_graph = recursive_descent(toks)
        rows, err, pos, used_vars, used_terms, truncated = ll1(toks)
        if err:
            at = toks[pos] if pos < len(toks) else (toks[-1] if toks else {"line": 1, "col": 1, "lexeme": ""})
            errors.append(("Syntax", at["line"], at["col"], f"near '{at['lexeme']}': {err}"))
        if rd_err and (not err or "too deeply" in rd_err):
            at = toks[min(pos, len(toks) - 1)] if toks else {"line": 1, "col": 1, "lexeme": ""}
            errors.append(("Syntax (RD)", at["line"], at["col"], rd_err))
        syntax_ok = not err and not rd_err
        if syntax_ok:
            sem_res = semantic.analyze(toks)
            known = {(e[1], e[2]) for e in sym_errs}      # one mistake is reported once
            sem_res["errors"] = [e for e in sem_res["errors"] if (e[1], e[2]) not in known]
    if not syntax_ok:
        parser_errors = list(errors)
        sym_errs, sem_res["errors"] = recover(stream, errors), []
        if not errors: errors[:] = parser_errors
    bu = bottom_up(toks) if lexical_ok else {"lr": {}, "tree": None}
    ll1_tree_res = ll1_tree(toks) if (lexical_ok and syntax_ok) else None
    sdd_res = sdd.analyze(bu["tree"], toks, G0) if syntax_ok and bu["tree"] else None
    icg_res = icg.generate(sdd_res["ast"]) if sdd_res and sdd_res.get("ast") else None
    active_ll1_prods = []
    for row in rows:
        act = row[2] if len(row) > 2 else ""
        if "→" in act and act not in active_ll1_prods:
            active_ll1_prods.append(act)
    active_lr_by_kind = {}
    for k, lres in bu.get("lr", {}).items():
        prods_k, vars_k = [], []
        for row in lres.get("rows", []):
            act = row[2] if len(row) > 2 else ""
            if act.startswith("reduce "):
                rid = act.split(":", 1)[0].replace("reduce ", "").strip()
                if rid not in prods_k:
                    prods_k.append(rid)
                lhs = act.split(":", 1)[1].split("→")[0].strip() if "→" in act else ""
                if lhs and lhs not in vars_k:
                    vars_k.append(lhs)
        active_lr_by_kind[k] = {"prods": prods_k, "vars": vars_k}
    slr_act = active_lr_by_kind.get("SLR(1)", {"prods": [], "vars": []})
    active_lr_prods, active_lr_vars = slr_act["prods"], slr_act["vars"]

    # Build code-scoped grammar G_code and run LR(0), SLR(1), CLR(1), LALR(1) on it
    code_lr = None
    g_code = {}
    for rid_str in active_lr_prods:
        if rid_str.startswith("r") and rid_str[1:].isdigit():
            rid = int(rid_str[1:])
            if rid != 0 and rid < len(LR_P):
                lhs, rhs = LR_P[rid]
                g_code.setdefault(lhs, [])
                if rhs not in g_code[lhs]:
                    g_code[lhs].append(rhs)
    if g_code and START in g_code:
        try:
            cp, ct, cinfo = lr.make(g_code, START)
            clr_res = {}
            for k, (tbl, bad, st) in ct.items():
                c_rows, _ = ([], None) if bad else lr.parse(cp, tbl, toks)
                c_used = []
                for rw in c_rows:
                    for pt in rw[0].split():
                        if pt.isdigit() and int(pt) not in c_used:
                            c_used.append(int(pt))
                clr_res[k] = {"states": st, "conflicts": bad, "rows": c_rows[:700], "usedStates": c_used[:60]}
            code_lr = {"lr": clr_res, "lrInfo": cinfo, "lr0Min": _minimize_lr0(cinfo["meta"]["LR(0)"])}
        except Exception:
            code_lr = None

    # Code-based Grammar Preparation Steps (Step 1 Unambiguous, Step 2 Left-Recursion, Step 3 Determinism)
    g_code_prods = [rule(a, alt) for a, alts in g_code.items() for alt in alts] if g_code else []
    active_g0_vars = set(g_code.keys()) | set(used_vars)
    code_lr_notes = [n for n in LR_NOTES if n.split(":", 1)[0].strip() in active_g0_vars]
    code_lf_notes = [n for n in LF_NOTES if n.split(":", 1)[0].strip() in active_g0_vars]
    prec_levels = [lvl for lvl in ["E", "A", "C", "R", "S", "T", "U", "V", "F"] if lvl in active_g0_vars]
    code_prep = {
        "g0Prods": g_code_prods,
        "lrNotes": code_lr_notes,
        "lfNotes": code_lf_notes,
        "precLevels": prec_levels,
        "noleftProds": [rule(a, alt) for a in g_code if a in G1 for alt in G1[a]] + [rule(a + "'", alt) for a in g_code if a + "'" in G1 for alt in G1[a + "'"]],
    }
    for t in toks: t["dfa"] = dfa(t)
    summary = {"Total": len(toks)}
    for t in toks: summary[t["type"]] = summary.get(t["type"], 0) + 1
    return {
        "tokens": toks,
        "summary": summary,
        "symbols": table,
        "errors": errors + sym_errs + sem_res["errors"],
        "semantic": sem_res,
        "lines": src.split("\n"),
        "rd": rd_trace,
        "rdGraph": rd_graph,
        "ll1": rows[:700],
        "ll1Vars": used_vars,
        "ll1Terms": used_terms,
        "ll1Tree": ll1_tree_res,
        "truncated": truncated,
        **bu,
        "sdd": sdd_res,
        "icg": icg_res,
        "activeLl1Prods": active_ll1_prods,
        "activeLrByKind": active_lr_by_kind,
        "activeLrProds": active_lr_prods,
        "activeLrVars": active_lr_vars,
        "codeLr": code_lr,
        "codePrep": code_prep,
        "output": run.run(sdd_res["ast"], STDIN[0]) if sdd_res and not (errors or sym_errs or sem_res["errors"]) else None,
        "parsed": lexical_ok
    }

HELP = {"P": "Whole program: global items, then genesis[] shuru ... khatam", "Globals": "Zero or more global items", "Global": "Constant (inert) or function (formula)",
 "Params": "Function parameters", "ParamL": "Parameter list separated by commas", "Ret": "Return type or vacuum", "Type": "atom/real/text/state or chain<type, size>",
 "Base": "Basic types", "Block": "Statements between shuru and khatam", "Stmts": "Zero or more statements", "Stmt": "One statement (declare, assign, call, if, loops, emit...)",
 "MixTail": "Single variable with optional <~ or comma-separated variables without <~", "NamesTail": "Remaining variable names in a multi-variable mix", "Init": "Optional starting value", "If": "agar ... tu block, optional warna", "Else": "Optional warna part", "ElseT": "warna agar (else-if) or plain warna block",
 "Index": "Optional array index @[...]", "Opt": "Optional value after yield", "Msg": "Optional message of hypothesis", "Args": "Call arguments (may be empty)", "ArgL": "Arguments separated by commas",
 "E": "Expression: or (lowest priority)", "A": "and", "C": "== != ~=", "R": "< <= > >=", "S": "+ and -", "T": "* / %", "U": "^ (right to left)", "V": "Unary - and not", "F": "Numbers, text, on/off, names, calls, [ ( ) ], chain literals", "Suffix": "Call [..] or array index @[..] after a name"}

def _minimize_lr0(meta):
    items = meta["items"]
    n = len(items)
    trans = {}
    for i in range(n):
        for sym, _, to_lbl in meta["transitions"].get(i, []):
            to_i = meta["stateLabels"].index(to_lbl)
            trans[(i, sym)] = to_i
    inad = set(meta["inadequate"])
    groups = [
        [i for i in range(n) if meta["stateLabels"][i] not in inad],
        [i for i in range(n) if meta["stateLabels"][i] in inad],
    ]
    groups = [g for g in groups if g]
    changed = True
    while changed:
        changed = False
        g_of = {s: gi for gi, g in enumerate(groups) for s in g}
        new_groups = []
        for g in groups:
            buckets = {}
            for s in g:
                sig = tuple(sorted((sym, g_of[to_s]) for (ss, sym), to_s in trans.items() if ss == s))
                buckets.setdefault(sig, []).append(s)
            if len(buckets) > 1:
                changed = True
            new_groups.extend(buckets.values())
        groups = new_groups
    return {"origStates": n, "minStates": len(groups), "mergedGroups": [g for g in groups if len(g) > 1][:20]}

def grammar_info():
    show = lambda g: [f"{a} → " + " | ".join(" ".join(x) or "ε" for x in alts) for a, alts in g.items()]
    one_per_line = lambda g: [rule(a, alt) for a, alts in g.items() for alt in alts]
    null_direct = [a for a, alts in G.items() if [] in alts]
    null_indirect = [a for a in G if "ε" in FIRST[a] and a not in null_direct]
    return {"words": sorted(KEYWORDS), "ops": OPS + ["-"], "delims": DELIMS, "rules": [[a, " | ".join(" ".join(x) or "ε" for x in alts), HELP.get(a, "")] for a, alts in G0.items()], "ambiguous": AMBIGUOUS.replace("->", "→"), "layered": show(G0), "noleft": show(G1), "final": show(G),
            "g0Prods": one_per_line(G0), "ll1Prods": one_per_line(G),
            "nullableDirect": null_direct, "nullableIndirect": null_indirect,
            "lrNotes": LR_NOTES, "lfNotes": LF_NOTES, "conflicts": CONFLICTS,
            "sets": [[a, " ".join(sorted(FIRST[a])), " ".join(sorted(FOLLOW[a]))] for a in G],
            "table": {a: {t: rule(a, x) for t, x in row.items()} for a, row in TABLE.items()},
            "sddRules": sdd.rule_table(G0), "operators": [[op, *v] for op, v in sdd.OPERATORS.items()], "code": {a: code_for(a) for a in G}, "pseudo": {a: pseudo_for(a) for a in G}, "calls": CALLS, "recursive": sorted(RECURSIVE), "lrInfo": LR_INFO,
            "lr0Min": _minimize_lr0(LR_INFO["meta"]["LR(0)"])}

# ---------- 56 samples (28 Valid + 28 Error) ----------
SAMPLES = {
 # --- 28 Valid Programs ---
 "Valid: Hello World": 'emitln "salam"~',
 "Valid: Variables & Types": 'mix a : atom <~ 5~\nmix b : real <~ 2.5~\nmix flag : state <~ on~\nemitln a, " ", b, " ", flag~',
 "Valid: Multi-Declaration": 'mix x, y, z : atom~\nx <~ 10~\ny <~ 20~\nz <~ x +: y~\nemitln z~',
 "Valid: Operator Precedence": 'emitln 10 +: 20 *: 3~\nemitln [10 +: 20] *: 3~',
 "Valid: Power & Unary Minus": 'emitln 2 ^: 3 ^: 2, " ", -2 ^: 2~',
 "Valid: Common Subexpressions (DAG)": 'mix a : atom <~ 4~\nmix b : atom <~ 5~\nmix c : atom <~ [a +: b] *: [a +: b]~\nmix d : atom <~ [a +: b] +: c~\nemitln c, " ", d~',
 "Valid: Modulo & Division": 'mix p : atom <~ 29~\nmix q : atom <~ 5~\nemitln "div=", p /: q, " mod=", p %: q~',
 "Valid: Real Arithmetic": 'mix r : real <~ 3.5~\nmix area : real <~ 3.14 *: r ^: 2~\nemitln area~',
 "Valid: Text Concatenation": 'mix first : text <~ "HC "~\nmix second : text <~ "Compiler"~\nemitln first +: second~',
 "Valid: Boolean Logic": 'mix ok : state <~ not off and [on or off]~\nemitln ok~',
 "Valid: Comparisons": 'mix a : atom <~ 10~\nmix b : atom <~ 20~\nemitln a <: b, " ", a !=: b, " ", a <=: 10~',
 "Valid: Approx Equal (~=:)": 'mix x : real <~ 1.0000000001~\nmix y : real <~ 1.0~\nemitln x ~=: y~',
 "Valid: Interactive Input": 'mix age : atom~\nabsorb age~\nemitln age +: 1~',
 "Valid: If-Else Branch": 'mix n : atom <~ 7~\nagar n %: 2 ==: 0 tu shuru\n  emitln "even"~\nkhatam warna shuru\n  emitln "odd"~\nkhatam',
 "Valid: Else-If Ladder": 'mix s : atom <~ 65~\nagar s >=: 80 tu shuru\n  emitln "A"~\nkhatam warna agar s >=: 50 tu shuru\n  emitln "B"~\nkhatam warna shuru\n  emitln "C"~\nkhatam',
 "Valid: Nested If": 'mix x : atom <~ 12~\nagar x >: 0 tu shuru\n  agar x %: 2 ==: 0 tu shuru\n    emitln "positive even"~\n  khatam\nkhatam',
 "Valid: While Loop (jabtak)": 'mix i : atom <~ 1~\njabtak i <=: 4 shuru\n  emitln i~\n  boost i~\nkhatam',
 "Valid: Do-While Loop (karo)": 'mix n : atom <~ 10~\nkaro shuru\n  decline n~\n  emitln n~\nkhatam jabtak n >: 7~',
 "Valid: Counted Loop (cycle)": 'cycle k from 1 till 5 shuru\n  agar k ==: 2 tu shuru\n    skip~\n  khatam\n  emit k, " "~\nkhatam',
 "Valid: Loop Break (ruko)": 'cycle k from 1 till 10 shuru\n  agar k ==: 4 tu shuru\n    ruko~\n  khatam\n  emit k, " "~\nkhatam',
 "Valid: Chain Array": 'mix m : chain<atom, 3> <~ <| 1, 2, 3 |>~\nm@[0] <~ 9~\nemitln m@[0], " len=", length[m]~',
 "Valid: Built-in Math": 'emitln root[16], " ", absval[-42]~',
 "Valid: Function (formula)": 'formula square[n : atom] -> atom shuru\n  yield n *: n~\nkhatam\ngenesis[] shuru\n  emitln square[6]~\nkhatam',
 "Valid: Multi-Param Function": 'formula add3[a : atom, b : atom, c : atom] -> atom shuru\n  yield a +: b +: c~\nkhatam\ngenesis[] shuru\n  emitln add3[3, 4, 5]~\nkhatam',
 "Valid: Vacuum Procedure": 'formula greet[who : text] -> vacuum shuru\n  emitln "Salam ", who~\nkhatam\ngenesis[] shuru\n  greet["HC"]~\nkhatam',
 "Valid: Recursion (Factorial)": 'formula fact[n : atom] -> atom shuru\n  agar n <=: 1 tu shuru\n    yield 1~\n  khatam\n  yield n *: fact[n -: 1]~\nkhatam\ngenesis[] shuru\n  emitln fact[5]~\nkhatam',
 "Valid: Constant & Hypothesis": 'inert LIMIT : atom <~ 5~\ngenesis[] shuru\n  hypothesis LIMIT ==: 5, "bad limit"~\n  emitln LIMIT~\nkhatam',
 "Valid: Comments & Shadowing": '## line comment\n#[ block\n   comment ]#\nmix x : atom <~ 10~\nagar on tu shuru\n  mix x : atom <~ 20~\n  emitln x~\nkhatam\nemitln x~',

 # --- 28 Error Programs ---
 "Error 01: Plain + instead of +:": 'mix a : atom <~ 2 + 3~',
 "Error 02: Plain * instead of *:": 'mix a : atom <~ 2 * 3~',
 "Error 03: Plain = instead of <~": 'mix a : atom = 5~',
 "Error 04: Missing ~ terminator": 'mix a : atom <~ 2\nemitln a~',
 "Error 05: Semicolon ; instead of ~": 'mix a : atom <~ 2;\nemitln a;',
 "Error 06: Round brackets ()": 'emitln (2 +: 3)~',
 "Error 07: Curly braces {}": 'agar on tu { emitln 1~ }',
 "Error 08: Unterminated string": 'emitln "hello~',
 "Error 09: Unclosed block comment": '#[ unclosed comment\nemitln 1~',
 "Error 10: Malformed real number": 'mix r : real <~ 3.14.15~',
 "Error 11: Bad number-letter token": 'mix x : atom <~ 12abc~',
 "Error 12: Unknown symbol &": 'mix ok : state <~ on & off~',
 "Error 13: Misspelled keyword (agr)": 'agr on tu shuru\n  emitln 1~\nkhatam',
 "Error 14: Missing tu in agar": 'agar on shuru\n  emitln 1~\nkhatam',
 "Error 15: Missing khatam": 'agar on tu shuru\n  emitln 1~',
 "Error 16: Missing genesis[]": 'emitln "no genesis"~',
 "Error 17: Undeclared variable": 'total <~ total +: 1~',
 "Error 18: Duplicate variable": 'mix a : atom <~ 1~\nmix a : atom <~ 2~',
 "Error 19: Type mismatch (text -> atom)": 'mix a : atom <~ "hello"~',
 "Error 20: Type mismatch (real -> atom)": 'mix a : atom <~ 3.5~',
 "Error 21: Assign to inert constant": 'inert PI : real <~ 3.14~\ngenesis[] shuru\n  PI <~ 3.0~\nkhatam',
 "Error 22: Divide by zero literal": 'mix x : atom <~ 10 /: 0~',
 "Error 23: Modulo by zero literal": 'mix x : atom <~ 10 %: 0~',
 "Error 24: Non-state in agar condition": 'agar 5 tu shuru\n  emitln 1~\nkhatam',
 "Error 25: Break outside loop": 'ruko~',
 "Error 26: Wrong function arg count": 'formula sq[n : atom] -> atom shuru\n  yield n *: n~\nkhatam\ngenesis[] shuru\n  emitln sq[2, 3]~\nkhatam',
 "Error 27: Missing yield in formula": 'formula f[n : atom] -> atom shuru\n  emitln n~\nkhatam\ngenesis[] shuru\n  emitln f[2]~\nkhatam',
 "Error 28: Multiple mixed errors": 'mix a : atom <~ "bad"~\nmix b : atom <~ 5 + 2~\ny <~ 10~\nemitln a~',
}
def _wrap_sample(k, v):
    if k == "Error 16: Missing genesis[]" or ("genesis[] shuru" in v and v.endswith("khatam")):
        return v
    return "genesis[] shuru\n" + "\n".join("  " + l for l in v.split("\n")) + "\nkhatam"
SAMPLES = {k: _wrap_sample(k, v) for k, v in SAMPLES.items()}

class Handler(BaseHTTPRequestHandler):
    def send(self, body, kind="application/json"):
        self.send_response(200); self.send_header("Content-Type", kind + "; charset=utf-8"); self.end_headers()
        self.wfile.write(body.encode())
    def do_GET(self):
        if self.path == "/init": self.send(json.dumps({"samples": SAMPLES, "grammar": grammar_info()}))
        else: self.send((Path(__file__).parent / "index.html").read_text(encoding="utf-8"), "text/html")
    def do_POST(self):
        STDIN[0] = urllib.parse.unquote(self.headers.get("X-Input", ""))
        src = self.rfile.read(int(self.headers["Content-Length"])).decode()
        self.send(json.dumps(compile_source(src)))
    def log_message(self, *args): pass

if __name__ == "__main__":
    print("HC compiler running at http://localhost:8001")
    HTTPServer(("127.0.0.1", 8001), Handler).serve_forever()
