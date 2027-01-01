"""Syntax error recovery for HC (panic mode + phrase-level repair).

Used only when a program has a lexical or syntax error. It walks the tokens statement by
statement and, for every mistake:
  1. reports ONE clear message, with a suggestion where possible,
  2. repairs the tokens, so that later correct lines are not blamed,
  3. writes '?' where a value or a type is unknown.
The repaired token list always follows the grammar, so semantic analysis can still check it.
"""

TYPES = ["atom", "real", "text", "state"]
KEYWORDS = ("genesis shuru khatam mix inert formula yield atom real text state vacuum chain on off agar tu "
            "warna karo jabtak cycle from till skip ruko emit emitln absorb boost decline hypothesis").split()
STATEMENTS = ("mix agar jabtak karo cycle skip ruko yield emit emitln absorb boost decline hypothesis").split()
STARTERS = set(STATEMENTS) | {"inert", "formula", "genesis", "shuru", "khatam", "warna", "$"}
BINARY = set("+: -: *: /: %: ^: <: <=: >: >=: ==: !=: ~=: and or".split())
OPERAND = {"NUM", "REAL", "STR", "on", "off", "ID", "[", "<|", "not"}
OTHER_LANGUAGES = {
    "if": "agar", "then": "tu", "else": "warna", "while": "jabtak", "do": "karo", "for": "cycle", "to": "till",
    "print": "emit", "printf": "emit", "cout": "emit", "println": "emitln", "input": "absorb", "read": "absorb",
    "cin": "absorb", "return": "yield", "break": "ruko", "continue": "skip", "const": "inert", "function": "formula",
    "func": "formula", "def": "formula", "int": "atom", "integer": "atom", "float": "real", "double": "real",
    "string": "text", "str": "text", "char": "text", "bool": "state", "boolean": "state", "void": "vacuum",
    "true": "on", "false": "off", "main": "genesis", "begin": "shuru", "end": "khatam", "var": "mix", "let": "mix",
    "assert": "hypothesis", "array": "chain", "charge": "boost", "discharge": "decline"}


def distance(a, b):
    """Edit distance; two swapped letters count as one mistake."""
    d = [[i + j if i * j == 0 else 0 for j in range(len(b) + 1)] for i in range(len(a) + 1)]
    for i in range(1, len(a) + 1):
        for j in range(1, len(b) + 1):
            d[i][j] = min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + (a[i - 1] != b[j - 1]))
            if i > 1 and j > 1 and a[i - 1] == b[j - 2] and a[i - 2] == b[j - 1]:
                d[i][j] = min(d[i][j], d[i - 2][j - 2] + 1)
    return d[-1][-1]


def suggest(word, choices):
    """Closest words to a misspelt one, best first ([] when nothing is close)."""
    low = word.lower()
    if low != word and low in choices: return [low]
    if OTHER_LANGUAGES.get(low) in choices: return [OTHER_LANGUAGES[low]]
    if len(word) < 2: return []
    limit = 2 if len(word) >= 6 else 1
    scored = sorted((distance(low, c.lower()), c) for c in choices if c != word and len(c) > 1)
    return [c for n, c in scored if n <= limit and n == scored[0][0]]


def did_you_mean(options):
    return ", did you mean " + " or ".join(f"'{o}'" for o in options[:2]) + "?" if options else ""


class Recovery:
    def __init__(self, stream):
        last = stream[-1] if stream else {"line": 1, "col": 1, "lexeme": ""}
        self.t = list(stream) + [{"lexeme": "end of file", "term": "$", "type": "EOF",
                                  "line": last["line"] + 1, "col": 1}]
        self.i, self.out, self.errors = 0, [], []
        self.silent = {t["line"] for t in stream if t.get("bad") == "unknown"}  # the lexer already reported these
        self.cut = any(t.get("bad") == "cut" for t in stream)                   # unclosed comment hid the rest
        self.poison, self.nameless, self.dropped = set(), [], False
        self.loose, self.suspects = set(), []      # formulas with a broken header; blocks that may lack a khatam
        terms = [t["term"] for t in stream]
        self.balance = terms.count("shuru") - terms.count("khatam")             # > 0: a khatam is missing
        self.declared = {b["lexeme"] for a, b in zip(stream, stream[1:])
                         if a["term"] in ("mix", "inert", "formula", "cycle", ",", "[") and b["term"] == "ID"}
        self.indent = {}
        for t in stream: self.indent.setdefault(t["line"], t["col"])

    # ---------- small helpers ----------
    @property
    def cur(self): return self.t[self.i]
    @property
    def term(self): return self.t[self.i]["term"]
    @property
    def prev(self): return self.t[self.i - 1] if self.i else {"lexeme": "", "term": "", "line": 1, "col": 1}
    def peek(self, k=1): return self.t[min(self.i + k, len(self.t) - 1)]
    def new_line(self): return self.term == "$" or self.cur["line"] > self.prev["line"]
    def skip(self): self.i = min(self.i + 1, len(self.t) - 1)

    def take(self):
        self.out.append(self.cur); self.skip()

    def put(self, term, lexeme=None):
        """Insert a token that is missing in the source."""
        at = self.prev
        self.out.append({"lexeme": lexeme or term, "term": term, "type": "Inserted", "line": at["line"], "col": at["col"]})

    def report(self, line, col, msg):
        if line not in self.silent: self.errors.append(("Syntax", line, col, msg))
    def here(self, msg): self.report(self.cur["line"], self.cur["col"], msg)
    def after(self, msg): self.report(self.prev["line"], self.prev["col"] + len(self.prev["lexeme"]), msg)

    def discard(self, parse, *args):
        """Parse something for its errors only; its tokens are not kept."""
        saved, self.out = self.out, []
        parse(*args)
        self.out = saved

    def starts_here(self):
        """Mid-line keyword: does a new statement really start here, or is the word just misplaced?"""
        t, a, b = self.term, self.peek()["term"], self.peek(2)["term"]
        if t in ("mix", "inert"): return a == "ID" and b in (":", ",")
        if t in ("cycle", "formula"): return a == "ID" and b in ("from", "[")
        if t in ("boost", "decline", "absorb"): return a == "ID"
        if t in ("skip", "ruko"): return a == "~"
        if t == "karo": return a == "shuru"
        if t == "genesis": return a == "["
        if t == "warna": return a in ("agar", "shuru")
        if t in STATEMENTS: return a in OPERAND | {"-"} or a == "~" and t in ("yield", "emitln")
        return t in STARTERS

    def similar(self, words):
        """Is the current name a misspelling of one of these words?"""
        if self.term != "ID" or self.cur["lexeme"] in self.declared: return False
        return bool(set(suggest(self.cur["lexeme"], KEYWORDS)) & set(words))

    def become(self, word):
        """Read the current misspelt name as this keyword."""
        self.balance += (word == "shuru") - (word == "khatam")
        self.t[self.i] = {**self.cur, "lexeme": word, "term": word}

    def expect(self, term, msg):
        if self.term == term: self.take(); return True
        if (term, self.cur["lexeme"]) in (("[", "{"), ("]", "}")):       # already reported by the lexer
            self.balance += 1 if term == "]" else -1
            self.put(term); self.skip(); return True
        if self.similar([term]):
            self.here(f"Unknown word '{self.cur['lexeme']}', did you mean '{term}'?")
            self.become(term); self.take(); return True
        self.after(msg); self.put(term)
        return False

    def sync(self):
        """Panic mode: leave the broken statement."""
        self.dropped = True
        while self.term != "~" and not self.new_line() and self.term not in ("khatam", "shuru", "warna"): self.skip()
        if self.term == "~" and not self.new_line(): self.skip()

    def is_store(self):
        """'<~', or a wrong spelling of it that the lexer already reported ('=', '<-')."""
        if self.term == "<~": return 1
        if self.term == "=": return 1
        return 2 if self.cur.get("bad") == "fixed" and self.term == "<:" and self.peek()["term"] == "-" else 0

    def store(self):
        n = self.is_store()
        for _ in range(n): self.skip()
        self.put("<~")

    # ---------- expressions ----------
    def expr(self, stops=(), comma=False):
        start, broken, told, value = len(self.out), False, False, True
        while True:
            if value:
                while self.term in ("-", "not"): self.take()
                broken = self.operand(stops) or broken
            t, value = self.term, True
            if t in BINARY or t == "=":
                if t == "=": self.put("==:"); self.skip()
                else: self.take()
                if self.prev.get("bad") and self.term == ":": self.skip()        # '2 + : 3'
                continue
            if self.new_line(): break
            if t == "-":
                self.here("Binary minus is written '-:'"); self.put("-:"); self.skip(); continue
            if t == "BAD" and any(x["term"] in OPERAND for x in (self.peek(), self.peek(2)) if x["line"] == self.cur["line"]):
                while self.term == "BAD": self.skip()
                broken = True; continue
            if t in KEYWORDS and t not in stops and t not in OPERAND and not self.starts_here():
                if not told: self.here(f"unexpected '{t}' inside an expression")
                self.skip(); broken = told = True; value = self.term in OPERAND and not self.new_line(); continue
            if t in OPERAND and not self.similar(stops) and not (t == "ID" and self.peek()["term"] in ("<~", "=")):
                if not told:
                    what = "an operator or ','" if comma else "an operator"
                    self.here(f"{what} is missing between '{self.prev['lexeme']}' and '{self.cur['lexeme']}'")
                broken = told = True; continue
            break
        if broken:
            del self.out[start:]; self.put("NUM", "?")

    def operand(self, stops=()):
        """One value. Returns True when it could not be repaired."""
        t, c = self.term, self.cur
        fresh = self.new_line()
        if t in ("NUM", "REAL", "STR", "on", "off"): self.take(); return False
        if t == "ID" and not self.similar(stops) and not (fresh and self.peek()["term"] == "<~"):
            if c.get("bad"): self.skip(); return True
            self.take()
            if self.term == "[": self.take(); self.args("]", c)
            elif self.term == "@":
                self.take()
                if self.term == "[": self.index(c)
                else:
                    self.here(f"an index is written in brackets: {c['lexeme']}@[...]")
                    self.put("["); self.expr(); self.put("]")
            return False
        if t == "[":
            self.take(); self.expr()
            many = self.term == ","
            if many: self.report(c["line"], c["col"], "a chain literal is written <| 1, 2, 3 |>, not [1, 2, 3]")
            while self.term == ",": self.skip(); self.expr()
            self.close("]", c)
            return many
        if t == "<|":
            self.take()
            if self.term == "|>":
                self.here("a chain literal needs at least one value"); self.skip(); return True
            self.args("|>", c); return False
        if t == "BAD": self.skip(); return True
        if t in ("boost", "decline") and self.peek()["term"] == "ID" and not fresh:
            self.here(f"'{t}' is a statement, it cannot be used inside an expression"); self.skip(); self.skip(); return True
        if t in BINARY:
            self.here(f"a value is missing before '{c['lexeme']}'"); return True
        if t == "<~" and not fresh:
            self.here("unexpected '<~'"); self.skip(); return self.operand(stops)
        if t in KEYWORDS and not fresh and t not in stops and not self.starts_here():
            self.here(f"'{t}' is a reserved word and cannot be used as a value"); self.skip()
            if self.term in OPERAND and not self.new_line(): self.operand(stops)
            return True
        self.after(f"a value is missing after '{self.prev['lexeme']}'")
        return True

    def close(self, term, opener):
        while self.term == "BAD" and not self.new_line(): self.skip()
        if self.term == term: self.take(); return
        self.after(f"missing '{term}' to close the '{opener['lexeme'] if opener['term'] != 'ID' else '['}' opened at column {opener['col'] + (len(opener['lexeme']) if opener['term'] == 'ID' else 0)}")
        self.put(term)

    def index(self, name):
        opener = self.cur
        self.take(); self.expr(); self.close("]", opener)

    def args(self, end, opener):
        if self.term == end: self.take(); return
        self.items(); self.close(end, opener)

    def items(self):
        self.expr(comma=True)
        while self.term == ",": self.take(); self.expr(comma=True)

    # ---------- statements ----------
    def end(self):
        while not self.new_line() and self.term in ("]", "|>"):
            self.here(f"extra '{self.term}': nothing is open here"); self.skip()
            if self.term in BINARY: self.discard(self.rest_of_expression)
        while self.term == "BAD" and not self.new_line(): self.skip()
        if self.term == "~": self.take(); return
        if self.new_line() or self.term in STARTERS or self.term == "ID" and self.peek()["term"] == "<~":
            self.after(f"missing '~' after '{self.prev['lexeme']}'"); self.put("~"); return
        self.here(f"unexpected '{self.cur['lexeme']}': the statement should end with '~' here"); self.put("~")
        dropped = self.dropped; self.sync(); self.dropped = dropped

    def rest_of_expression(self): self.skip(); self.expr()

    def type(self, returns=False):
        t, c = self.term, self.cur
        if t in TYPES: self.take(); return
        if t == "vacuum":
            if returns: self.take(); return
            self.here("'vacuum' is only a return type, a variable cannot have it"); self.skip()
        elif t == "chain":
            start, msg = len(self.out), None
            for want in ("chain", "<", "base", ",", "NUM", ">"):
                if self.term == want or want == "base" and self.term in TYPES: self.take(); continue
                msg = {"base": "a chain needs an element type (atom, real, text or state)",
                       "NUM": "the size of a chain must be a positive integer constant"}.get(want)
                if want == "," and self.term in (">", ">:"): msg = "the size of the chain is missing"
                self.here((msg or f"'{want}' is missing in the chain type") + ", write chain<atom, 3>")
                del self.out[start:]
                while not self.new_line() and self.term not in (">", ">:", "<~", "=", "~", "]", "->", "shuru"): self.skip()
                if self.term in (">", ">:"): self.skip()
                break
            else: return
        elif t == "ID" and not self.new_line():
            near = suggest(c["lexeme"], TYPES + (["vacuum"] if returns else []))
            self.here(f"Unknown type '{c['lexeme']}'" + (did_you_mean(near) or " (types: atom, real, text, state, chain)"))
            self.skip()
            if near: self.put(near[0]); return
        elif t in KEYWORDS and not self.new_line() and t not in ("shuru", "khatam"):
            self.here(f"'{t}' is not a type (types: atom, real, text, state, chain)"); self.skip()
        else: self.after(f"the type is missing after '{self.prev['lexeme']}'")
        self.put("atom", "?")

    def name(self, what, word):
        """A declared name. Returns it."""
        c = self.cur
        if self.term == "ID" and not c.get("bad"): self.take(); return c["lexeme"]
        if self.term == "ID":                      # 2a: the lexer reported it, the name is lost
            self.skip(); self.nameless.append(c["line"]); self.put("ID", f"?{len(self.nameless)}"); return "?"
        if self.term in KEYWORDS + ["and", "or", "not"] and not self.new_line() and not (word == "cycle" and self.term == "from"):
            self.here(f"'{c['lexeme']}' is a reserved word and cannot be used as a name")
            self.skip(); self.put("ID", c["lexeme"]); return c["lexeme"]
        if not self.new_line() and self.term not in (":", ",", "~", "<~", "=", "[", "]", "->", "from", "shuru", "khatam"):
            self.here(f"'{c['lexeme']}' is not a valid name"); self.skip()
            if self.term == "ID" and not self.new_line(): self.take(); return self.prev["lexeme"]
            self.nameless.append(c["line"]); self.put("ID", f"?{len(self.nameless)}"); return "?"
        self.after(f"the {what} is missing after '{word}'")
        self.nameless.append(c["line"])
        self.put("ID", f"?{len(self.nameless)}"); return "?"

    def declaration(self, word):
        """mix / inert. The word itself is already in the output."""
        if self.term in TYPES and self.peek()["term"] == "ID":
            typ, name = self.cur, self.peek()
            self.here(f"the name comes before the type: {word} {name['lexeme']} : {typ['lexeme']}")
            self.skip(); self.take(); self.put(":"); self.put(typ["term"]); names, told = [name["lexeme"]], False
        else:
            names, told = [self.name("name", word)], False
            while self.term == "," or self.term == "ID" and not self.new_line() and not suggest(self.cur["lexeme"], TYPES):
                if self.term == ",":
                    if word == "inert" and not told: self.here("'inert' declares exactly one constant"); told = True
                    self.take()
                else:
                    self.here(f"a name cannot contain spaces: write '{self.prev['lexeme']}_{self.cur['lexeme']}' "
                              f"(or put ',' between two names)")
                    self.poison |= {self.prev["lexeme"], self.cur["lexeme"], f"{self.prev['lexeme']}_{self.cur['lexeme']}"}
                    self.put(","); told = True
                names.append(self.name("name", ","))
                if word == "inert": del self.out[-2:]
            if (self.term in KEYWORDS and self.term not in TYPES + ["chain"] and not self.new_line()
                    and self.peek()["term"] in TYPES + ["chain", ":"]):
                self.here(f"unexpected '{self.term}' in a declaration"); self.skip()
                if self.term == ":": self.take()
                else: self.put(":")
                self.type()
            elif self.term == ":": self.take(); self.type()
            elif self.term in TYPES + ["chain"] or self.term == "ID" and not self.new_line():
                self.after(f"missing ':' between '{names[-1]}' and its type"); self.put(":"); self.type()
            else:
                if names[-1] != "?": self.after(f"the type is missing, write {word} {names[-1]} : atom")
                self.put(":"); self.put("atom", "?")
        if self.is_store():
            if len(names) > 1 and word == "mix":
                if not told: self.here("only one name can have a starting value: declare these names separately")
                self.discard(self.initial)
            else: self.initial()
        elif self.term in OPERAND | {"-"} and not self.new_line():
            self.after("missing '<~' before the starting value")
            if len(names) > 1 and word == "mix": self.discard(self.expr)
            else: self.put("<~"); self.expr()
        elif word == "inert":
            self.after(f"a constant needs a value: inert {names[0]} : atom <~ 5~"); self.put("<~"); self.put("NUM", "?")
        self.end()
        return names

    def initial(self): self.store(); self.expr()

    def shuru(self, owner):
        """The block that belongs to a header."""
        while self.term == "BAD" and not self.new_line(): self.skip()
        first = self.header if self.header is not None else len(self.errors)
        ahead = self.shuru_ahead()
        if ahead and len(self.errors) == first and self.term != "shuru":
            self.here(f"unexpected '{self.cur['lexeme']}' before 'shuru'")
        if ahead and self.term != "shuru" or len(self.errors) > first + 2:
            del self.errors[first + 1:]                    # the rest only follows from the first mistake
        self.header = None
        if ahead: self.i = ahead
        opener = self.prev
        if self.term == "shuru" or self.similar(["shuru"]): opener = self.cur
        else: self.balance += 1
        self.expect("shuru", f"missing 'shuru' to open the block of '{owner}'")
        self.body(opener)

    def shuru_ahead(self):
        """Position of a 'shuru' later on this line (0 when there is none)."""
        k = self.i
        while self.t[k]["term"] not in ("$", "~", "khatam") and self.t[k]["line"] == self.prev["line"]:
            if self.t[k]["term"] == "shuru": return k
            k += 1
        return 0

    def no_khatam(self, opener, sure=False):
        lines = [n for n in dict.fromkeys(self.suspects) if n >= opener["line"]]
        if sure or len(lines) < 2: where = f"the block opened on line {opener['line'] if sure or not lines else lines[0]} is not closed"
        else:
            shown = ", ".join(map(str, lines[:5])) + (", ..." if len(lines) > 5 else "")
            where = f"one of the blocks opened on lines {shown} is not closed"
        if self.balance > 0 or not self.errors:
            if not (self.cut and self.term == "$"):
                self.after(f"missing 'khatam': {where}")
        self.balance -= 1; self.put("khatam")

    def body(self, opener):
        self.suspects.append(opener["line"])
        while True:
            c = self.cur
            if self.term == "khatam":
                first = self.prev["line"] < c["line"]
                if self.balance > 0 and first and c["line"] > opener["line"] and c["col"] < self.indent.get(opener["line"], 1):
                    self.no_khatam(opener, True)
                    if opener["line"] in self.suspects: self.suspects.remove(opener["line"])
                    return
                if first and c["col"] == self.indent.get(opener["line"]) and c["col"] > 1 and opener["line"] in self.suspects:
                    self.suspects.remove(opener["line"])           # closed at its own indentation: not a suspect
                return self.take()
            if self.term == "$" or self.term == "genesis" and not self.in_main: return self.no_khatam(opener)
            if self.term == "formula":
                if self.balance > 0 and not self.in_main: return self.no_khatam(opener)
                self.here("a formula can only be defined outside the main block and outside other formulas")
                if self.peek()["term"] == "ID": self.poison.add(self.peek()["lexeme"])
                self.discard(self.formula)
            elif self.term == "genesis":
                self.here("a program has only one main block 'genesis[]'"); self.skip()
                while self.term in ("[", "]"): self.skip()
                self.discard(self.shuru, "genesis[]")
            else: self.statement()

    def after_block(self):
        if self.term == "~" and not self.new_line():
            self.here("no '~' is written after this 'khatam' (only a karo loop ends with '~')"); self.skip()

    def statement(self):
        t, c = self.term, self.cur
        self.header = len(self.errors) if t in ("agar", "jabtak", "karo", "cycle") else None
        if t == "ID": return self.name_statement()
        if t == "mix": self.take(); self.declaration("mix")
        elif t == "inert":
            self.here("'inert' can only be written outside the main block; use 'mix' here")
            self.skip(); self.put("mix"); self.declaration("mix")
        elif t in ("boost", "decline"):
            self.take()
            if self.term == "ID" and not self.new_line():
                self.take()
                if self.term == "@":
                    self.here(f"'{t}' works on a plain variable; for an element write c@[i] <~ c@[i] {'+:' if t == 'boost' else '-:'} 1~")
                    self.skip(); self.out.pop(); self.put("ID", "?0")
                    if self.term == "[": self.discard(self.index, c)
            else:
                (self.after if self.new_line() or self.term == "~" else self.here)(f"'{t}' needs a variable name")
                if self.term != "~" and not self.new_line(): self.skip()
                self.put("ID", "?0")
            self.end()
        elif t == "agar": self.agar()
        elif t == "warna":
            self.here("'warna' has no 'agar' block before it")
            self.skip()
            if self.term == "agar": self.agar()
            else:
                self.put("agar"); self.put("NUM", "?"); self.put("tu"); self.shuru("warna")
        elif t == "jabtak":
            self.take(); self.expr(("shuru", "tu"))
            if self.term == "tu": self.here("'tu' is only used with 'agar', not with 'jabtak'"); self.skip()
            if self.term == "~":
                if self.peek()["term"] == "shuru": self.here("no '~' is written before 'shuru'"); self.skip()
                else:
                    self.here("a 'jabtak' loop needs a block 'shuru ... khatam' (or 'karo' is missing above)")
                    self.skip(); self.put("shuru"); self.put("khatam"); return
            self.shuru("jabtak"); self.after_block()
        elif t == "karo":
            self.take(); self.shuru("karo")
            if self.term == "jabtak" or self.similar(["jabtak"]):
                self.expect("jabtak", ""); self.expr(); self.end()
            else:
                self.after("a karo loop must end with its condition: khatam jabtak ...~")
                if self.term == "~" and not self.new_line(): self.skip()
                for term, lx in (("jabtak", None), ("NUM", "?"), ("~", None)): self.put(term, lx)
        elif t == "cycle":
            self.take(); self.name("loop variable", "cycle")
            if not self.expect("from", "missing 'from' before the start value") and self.is_store():
                for _ in range(self.is_store()): self.skip()
            self.expr(("till",)); self.expect("till", "missing 'till' before the end value")
            self.expr(("shuru",)); self.shuru("cycle"); self.after_block()
        elif t in ("skip", "ruko"): self.take(); self.end()
        elif t in ("yield", "emitln", "emit"):
            self.take()
            empty = self.term in ("~", "khatam", "$") or self.term in STARTERS and (self.new_line() or self.starts_here() and self.term not in ("boost", "decline")) or self.new_line() and self.term == "ID" and self.peek()["term"] in ("<~", "@", "[")
            if empty and t == "emit":
                self.after("'emit' needs at least one value"); self.put("NUM", "?")
            elif not empty: (self.expr if t == "yield" else self.items)()
            self.end()
        elif t == "absorb":
            self.take()
            if self.term == "ID" and not self.new_line():
                name = self.cur; self.take()
                if self.term == "@":
                    self.take()
                    if self.term == "[": self.index(name)
                    else:
                        self.here(f"an index is written in brackets: {name['lexeme']}@[...]")
                        self.put("["); self.expr(); self.put("]")
            else:
                self.after("'absorb' needs a variable to store the input")
                self.put("ID", "?0")
                if self.term in OPERAND and not self.new_line(): self.discard(self.expr)
            self.end()
        elif t == "hypothesis":
            self.take(); self.expr()
            if self.term == ",":
                self.take()
                if self.term == "STR": self.take()
                else:
                    self.here("the message of 'hypothesis' must be a string in double quotes"); self.put("STR", '"?"')
                    if self.term not in STARTERS | {"~"}: self.discard(self.expr)
            self.end()
        elif t == "shuru":
            self.here("a block needs a header (agar, jabtak, karo or cycle) before 'shuru'")
            self.put("agar"); self.put("NUM", "?"); self.put("tu"); self.shuru("shuru"); self.after_block()
        elif t == "~":
            if not self.prev.get("bad"): self.here("extra '~': there is no statement before it")
            self.skip()
        elif t in TYPES and self.peek()["term"] == "ID":
            self.here(f"a declaration starts with 'mix': mix {self.peek()['lexeme']} : {t}")
            errors, self.errors = self.errors, []
            self.put("mix"); self.declaration("mix")
            self.errors = errors + self.errors[1:]
        else:
            if t != "BAD": self.here(f"unexpected '{c['lexeme']}': a statement cannot start with it")
            self.skip(); self.sync()

    def agar(self):
        self.take(); self.condition()

    def condition(self):
        if self.header is None: self.header = len(self.errors)
        self.expr(("tu", "shuru"))
        if self.term == "shuru" or self.new_line() or not self.term == "~":
            self.expect("tu", "missing 'tu' after the condition")
        else:
            self.here("no '~' is written after the condition"); self.skip(); self.put("tu") if self.term != "tu" else self.take()
        self.shuru("agar"); self.after_block()
        if self.term != "warna" and not self.similar(["warna"]): return
        self.expect("warna", "")
        if self.term == "tu": self.here("'tu' is only written after a condition, plain 'warna' has none"); self.skip()
        if self.similar(["agar"]): self.expect("agar", ""); self.condition()
        elif self.term == "agar": self.agar()
        elif self.term in OPERAND | {"-"} and not self.new_line() and not self.similar(["shuru"]):
            self.after("missing 'agar' after 'warna' (this branch has a condition)"); self.put("agar"); self.condition()
        else: self.shuru("warna"); self.after_block()

    def name_statement(self):
        c, nxt, nxt2 = self.cur, self.peek(), self.peek(2)
        word, start = c["lexeme"], len(self.out)
        self.skip(); store, colon = self.is_store(), nxt["term"] == ":" and nxt2["term"] == "="; self.i -= 1
        if store or colon or nxt["term"] == "==:" and not self.on_line("shuru"):
            self.take()
            if nxt["term"] == "==:": self.here("'==:' compares; to store a value write '<~'"); self.skip(); self.put("<~")
            else:
                if colon: self.skip()
                self.store()
            self.expr(); self.end(); return
        if nxt["term"] == "@":
            self.take(); self.take()
            if self.term == "[": self.index(c)
            else:
                self.here(f"an index is written in brackets: {word}@[...]")
                self.put("["); self.expr(); self.put("]")
            if self.is_store(): self.initial()
            else:
                self.after(f"missing '<~' and a value after '{word}@[...]'"); self.put("<~"); self.put("NUM", "?")
                if self.term != "~" and not self.new_line(): self.discard(self.expr)
            self.end(); return
        if nxt["term"] == "[" and not (word not in self.declared and suggest(word, ["agar", "jabtak", "genesis"])):
            self.take(); self.take(); self.args("]", c)
            if self.is_store():
                self.report(nxt["line"], nxt["col"], f"an element of a chain is written with '@': {word}@[...]")
                self.discard(self.initial); del self.out[start:]
                self.discard(self.end); return
            self.end(); return
        kind = suggest(word, TYPES)
        if kind and nxt["term"] == "ID" and word not in self.declared:       # int x = 5
            self.become(kind[0]); self.statement(); return
        near = [] if word in self.declared else suggest(word, STATEMENTS + ["warna", "shuru", "khatam", "inert", "formula", "genesis"])
        if near:
            self.here(f"Unknown word '{word}'{did_you_mean(near)}")
            self.become(near[0]); return
        if nxt["term"] == ":":
            self.here(f"missing 'mix' before the declaration of '{word}'"); self.put("mix"); self.declaration("mix"); return
        ahead = {x["term"] for x in self.t[self.i:self.i + 60] if x["line"] == c["line"]}
        lost = ("cycle" if nxt["term"] == "from" else "agar" if {"tu", "shuru"} <= ahead
                else "jabtak" if "shuru" in ahead and nxt["term"] in BINARY else None)
        if lost:
            self.here(f"missing '{lost}' before '{word}'")
            self.t.insert(self.i, {"lexeme": lost, "term": lost, "type": "Inserted", "line": c["line"], "col": c["col"]})
            self.statement(); return
        if c.get("bad") is None:
            if nxt["term"] in BINARY: self.here(f"this calculates a value but does not store it: write {word} <~ {word} {nxt['lexeme']} ...~")
            else: self.here(f"incomplete statement: '{word}' must be followed by '<~', '@[...]' or '[...]'")
        self.skip(); self.sync()

    # ---------- global items and the main block ----------
    def formula(self):
        before = self.header = len(self.errors)
        self.take(); name = self.name("function name", "formula")
        if self.term in ("ID",) and not self.new_line():
            self.here("a function name cannot contain spaces"); self.skip()
        self.expect("[", "missing '[': parameters are written in square brackets, empty is []")
        while self.term not in ("]", "->", "shuru", "$") and not self.new_line():
            if self.term in TYPES and self.peek()["term"] == "ID":
                typ = self.cur
                self.here(f"the name comes before the type: {self.peek()['lexeme']} : {typ['lexeme']}")
                self.skip(); self.take(); self.put(":"); self.put(typ["term"])
            else:
                p = self.name("parameter name", self.prev["lexeme"])
                if self.term == ":": self.take(); self.type()
                elif self.term in TYPES + ["chain"]: self.after(f"missing ':' between '{p}' and its type"); self.put(":"); self.type()
                else: self.after(f"parameter '{p}' needs a type, for example {p} : atom"); self.put(":"); self.put("atom", "?")
            if self.term == ",":
                self.take()
                if self.term in ("]", "->", "shuru", "$") or self.new_line():
                    self.after("a parameter is missing after ','"); self.out.pop()
            elif self.term == "ID" and not self.new_line(): self.after("missing ',' between two parameters"); self.put(",")
            elif self.term not in ("]", "->", "shuru") and not self.new_line():
                self.here(f"unexpected '{self.cur['lexeme']}' in the parameter list")
                while self.term not in ("]", "->", "shuru") and not self.new_line(): self.skip()
        self.expect("]", "missing ']' after the parameters")
        if self.term == "->": self.take(); self.type(True)
        elif self.term in TYPES + ["vacuum", "chain"]:
            self.after("missing '->' before the return type"); self.put("->"); self.type(True)
        else:
            self.after("the return type is missing: write '-> atom', or '-> vacuum' for no value")
            self.put("->"); self.put("atom", "?")
            while self.term not in STARTERS and not self.new_line() and not self.similar(["shuru"]): self.skip()
        if len(self.errors) > before: self.loose.add(name)
        self.shuru(f"formula {name}"); self.early_close({"formula", "genesis", "inert", "$"}); self.after_block()

    def early_close(self, follow):
        """More statements after the last khatam while there is one khatam too many: that khatam is the extra one."""
        while self.balance < 0 and self.term not in follow and self.prev["term"] == "khatam":
            self.balance += 1
            if self.term == "khatam" and self.peek()["term"] in follow:
                self.here("extra 'khatam': there is no open block"); self.skip(); return
            self.report(self.prev["line"], self.prev["col"], "extra 'khatam': it closes the block too early (or a 'shuru' is missing above)")
            self.out.pop(); self.body(self.prev)

    def main(self):
        start = len(self.out)
        self.in_main, self.header = True, None
        if self.term == "genesis":
            self.header = len(self.errors)
            self.take()
            if [self.term, self.peek()["term"]] != ["[", "]"]:
                self.after("the main block starts with 'genesis[] shuru': '[]' is missing or not empty")
                while self.term not in STARTERS and not self.new_line(): self.skip()
                self.put("["); self.put("]")
            else: self.take(); self.take()
        else:
            for x in ("genesis", "[", "]"): self.put(x)
            line, k = self.cur["line"], self.i             # 'gensis[] shuru', '[] shuru' or only 'shuru'
            while self.t[k]["line"] == line and self.t[k]["term"] not in STARTERS | set(STATEMENTS) | {"~"}: k += 1
            if self.t[k]["term"] == "shuru" and self.t[k]["line"] == line: self.i = k
            else:                                          # no header at all
                self.balance += 1; self.put("shuru"); self.body(self.cur)
                return self.finish_main(start)
        self.shuru("genesis[]"); self.finish_main(start)

    def finish_main(self, start):
        self.early_close({"$"})
        self.after_block()
        self.in_main = False
        self.main_tokens = self.out[start:]; del self.out[start:]

    def on_line(self, *words):
        """The first of these words later on this line, if any."""
        for x in self.t[self.i:]:
            if x["line"] != self.cur["line"]: return None
            if x["term"] in words: return x["term"]

    in_main, main_tokens, header = False, None, None

    def program(self):
        while self.term != "$":
            t, done = self.term, self.main_tokens is not None
            if done and t not in ("formula", "inert"):
                self.here("a program has only one main block 'genesis[]'" if t == "genesis"
                          else "nothing can be written after the 'khatam' of the main block")
                self.skip()
                while self.term not in ("formula", "inert", "$"): self.skip()
            elif t in ("formula", "inert"):
                if done: self.here(f"'{t}' must be written before the main block 'genesis[]'")
                if t == "formula": self.formula()
                else: self.take(); self.declaration("inert")
            elif t == "genesis": self.main()
            elif t == "khatam": self.here("extra 'khatam': there is no open block"); self.balance += 1; self.skip()
            elif t == "ID" and self.similar(["formula", "inert", "genesis"]):
                near = suggest(self.cur["lexeme"], ["formula", "inert", "genesis"])
                self.here(f"Unknown word '{self.cur['lexeme']}'{did_you_mean(near)}"); self.become(near[0])
            elif t == "ID" and self.peek()["term"] == "[" and self.on_line("->"):
                self.here(f"missing 'formula' before '{self.cur['lexeme']}'")
                self.t.insert(self.i, {**self.cur, "lexeme": "formula", "term": "formula"})
            elif t not in STARTERS and self.on_line("genesis", "formula", "inert"):
                self.here(f"unexpected '{self.cur['lexeme']}' before '{self.on_line('genesis', 'formula', 'inert')}'")
                while self.term not in ("genesis", "formula", "inert"): self.skip()
            elif any(x["term"] == "genesis" for x in self.t[self.i:]):
                if t == "mix":
                    self.here("a 'mix' variable cannot be global: use 'inert', or declare it inside 'genesis[]'")
                    self.discard(lambda: (self.skip(), self.poison.update(self.declaration("mix"))))
                else:
                    if t != "BAD": self.here("a statement must be inside the main block 'genesis[] shuru ... khatam'")
                    self.discard(self.statement)
            else:
                self.here("the main block must start with 'genesis[] shuru'"); self.main()
        if self.main_tokens is None:
            if not self.cut: self.after("the main block 'genesis[] shuru ... khatam' is missing")
            for x in ("genesis", "[", "]", "shuru", "khatam"): self.put(x)
        else: self.out += self.main_tokens


def recover(stream):
    """Returns the finished Recovery: .errors (syntax errors) and .out (repaired tokens)."""
    r = Recovery(stream)
    r.program()
    r.out = [{**t, "lexeme": t["term"]} if t.get("bad") == "fixed" and t["type"] == "Error" and t["term"] not in ("ID", "NUM", "REAL", "STR")
             else t for t in r.out]
    r.errors = sorted(dict.fromkeys(r.errors), key=lambda e: (e[1], e[2]))
    return r


def keep_real(errors, r):
    """Semantic errors of the repaired program, without those caused only by an earlier mistake."""
    kept, owner = [], {}
    free = sorted(r.nameless)
    for e in sorted(errors, key=lambda e: (e[1], e[2])):
        line, msg = e[1], e[3]
        if line in r.silent or "'?" in msg or "(?)" in msg: continue
        if any(f"'{p}'" in msg for p in r.poison): continue
        if any(msg.startswith(f"Formula '{f}' expects") or f" for '{f}' (" in msg for f in r.loose): continue
        if r.dropped and ("Not all control paths" in msg or "Unreachable" in msg): continue
        if "is not declared" in msg and (msg in owner or free and free[0] <= line):
            if msg not in owner: owner[msg] = free.pop(0)      # most likely the declaration that lost its name
            continue
        kept.append(e)
    return kept
