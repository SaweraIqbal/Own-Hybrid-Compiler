"""Runs a program by walking the AST made by sdd.py."""
import math

class Brk(Exception): pass
class Cnt(Exception): pass
class Ret(Exception): pass
class Halt(Exception): pass
class NeedInput(Exception): pass

def run(ast, stdin=""):
    out, inp, steps, funcs, glob = [], stdin.split("\n")[:-1], [0], {}, {}

    def fmt(v):
        if isinstance(v, bool): return "on" if v else "off"
        if isinstance(v, list): return "<| " + ", ".join(map(fmt, v)) + " |>"
        return str(v)

    def decode_string(raw):
        escapes = {"n": "\n", "t": "\t", '"': '"', "\\": "\\"}
        decoded, i = [], 0
        while i < len(raw):
            if raw[i] == "\\":
                decoded.append(escapes[raw[i + 1]])
                i += 2
            else:
                decoded.append(raw[i])
                i += 1
        return "".join(decoded)

    def scope(env, name):
        for s in reversed(env):
            if name in s: return s
        raise RuntimeError("unknown name " + name)

    def cast(v, t):
        if t == "real" and type(v) is int: return float(v)
        if t and t.startswith("chain<") and isinstance(v, list):
            return [cast(x, t[6:t.rindex(",")]) for x in v]
        return list(v) if isinstance(v, list) else v

    def default(t):
        if t.startswith("chain<"):
            e, n = t[6:-1].rsplit(",", 1)
            return [default(e) for _ in range(int(n))]
        return {"atom": 0, "real": 0.0, "text": "", "state": False}[t]

    def slot(n, env):
        """(container, key) of a variable or a chain element."""
        if n["label"] == "index @":
            name, i = n["kids"][0]["label"][3:], val(n["kids"][1], env)
            arr = scope(env, name)[name]
            if not 0 <= i < len(arr): raise RuntimeError(f"index {i} is outside {name}")
            return arr, i
        name = n["label"][3:]
        return scope(env, name), name

    def val(n, env):
        L, K = n["label"], n["kids"]
        if L.startswith("Id ") or L == "index @":
            c, k = slot(n, env); return c[k]
        if L.startswith("NUM "): return int(L[4:])
        if L.startswith("REAL "): return float(L[5:])
        if L.startswith("STR "): return decode_string(L[5:-1])
        if L in ("Const on", "Const off"): return L == "Const on"
        if L.startswith("Chain"): return [val(c, env) for c in K]
        if L.startswith("Call "): return call(L[5:], [val(c, env) for c in K])
        op, a = L.split()[-1], val(K[0], env)
        if len(K) == 1: return (not a) if op == "not" else -a
        if op == "and": return a and val(K[1], env)
        if op == "or": return a or val(K[1], env)
        b = val(K[1], env)
        if op in ("/:", "%:"):
            if b == 0: raise RuntimeError("division by zero")
            if type(a) is int and type(b) is int:
                q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
                return q if op == "/:" else a - b * q
        if op == "^:" and abs(b) > 1000: raise RuntimeError("power is too large")
        return {"+:": lambda: a + b, "-:": lambda: a - b, "*:": lambda: a * b, "/:": lambda: a / b,
                "%:": lambda: math.fmod(a, b), "^:": lambda: a ** b, "==:": lambda: a == b,
                "!=:": lambda: a != b, "~=:": lambda: math.isclose(a, b, abs_tol=1e-6),
                "<:": lambda: a < b, "<=:": lambda: a <= b, ">:": lambda: a > b, ">=:": lambda: a >= b}[op]()

    def call(name, args):
        if name == "length": return len(args[0])
        if name == "root": return math.sqrt(args[0])
        if name == "absval": return abs(args[0])
        if name == "halt": raise Halt
        f = funcs[name]
        params, body = f["kids"][:-1], f["kids"][-1]
        local = {p["label"][6:]: cast(a, p["type"]) for p, a in zip(params, args)}
        try: do(body, [glob, local])
        except Ret as r: return cast(r.args[0], f["type"])

    def do(n, env):
        steps[0] += 1
        if steps[0] > 100000: raise RuntimeError("stopped: too many steps (endless loop?)")
        L, K = n["label"], n["kids"]
        if L == "Block":
            env = env + [{}]
            for s in K: do(s, env)
        elif L == "Declare":
            init = K[-1] if K[-1].get("init") else None
            for d in K[:-1] if init else K:
                env[-1][d["label"][3:]] = cast(val(init, env), n["type"]) if init else default(n["type"])
        elif L == "assign <~":
            v = val(K[1], env); c, k = slot(K[0], env); c[k] = cast(v, K[0]["type"])
        elif L in ("inc boost", "dec decline"):
            c, k = slot(K[0], env); c[k] += 1 if L[0] == "i" else -1
        elif L.startswith("Call "): val(n, env)
        elif L == "If":
            if val(K[0], env): do(K[1], env)
            elif len(K) > 2: do(K[2]["kids"][0], env)
        elif L in ("While", "DoWhile"):
            cond, body = K if L == "While" else (K[1], K[0])
            first = L == "DoWhile"
            while first or val(cond, env):
                first = False; steps[0] += 1
                try: do(body, env)
                except Brk: break
                except Cnt: pass
                if steps[0] > 100000: raise RuntimeError("stopped: too many steps (endless loop?)")
        elif L == "For":
            i, end = val(K[1], env), val(K[2], env)
            while i <= end:
                try: do(K[3], env + [{K[0]["label"][3:]: i}])
                except Brk: break
                except Cnt: pass
                i += 1
        elif L == "Break": raise Brk
        elif L == "Continue": raise Cnt
        elif L == "Return": raise Ret(val(K[0], env) if K else None)
        elif L in ("Print", "PrintLine"):
            out.append("".join(fmt(val(c, env)) for c in K) + ("\n" if L == "PrintLine" else ""))
            if sum(map(len, out)) > 20000: raise RuntimeError("stopped: output is too long")
        elif L == "Input":
            c, k = slot(K[0], env)
            if not inp: raise NeedInput
            raw, t = inp.pop(0), K[0]["type"]
            out.append(raw + "\n")
            def state(s):
                if s not in ("on", "off"): raise ValueError
                return s == "on"
            try: c[k] = {"atom": int, "real": float, "state": state}.get(t, str)(raw)
            except ValueError: raise RuntimeError(f"'{raw}' is not a valid {t} value")
        elif L == "Assert":
            if not val(K[0], env): raise RuntimeError("hypothesis failed " + (val(K[1], env) if len(K) > 1 else ""))

    try:
        for n in ast["kids"]:
            if n["label"].startswith("Formula "): funcs[n["label"][8:]] = n
        for n in ast["kids"]:
            if n["label"] == "Genesis": do(n["kids"][0], [glob])
            elif n["label"].startswith("Const "): glob[n["label"][6:]] = cast(val(n["kids"][0], [glob]), n["type"])
    except Halt: pass
    except NeedInput: out.append("\0")   # tells the page to ask for a value
    except RecursionError: out.append("\nRuntime error: recursion is too deep")
    except Exception as e: out.append(f"\nRuntime error: {e}")
    return "".join(out)
