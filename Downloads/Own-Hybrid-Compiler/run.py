"""Runs a program by walking the AST made by sdd.py."""
import math, sys

class Brk(Exception): pass
class Cnt(Exception): pass
class Ret(Exception): pass
class Halt(Exception): pass
class Failed(Exception): pass
class NeedInput(Exception): pass

def wrap(v):
    """atom is a signed 64-bit integer that wraps on overflow."""
    return (v + 2 ** 63) % 2 ** 64 - 2 ** 63 if type(v) is int else v

class Constant(list):
    """An inert chain: its elements cannot be changed."""

def run(ast, stdin=""):
    out, inp, steps, funcs, glob = [], stdin.split("\n")[:-1], [0], {}, {}
    line = [0]   # line of the statement that is running, for error messages
    words = []   # words of the current input line that are not read yet

    def fmt(v):
        if isinstance(v, bool): return "on" if v else "off"
        if isinstance(v, list): return "<| " + ", ".join(map(fmt, v)) + " |>"
        return f"{v:.4f}" if isinstance(v, float) else str(v)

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
        if t == "atom" and isinstance(v, float):   # only a negative power gives this
            if not v.is_integer(): raise RuntimeError(f"{v} is a real value, but an atom is needed here (a negative power gives a real)")
            return wrap(int(v))
        if t and t.startswith("chain<") and isinstance(v, list):
            return [cast(x, t[6:t.rindex(",")]) for x in v]
        return list(v) if isinstance(v, list) else v

    def default(t):
        if t.startswith("chain<"):
            e, n = t[6:-1].rsplit(",", 1)
            return [default(e) for _ in range(int(n))]
        return {"atom": 0, "real": 0.0, "text": "", "state": False}[t]

    def writable(c):
        if isinstance(c, Constant): raise RuntimeError("an inert chain cannot be changed")

    def slot(n, env):
        """(container, key) of a variable or a chain element."""
        if n["label"] == "index @":
            name, i = n["kids"][0]["label"][3:], cast(val(n["kids"][1], env), "atom")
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
        if len(K) == 1: return (not a) if op == "not" else wrap(-a)
        if op == "and": return a and val(K[1], env)
        if op == "or": return a or val(K[1], env)
        b = val(K[1], env)
        if op == "%:": a, b = cast(a, "atom"), cast(b, "atom")
        if op in ("/:", "%:"):
            if b == 0: raise RuntimeError("division by zero")
            if type(a) is int and type(b) is int:
                q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
                return q if op == "/:" else a - b * q
        if op == "^:":
            if abs(b) > 1000: raise RuntimeError("power is too large")
            if a == 0 and b < 0: raise RuntimeError("0 cannot have a negative power")
            if a < 0 and not float(b).is_integer(): raise RuntimeError("a negative number cannot have a fractional power")
        return wrap({"+:": lambda: a + b, "-:": lambda: a - b, "*:": lambda: a * b, "/:": lambda: a / b,
                "%:": lambda: math.fmod(a, b), "^:": lambda: a ** b, "==:": lambda: a == b,
                "!=:": lambda: a != b, "~=:": lambda: abs(a - b) < 1e-9,
                "<:": lambda: a < b, "<=:": lambda: a <= b, ">:": lambda: a > b, ">=:": lambda: a >= b}[op]())

    def call(name, args):
        if name == "length": return len(args[0])
        if name == "root":
            if args[0] < 0: raise RuntimeError("root of a negative number")
            return math.sqrt(args[0])
        if name == "absval": return abs(args[0])
        if name == "halt": cast(args[0], "atom"); raise Halt
        f = funcs[name]
        params, body = f["kids"][:-1], f["kids"][-1]
        local = {p["label"][6:]: a if isinstance(a, list) else cast(a, p["type"]) for p, a in zip(params, args)}
        caller = line[0]
        try: do(body, [glob, local])
        except Ret as r: return cast(r.args[0], f["type"])
        finally:
            if sys.exc_info()[0] in (None, Ret): line[0] = caller

    def do(n, env):
        steps[0] += 1
        if steps[0] > 100000: raise RuntimeError("stopped: too many steps (endless loop?)")
        L, K = n["label"], n["kids"]
        line[0] = n["line"] or line[0]
        if L == "Block":
            env = env + [{}]
            for s in K: do(s, env)
        elif L == "Declare":
            init = K[-1] if K[-1].get("init") else None
            for d in K[:-1] if init else K:
                env[-1][d["label"][3:]] = cast(val(init, env), n["type"]) if init else default(n["type"])
        elif L == "assign <~":
            v = val(K[1], env); c, k = slot(K[0], env); writable(c); c[k] = cast(v, K[0]["type"])
        elif L in ("inc boost", "dec decline"):
            c, k = slot(K[0], env); c[k] = wrap(c[k] + (1 if L[0] == "i" else -1))
        elif L.startswith("Call "): val(n, env)
        elif L == "If":
            if val(K[0], env): do(K[1], env)
            elif len(K) > 2: do(K[2]["kids"][0], env)
        elif L in ("While", "DoWhile"):
            cond, body = K if L == "While" else (K[1], K[0])
            first = L == "DoWhile"
            while True:
                if not first:
                    line[0] = cond["line"] or line[0]
                    if not val(cond, env): break
                first = False; steps[0] += 1
                try: do(body, env)
                except Brk: break
                except Cnt: pass
                if steps[0] > 100000: raise RuntimeError("stopped: too many steps (endless loop?)")
        elif L == "For":
            i, end = cast(val(K[1], env), "atom"), cast(val(K[2], env), "atom")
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
            c, k = slot(K[0], env); writable(c)
            while not words:
                if not inp: raise NeedInput
                row = inp.pop(0); words.extend(row.split()); out.append(row + "\n")
            raw, t = words.pop(0), K[0]["type"]
            def state(s):
                if s not in ("on", "off"): raise ValueError
                return s == "on"
            try: c[k] = {"atom": int, "real": float, "state": state}.get(t, str)(raw)
            except ValueError: raise RuntimeError(f"'{raw}' is not a valid {t} value")
        elif L == "Assert":
            if not val(K[0], env): raise Failed(f"Hypothesis failed at line {n['line']}: " + (val(K[1], env) if len(K) > 1 else n["src"]))

    try:
        for n in ast["kids"]:
            if n["label"].startswith("Formula "): funcs[n["label"][8:]] = n
        for n in ast["kids"]:
            if n["label"] == "Genesis": do(n["kids"][0], [glob])
            elif n["label"].startswith("Const "): 
                line[0] = n["line"]; v = cast(val(n["kids"][0], [glob]), n["type"])
                glob[n["label"][6:]] = Constant(v) if isinstance(v, list) else v
    except Halt: pass
    except NeedInput: out.append("\0")   # tells the page to ask for a value
    except Failed as e: out.append(f"\n{e}")
    except RecursionError: out.append(f"\nRuntime error at line {line[0]}: recursion is too deep")
    except Exception as e: out.append(f"\nRuntime error at line {line[0]}: {e}")
    return "".join(out)
