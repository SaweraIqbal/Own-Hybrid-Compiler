"""Intermediate Code Generator (Phase 3 TAC & Phase 4 ICG) for HC.
Follows the 7 standard TAC forms and No-Node-Repetition Value-Numbered DAG."""

RELOPS = {"==:", "!=:", "~=:", "<:", "<=:", ">:", ">="}

class ICG:
    def __init__(self):
        self.base_addr = 100
        self.temp_id = 0
        self.tac = []          # {addr, tac, before, op, arg1, arg2, res}
        self.postfix = []      # {idx, context, infix, postfix}
        self.dag_nodes = []    # {id, op, left, right, label, expr, vars, isLeaf, hits}
        self.dag_map = {}      # (op, left, right) -> node_id
        self.dag_var = {}      # var_name -> node_id
        self.bp_trace = []     # {step, construct, op, list, target}
        self.bp_step = 0
        self.loop_stack = []

    def new_temp(self):
        self.temp_id += 1
        return f"t{self.temp_id}"

    def next_addr(self):
        return self.base_addr + len(self.tac)

    def emit_tac(self, op, arg1, arg2, res, tac_str=None):
        addr = self.next_addr()
        if tac_str is None:
            if op == "=":
                tac_str = f"{res} = {arg1}"
            elif op == "=[]":
                tac_str = f"{res} = {arg1}[{arg2}]"
            elif op == "[]=":
                tac_str = f"{res}[{arg2}] = {arg1}"
            elif op == "goto":
                tac_str = f"goto {res}"
            elif arg2:
                tac_str = f"{res} = {arg1} {op} {arg2}"
            else:
                tac_str = f"{res} = {op} {arg1}"
        self.tac.append({
            "addr": addr,
            "tac": tac_str,
            "before": tac_str,
            "op": op,
            "arg1": str(arg1) if arg1 is not None else "",
            "arg2": str(arg2) if arg2 is not None else "",
            "res": str(res) if res is not None else "",
        })
        return addr

    def bp_log(self, construct, op, lst, target="—"):
        self.bp_step += 1
        self.bp_trace.append({
            "step": self.bp_step,
            "construct": construct,
            "op": op,
            "list": "[" + ", ".join(map(str, lst)) + "]" if isinstance(lst, list) else str(lst),
            "target": str(target),
        })

    def backpatch(self, construct, lst, target):
        if not lst:
            return
        for addr in lst:
            pos = addr - self.base_addr
            if 0 <= pos < len(self.tac):
                self.tac[pos]["res"] = str(target)
                self.tac[pos]["tac"] = self.tac[pos]["tac"].replace("goto _", f"goto {target}")
        self.bp_log(construct, f"backpatch({lst}, {target})", lst, target)

    def merge(self, construct, l1, l2):
        merged = list(l1) + [x for x in l2 if x not in l1]
        self.bp_log(construct, f"merge({l1}, {l2})", merged, "—")
        return merged

    # ---------- Postfix (RPN) ----------
    def expr_infix_postfix(self, n):
        if not n:
            return "", ""
        L, K = n["label"], n.get("kids", [])
        if L.startswith("Id "):
            return L[3:], L[3:]
        if L.startswith("NUM "):
            return L[4:], L[4:]
        if L.startswith("REAL "):
            return L[5:], L[5:]
        if L.startswith("STR "):
            return L[4:], L[4:]
        if L in ("Const on", "Const off"):
            v = L.split()[1]
            return v, v
        if L == "index @":
            ai, ap = self.expr_infix_postfix(K[0])
            ii, ip = self.expr_infix_postfix(K[1])
            return f"{ai}[{ii}]", f"{ap} {ip} @"
        if L.startswith("Chain"):
            parts = [self.expr_infix_postfix(c) for c in K]
            return "<| " + ", ".join(p[0] for p in parts) + " |>", (" ".join(p[1] for p in parts) + f" chain({len(parts)})").strip()
        if L.startswith("Call "):
            fn = L[5:]
            parts = [self.expr_infix_postfix(c) for c in K]
            return f"{fn}[" + ", ".join(p[0] for p in parts) + "]", (" ".join(p[1] for p in parts) + f" call({fn},{len(parts)})").strip()
        op = L.split()[-1]
        if len(K) == 1:
            ai, ap = self.expr_infix_postfix(K[0])
            return f"{op} {ai}", f"{ap} {op}"
        ai, ap = self.expr_infix_postfix(K[0])
        bi, bp = self.expr_infix_postfix(K[1])
        return f"({ai} {op} {bi})", f"{ap} {bp} {op}"

    def _has_op(self, n):
        if not n:
            return False
        L = n.get("label", "")
        return not (L.startswith(("Id ", "NUM ", "REAL ", "STR ")) or L in ("Const on", "Const off"))

    def add_postfix(self, context, n):
        if not n or not self._has_op(n):
            return
        inf, post = self.expr_infix_postfix(n)
        if inf.startswith("(") and inf.endswith(")"):
            inf = inf[1:-1]
        self.postfix.append({"idx": len(self.postfix) + 1, "context": context, "infix": inf, "postfix": post})

    # ---------- DAG (No Node Repetition) ----------
    def dag_leaf(self, label):
        key = ("LEAF", label, None)
        if key in self.dag_map:
            return self.dag_map[key]
        nid = len(self.dag_nodes)
        self.dag_nodes.append({
            "id": nid, "op": label, "left": None, "right": None,
            "label": label, "expr": label, "vars": [], "isLeaf": True, "hits": 1
        })
        self.dag_map[key] = nid
        return nid

    def dag_expr(self, n):
        if not n:
            return self.dag_leaf("?")
        L, K = n["label"], n.get("kids", [])
        if L.startswith("Id "):
            name = L[3:]
            if name in self.dag_var:
                nid = self.dag_var[name]
                self.dag_nodes[nid]["hits"] += 1
                return nid
            nid = self.dag_leaf(name)
            if name not in self.dag_nodes[nid]["vars"]:
                self.dag_nodes[nid]["vars"].append(name)
            return nid
        if L.startswith("NUM "):
            return self.dag_leaf(L[4:])
        if L.startswith("REAL "):
            return self.dag_leaf(L[5:])
        if L.startswith("STR "):
            return self.dag_leaf(L[4:])
        if L in ("Const on", "Const off"):
            return self.dag_leaf(L.split()[1])
        if L == "index @":
            l_id, r_id = self.dag_expr(K[0]), self.dag_expr(K[1])
            key = ("@", l_id, r_id)
            if key in self.dag_map:
                nid = self.dag_map[key]
                self.dag_nodes[nid]["hits"] += 1
                return nid
            nid = len(self.dag_nodes)
            expr_s = f"{self.dag_nodes[l_id]['expr']}[{self.dag_nodes[r_id]['expr']}]"
            self.dag_nodes.append({"id": nid, "op": "@", "left": l_id, "right": r_id, "label": "@", "expr": expr_s, "vars": [], "isLeaf": False, "hits": 1})
            self.dag_map[key] = nid
            return nid
        if L.startswith("Call "):
            fn = L[5:]
            arg_ids = tuple(self.dag_expr(c) for c in K)
            key = (f"call:{fn}", arg_ids, None)
            if key in self.dag_map:
                nid = self.dag_map[key]
                self.dag_nodes[nid]["hits"] += 1
                return nid
            nid = len(self.dag_nodes)
            expr_s = f"{fn}[" + ", ".join(self.dag_nodes[i]["expr"] for i in arg_ids) + "]"
            self.dag_nodes.append({"id": nid, "op": f"{fn}()", "left": arg_ids[0] if arg_ids else None, "right": arg_ids[1] if len(arg_ids) > 1 else None, "label": f"{fn}()", "expr": expr_s, "vars": [], "isLeaf": False, "hits": 1})
            self.dag_map[key] = nid
            return nid
        if L.startswith("Chain"):
            c_ids = tuple(self.dag_expr(c) for c in K)
            nid = len(self.dag_nodes)
            expr_s = "<| " + ", ".join(self.dag_nodes[i]["expr"] for i in c_ids) + " |>"
            self.dag_nodes.append({"id": nid, "op": "chain", "left": c_ids[0] if c_ids else None, "right": c_ids[1] if len(c_ids) > 1 else None, "label": "chain", "expr": expr_s, "vars": [], "isLeaf": False, "hits": 1})
            return nid
        op = L.split()[-1]
        if len(K) == 1:
            l_id = self.dag_expr(K[0])
            key = (op, l_id, None)
            if key in self.dag_map:
                nid = self.dag_map[key]
                self.dag_nodes[nid]["hits"] += 1
                return nid
            nid = len(self.dag_nodes)
            expr_s = f"({op} {self.dag_nodes[l_id]['expr']})"
            self.dag_nodes.append({"id": nid, "op": op, "left": l_id, "right": None, "label": op, "expr": expr_s, "vars": [], "isLeaf": False, "hits": 1})
            self.dag_map[key] = nid
            return nid
        l_id, r_id = self.dag_expr(K[0]), self.dag_expr(K[1])
        key = (op, l_id, r_id)
        if key in self.dag_map:
            nid = self.dag_map[key]
            self.dag_nodes[nid]["hits"] += 1
            return nid
        nid = len(self.dag_nodes)
        expr_s = f"({self.dag_nodes[l_id]['expr']} {op} {self.dag_nodes[r_id]['expr']})"
        self.dag_nodes.append({"id": nid, "op": op, "left": l_id, "right": r_id, "label": op, "expr": expr_s, "vars": [], "isLeaf": False, "hits": 1})
        self.dag_map[key] = nid
        return nid

    def dag_assign(self, var_name, expr_node):
        nid = self.dag_expr(expr_node)
        for node in self.dag_nodes:
            if var_name in node["vars"] and node["id"] != nid:
                node["vars"].remove(var_name)
        if var_name not in self.dag_nodes[nid]["vars"]:
            self.dag_nodes[nid]["vars"].append(var_name)
        self.dag_var[var_name] = nid

    # ---------- 7-Form TAC Expression & Condition Generation ----------
    def gen_expr(self, n):
        if not n:
            return "?"
        L, K = n["label"], n.get("kids", [])
        if L.startswith("Id "):
            return L[3:]
        if L.startswith("NUM "):
            return L[4:]
        if L.startswith("REAL "):
            return L[5:]
        if L.startswith("STR "):
            return L[4:]
        if L in ("Const on", "Const off"):
            return L.split()[1]
        if L == "index @":
            arr = self.gen_expr(K[0])
            idx = self.gen_expr(K[1])
            t = self.new_temp()
            self.emit_tac("=[]", arr, idx, t)
            return t
        if L.startswith("Chain"):
            elems = [self.gen_expr(c) for c in K]
            t = self.new_temp()
            self.emit_tac("=", "<| " + ", ".join(elems) + " |>", "", t)
            return t
        if L.startswith("Call "):
            fn = L[5:]
            args = [self.gen_expr(c) for c in K]
            t = self.new_temp()
            self.emit_tac("call", fn, ", ".join(args), t, f"{t} = {fn}[{', '.join(args)}]")
            return t
        op = L.split()[-1]
        if len(K) == 1:
            a = self.gen_expr(K[0])
            t = self.new_temp()
            self.emit_tac(op, a, "", t)
            return t
        a = self.gen_expr(K[0])
        b = self.gen_expr(K[1])
        t = self.new_temp()
        self.emit_tac(op, a, b, t)
        return t

    def gen_cond(self, cond, construct):
        """Emit Rule 4: if (x relop y) goto _  and Rule 5: goto _  with makelist."""
        L, K = cond["label"], cond.get("kids", [])
        op = L.split()[-1] if L else ""
        if len(K) == 2 and op in RELOPS:
            x = self.gen_expr(K[0])
            y = self.gen_expr(K[1])
            t_addr = self.emit_tac(f"if {op}", x, y, "_", f"if ({x} {op} {y}) goto _")
        else:
            x = self.gen_expr(cond)
            t_addr = self.emit_tac("if ==:", x, "on", "_", f"if ({x} ==: on) goto _")
        f_addr = self.emit_tac("goto", "", "", "_", "goto _")
        truelist, falselist = [t_addr], [f_addr]
        self.bp_log(construct, f"makelist({t_addr}) [true]", truelist)
        self.bp_log(construct, f"makelist({f_addr}) [false]", falselist)
        return truelist, falselist

    # ---------- Statement Walk (Unified TAC + Backpatching + Postfix + DAG) ----------
    def gen_stmt(self, n):
        if not n:
            return
        L, K = n["label"], n.get("kids", [])
        if L in ("Program", "Genesis", "Block"):
            for c in K:
                self.gen_stmt(c)
        elif L.startswith("Const "):
            name = L[6:]
            self.add_postfix(f"const {name}", K[0])
            self.dag_assign(name, K[0])
            v = self.gen_expr(K[0])
            self.emit_tac("=", v, "", name)
        elif L.startswith("Formula "):
            self.gen_stmt(K[-1])
        elif L == "Declare":
            init = K[-1] if K and K[-1].get("init") else None
            decls = K[:-1] if init else K
            if init:
                for d in decls:
                    vname = d["label"][3:]
                    self.add_postfix(f"declare {vname}", init)
                    self.dag_assign(vname, init)
                    v = self.gen_expr(init)
                    self.emit_tac("=", v, "", vname)
        elif L == "assign <~":
            lhs, rhs = K[0], K[1]
            self.add_postfix(f"assign {lhs['label'][3:] if lhs['label'].startswith('Id ') else 'arr'}", rhs)
            if lhs["label"] == "index @":
                arr = self.gen_expr(lhs["kids"][0])
                idx = self.gen_expr(lhs["kids"][1])
                v = self.gen_expr(rhs)
                self.emit_tac("[]=", v, idx, arr)
            else:
                vname = lhs["label"][3:]
                self.dag_assign(vname, rhs)
                v = self.gen_expr(rhs)
                self.emit_tac("=", v, "", vname)
        elif L in ("inc boost", "dec decline"):
            op = "+:" if L == "inc boost" else "-:"
            vname = K[0]["label"][3:] if K[0]["label"].startswith("Id ") else self.gen_expr(K[0])
            t = self.new_temp()
            self.emit_tac(op, vname, "1", t)
            self.emit_tac("=", t, "", vname)
        elif L.startswith("Call "):
            self.add_postfix(f"call {L[5:]}", n)
            self.gen_expr(n)
        elif L in ("Print", "PrintLine"):
            for c in K:
                self.add_postfix("emit", c)
                if self._has_op(c):
                    self.dag_expr(c)
                v = self.gen_expr(c)
                self.emit_tac("emit", v, "", "", f"emit {v}")
        elif L == "Input":
            vname = K[0]["label"][3:] if K[0]["label"].startswith("Id ") else self.gen_expr(K[0])
            self.emit_tac("absorb", vname, "", "", f"absorb {vname}")
        elif L == "Return":
            if K:
                self.add_postfix("yield", K[0])
                if self._has_op(K[0]):
                    self.dag_expr(K[0])
                v = self.gen_expr(K[0])
                self.emit_tac("yield", v, "", "", f"yield {v}")
        elif L == "Assert":
            self.add_postfix("hypothesis", K[0])
            self.gen_expr(K[0])
        elif L == "If":
            cond, then_blk = K[0], K[1]
            else_node = K[2]["kids"][0] if len(K) > 2 else None
            self.add_postfix("if cond", cond)
            self.dag_expr(cond)
            truelist, falselist = self.gen_cond(cond, "If")
            self.backpatch("If", truelist, self.next_addr())
            self.gen_stmt(then_blk)
            if else_node:
                j_end = self.emit_tac("goto", "", "", "_", "goto _")
                self.bp_log("If-Else", f"makelist({j_end}) [next]", [j_end])
                self.backpatch("If-Else", falselist, self.next_addr())
                self.gen_stmt(else_node)
                self.backpatch("If-Else", [j_end], self.next_addr())
            else:
                self.backpatch("If", falselist, self.next_addr())
        elif L == "While":
            cond, body = K[0], K[1]
            self.add_postfix("while cond", cond)
            self.dag_expr(cond)
            m1 = self.next_addr()
            truelist, falselist = self.gen_cond(cond, "While")
            self.backpatch("While", truelist, self.next_addr())
            self.loop_stack.append({"brk": [], "cnt": []})
            self.gen_stmt(body)
            lp = self.loop_stack.pop()
            self.emit_tac("goto", "", "", str(m1))
            all_exit = self.merge("While", falselist, lp["brk"]) if lp["brk"] else falselist
            self.backpatch("While", all_exit, self.next_addr())
            if lp["cnt"]:
                self.backpatch("While", lp["cnt"], m1)
        elif L == "DoWhile":
            body, cond = K[0], K[1]
            self.add_postfix("do-while cond", cond)
            self.dag_expr(cond)
            m1 = self.next_addr()
            self.loop_stack.append({"brk": [], "cnt": []})
            self.gen_stmt(body)
            lp = self.loop_stack.pop()
            if lp["cnt"]:
                self.backpatch("DoWhile", lp["cnt"], self.next_addr())
            truelist, falselist = self.gen_cond(cond, "DoWhile")
            self.backpatch("DoWhile", truelist, m1)
            all_exit = self.merge("DoWhile", falselist, lp["brk"]) if lp["brk"] else falselist
            self.backpatch("DoWhile", all_exit, self.next_addr())
        elif L == "For":
            vname = K[0]["label"][3:]
            self.add_postfix(f"for start {vname}", K[1])
            self.add_postfix(f"for end {vname}", K[2])
            s_val = self.gen_expr(K[1])
            e_val = self.gen_expr(K[2])
            self.emit_tac("=", s_val, "", vname)
            m1 = self.next_addr()
            t_addr = self.emit_tac("if <=:", vname, e_val, "_", f"if ({vname} <=: {e_val}) goto _")
            f_addr = self.emit_tac("goto", "", "", "_", "goto _")
            self.bp_log("For", f"makelist({t_addr}) [true]", [t_addr])
            self.bp_log("For", f"makelist({f_addr}) [false]", [f_addr])
            self.backpatch("For", [t_addr], self.next_addr())
            self.loop_stack.append({"brk": [], "cnt": []})
            self.gen_stmt(K[3])
            lp = self.loop_stack.pop()
            inc_addr = self.next_addr()
            if lp["cnt"]:
                self.backpatch("For", lp["cnt"], inc_addr)
            t_inc = self.new_temp()
            self.emit_tac("+:", vname, "1", t_inc)
            self.emit_tac("=", t_inc, "", vname)
            self.emit_tac("goto", "", "", str(m1))
            all_exit = self.merge("For", [f_addr], lp["brk"]) if lp["brk"] else [f_addr]
            self.backpatch("For", all_exit, self.next_addr())
        elif L == "Break":
            addr = self.emit_tac("goto", "", "", "_", "goto _")
            if self.loop_stack:
                self.loop_stack[-1]["brk"].append(addr)
                self.bp_log("Break", f"makelist({addr}) [break]", [addr])
        elif L == "Continue":
            addr = self.emit_tac("goto", "", "", "_", "goto _")
            if self.loop_stack:
                self.loop_stack[-1]["cnt"].append(addr)
                self.bp_log("Continue", f"makelist({addr}) [continue]", [addr])

    def build_triples(self):
        temp_to_idx = {}
        triples, indirect_ptrs, indirect_triples = [], [], []
        for idx, row in enumerate(self.tac):
            def ref(val, for_indirect=False):
                if val in temp_to_idx:
                    ti = temp_to_idx[val]
                    return f"({self.base_addr + ti})" if for_indirect else f"({ti})"
                return val
            op = row["op"]
            a1, a2 = ref(row["arg1"], False), ref(row["arg2"], False)
            ia1, ia2 = ref(row["arg1"], True), ref(row["arg2"], True)
            res = row["res"]
            if res.startswith("t") and res[1:].isdigit():
                temp_to_idx[res] = idx
            if op == "=":
                triples.append({"idx": idx, "op": "=", "arg1": res, "arg2": a1})
                indirect_triples.append({"loc": f"({self.base_addr + idx})", "op": "=", "arg1": res, "arg2": ia1})
            else:
                triples.append({"idx": idx, "op": op, "arg1": a1, "arg2": a2 or res})
                indirect_triples.append({"loc": f"({self.base_addr + idx})", "op": op, "arg1": ia1, "arg2": ia2 or res})
            indirect_ptrs.append({"stmt": idx, "ptr": f"({self.base_addr + idx})"})
        return triples, indirect_ptrs, indirect_triples

    def build_dag_summary(self):
        return [
            {"id": n["id"], "op": n["op"], "expr": n["expr"], "hits": n["hits"], "vars": n["vars"]}
            for n in self.dag_nodes if not n["isLeaf"] and n["hits"] > 1
        ]


def generate(ast):
    if not ast:
        return None
    g = ICG()
    g.gen_stmt(ast)
    triples, indirect_ptrs, indirect_triples = g.build_triples()
    bp_code = [{"addr": t["addr"], "before": t["before"], "after": t["tac"]} for t in g.tac]
    return {
        "tac": g.tac,
        "triples": triples,
        "indirectPtrs": indirect_ptrs,
        "indirectTriples": indirect_triples,
        "postfix": g.postfix,
        "dagNodes": g.dag_nodes,
        "dagShared": g.build_dag_summary(),
        "backpatchCode": bp_code,
        "backpatchTrace": g.bp_trace,
    }
