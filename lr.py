# Bottom-up parsers: LR(0), SLR(1), CLR(1), LALR(1)
# Follows exact textbook / notes pipeline:
#   LR(0) & SLR(1): 1. Ambiguity -> 2. Augmented (+ FOLLOW for SLR) -> 3,4,5. Closure/GOTO DFA -> 6. Table -> 7. Stack -> 8. Parse Tree
#   CLR(1):         1. Ambiguity -> 2. Augmented -> 3. I0 Closure w/ lookahead -> 4,5,6. DFA w/ lookahead -> 7. Table -> 8. Stack & Tree
#   LALR(1):        Follows CLR(1), merges identical LR(0) cores, detects Case 1 / Case 2 / Case 3 -> Stack & Tree if conflict-free

def make(G, start):
    # Numbered productions: P0 is always the augmented start rule
    aug_head = start + "'"
    while aug_head in G:
        aug_head += "'"
    P = [(aug_head, [start])] + [(a, r) for a, alts in G.items() for r in alts]

    F = {a: set() for a in G}
    W = {a: set() for a in G}
    W[start] = {"$"}

    def first(seq):
        out = set()
        for x in seq:
            f = F[x] if x in G else {x}
            out |= f - {""}
            if "" not in f:
                return out
        return out | {""}

    size = None
    while size != (size := sum(map(len, [*F.values(), *W.values()]))):
        for a, r in P[1:]:
            F[a] |= first(r)
            for i, x in enumerate(r):
                if x in G:
                    f = first(r[i + 1:])
                    W[x] |= f - {""}
                    if "" in f:
                        W[x] |= W[a]

    terms = sorted({x for _, r in P for x in r if x not in G} | {"$"})
    nonterms = list(G.keys())

    def closure(items):
        seen = set(items)
        work = list(seen)
        while work:
            p, d, la = work.pop()
            r = P[p][1]
            if d < len(r) and r[d] in G:
                las = [None] if la is None else first(r[d + 1:] + [la]) - {""}
                for q, (a, _) in enumerate(P):
                    if a == r[d]:
                        for b in las:
                            if (q, 0, b) not in seen:
                                seen.add((q, 0, b))
                                work.append((q, 0, b))
        return frozenset(seen)

    def collect(la):
        S = [closure([(0, 0, la)])]
        ids = {S[0]: 0}
        go = {}
        for i, s in enumerate(S):
            moves = {}
            for p, d, l in sorted(s, key=lambda it: (it[0], it[1], it[2] or "")):
                if d < len(P[p][1]):
                    moves.setdefault(P[p][1][d], []).append((p, d + 1, l))
            for x, k in moves.items():
                n = closure(k)
                if n not in ids:
                    ids[n] = len(S)
                    S.append(n)
                go[i, x] = ids[n]
        return S, go

    def fmt_item(p, d, la):
        a, r = P[p]
        rhs = list(r)
        rhs.insert(d, "•")
        core = f"{a} → {' '.join(rhs)}"
        return core if la is None else f"[{core}, {la}]"

    def fmt_action_label(act):
        kind, n = act
        if kind == "acc":
            return "Accept"
        if kind == "s":
            return f"s{n}"
        if kind == "g":
            return str(n)
        return f"r{n}"

    lr0 = collect(None)
    lr1 = collect("$")
    clr_count = len(lr1[0])

    # Precompute LALR core merge map from CLR(1)
    core_map = {}
    clr_to_lalr = []
    for i, s in enumerate(lr1[0]):
        core = frozenset((p, d) for p, d, _ in s)
        if core not in core_map:
            core_map[core] = []
        core_map[core].append(i)
    merged_groups = [grp for grp in core_map.values() if len(grp) > 1]

    out = {}
    meta = {}

    for kind in ("LR(0)", "SLR(1)", "CLR(1)", "LALR(1)"):
        S, go = lr0 if kind in ("LR(0)", "SLR(1)") else lr1
        state_labels = [f"I{i}" for i in range(len(S))]
        if kind == "LALR(1)":
            cores = {}
            new = [cores.setdefault(frozenset((p, d) for p, d, _ in s), len(cores)) for s in S]
            merged = [set() for _ in cores]
            group_ids = [[] for _ in cores]
            for i, s in enumerate(S):
                merged[new[i]] |= s
                group_ids[new[i]].append(str(i))
            go = {(new[i], x): new[j] for (i, x), j in go.items()}
            S = merged
            state_labels = [f"I{','.join(g)}" if len(g) > 1 else f"I{g[0]}" for g in group_ids]

        # Build full action/goto table tracking ALL actions per cell (to show SR / RR conflicts like notes)
        T = {}          # single action for parsing (if conflict-free)
        cell_acts = {}  # (state, sym) -> list of actions
        bad = set()
        sr_conflicts = 0
        rr_conflicts = 0

        def put(k, v):
            lst = cell_acts.setdefault(k, [])
            if v not in lst:
                lst.append(v)
            if T.setdefault(k, v) != v:
                bad.add(k)

        for (i, x), j in go.items():
            if x in G:
                put((i, x), ("g", j))
            else:
                put((i, x), ("s", j))

        for i, s in enumerate(S):
            for p, d, la in s:
                a, r = P[p]
                if d == len(r):
                    if p == 0:
                        put((i, "$"), ("acc", 0))
                    else:
                        lookaheads = [la] if la is not None else (terms if kind == "LR(0)" else sorted(W[a]))
                        for t in lookaheads:
                            put((i, t), ("r", p))

        # Classify conflicts
        inadequate_states = sorted({i for (i, _) in bad})
        conflict_list = []
        for (i, sym) in sorted(bad, key=lambda k: (k[0], k[1])):
            acts = cell_acts[(i, sym)]
            kinds = {a[0] for a in acts}
            if "s" in kinds and "r" in kinds:
                ctype = "SR"
                sr_conflicts += 1
            elif "r" in kinds and len([a for a in acts if a[0] == "r"]) >= 2:
                ctype = "RR"
                rr_conflicts += 1
            else:
                ctype = "Conflict"
            lbl = " / ".join(fmt_action_label(a) for a in acts)
            conflict_list.append({
                "state": i,
                "label": state_labels[i],
                "symbol": sym,
                "type": ctype,
                "actions": lbl,
            })

        # Serialize transitions & grouped items for UI inspection
        transitions = {}
        for (i, x), j in go.items():
            transitions.setdefault(i, []).append([x, j, state_labels[j]])
        for i in transitions:
            transitions[i].sort(key=lambda t: t[0])

        # Determine LALR 3-case status
        lalr_case = None
        if kind == "LALR(1)":
            if len(bad) > 0:
                lalr_case = {
                    "num": 3,
                    "title": "Case 3: Cannot build LALR(1)",
                    "reason": f"Merging CLR(1) states introduced {sr_conflicts} SR and {rr_conflicts} RR conflict(s)."
                }
            elif len(S) < clr_count:
                lalr_case = {
                    "num": 1,
                    "title": "Case 1: DFA states reduced",
                    "reason": f"States reduced from {clr_count} (CLR) to {len(S)} (LALR) with zero conflicts."
                }
            else:
                lalr_case = {
                    "num": 2,
                    "title": "Case 2: DFA states remained same",
                    "reason": f"All {len(S)} states had distinct LR(0) cores; zero conflicts."
                }

        out[kind] = (T, len(bad), len(S))
        meta[kind] = {
            "stateLabels": state_labels,
            "items": [[fmt_item(p, d, la) for (p, d, la) in sorted(s)] for s in S],
            "transitions": transitions,
            "cellActs": {f"{i}|{sym}": " / ".join(fmt_action_label(a) for a in acts) for (i, sym), acts in cell_acts.items()},
            "badCells": [f"{i}|{sym}" for (i, sym) in bad],
            "inadequate": [state_labels[i] for i in inadequate_states],
            "conflictList": conflict_list,
            "sr": sr_conflicts,
            "rr": rr_conflicts,
            "clrStates": clr_count,
            "mergedGroups": [f"State {','.join(map(str, g))}" for g in merged_groups] if kind == "LALR(1)" else [],
            "lalrCase": lalr_case,
            "i0": [fmt_item(p, d, la) for (p, d, la) in sorted(S[0])],
        }

    info = {
        "augRule": f"{aug_head} → {start}",
        "productions": [[i, f"{a} → {' '.join(r) or 'ε'}"] for i, (a, r) in enumerate(P)],
        "follow": [[a, sorted(W[a])] for a in nonterms],
        "terms": terms,
        "nonterms": nonterms,
        "meta": meta,
    }
    return P, out, info


def parse(P, T, toks):
    st, nodes, rows, i = [0], [], [], 0
    seq = [(t["term"], t["lexeme"]) for t in toks] + [("$", "$")]
    while True:
        term, lex = seq[i]
        act = T.get((st[-1], term))
        log = len(rows) < 700
        if log:
            row = [" ".join(map(str, st)), " ".join(x[1] for x in seq[i:i + 8])]
        if not act:
            if log:
                rows.append(row + [f"error at '{lex}'"])
            return rows, None
        kind, n = act
        if kind == "s":
            if log:
                rows.append(row + [f"shift {lex} (s{n})"])
            st.append(n)
            nodes.append([lex])
            i += 1
            continue
        if kind == "acc":
            if log:
                rows.append(row + ["Accept"])
            return rows, nodes[0]
        a, r = P[n]
        if log:
            rows.append(row + [f"reduce r{n}: {a} → {' '.join(r) or 'ε'}"])
        k = len(r)
        kids = nodes[len(nodes) - k:]
        if k:
            del st[-k:], nodes[-k:]
        nodes.append([a] + (kids or [["ε"]]))
        nxt = T.get((st[-1], a))
        if not nxt:
            if log:
                rows.append([" ".join(map(str, st)), " ".join(x[1] for x in seq[i:i + 8]), f"goto error for {a}"])
            return rows, None
        st.append(nxt[1])
