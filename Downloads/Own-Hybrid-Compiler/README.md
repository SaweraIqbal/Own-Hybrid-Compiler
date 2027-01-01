# Own-Hybrid-Compiler (HC)

An interactive educational compiler and visualizer for the **HC** programming language, built in Python with a browser-based UI.

## Quick Start

Requires **Python 3** (standard library only — no external packages needed).

```powershell
python hc.py
```

Then open **http://localhost:8001** in your browser.

---

## Project Structure

| File | Responsibility |
| --- | --- |
| `hc.py` | Lexer, chained symbol tables, grammar transformations (left-recursion removal, left-factoring, `FIRST`/`FOLLOW`, LL(1) table), Recursive Descent parser & call tree, LL(1) parser & top-down parse tree, and HTTP server (`127.0.0.1:8001`). |
| `recovery.py` | Syntax error recovery: one clear message per mistake with a suggestion, and a repaired token list so semantic errors in the correct parts are still found. |
| `lr.py` | Bottom-up parser generators and shift-reduce engine for `LR(0)`, `SLR(1)`, `CLR(1)`, and `LALR(1)` (item sets, GOTO DFA, conflict detection, stack trace, and bottom-up parse tree). |
| `semantic.py` | Type checking, scope/mutability validation, control-path return checks, and unreachable-code detection. |
| `sdd.py` | L-attributed Syntax-Directed Definition (synthesized + inherited attributes) producing the annotated parse tree, AST, and per-step rule evaluation trace. |
| `run.py` | AST interpreter supporting interactive input (`absorb`). |
| `index.html` | Web UI with phase tabs, interactive SVG trees/diagrams, 20 built-in sample programs, and phase-filtered error reporting. |

---

## Compiler Phases in the UI

1. **Lexical Analyser**
   - Tokenizes HC source code into keywords, identifiers (max 64 chars), literals, operators, delimiters, and type brackets.
   - Displays token tables, whole-code DFA, and per-token DFA steps.

2. **Syntax Analyser**
   - **Top-Down:**
     - **Recursive Descent:** Indented call tree (numbered in call order, with recursion markers for active ancestors), input-based pseudo-code cards, and execution trace.
     - **LL(1) Parser:** Grammar preparation (ambiguity removal, left-recursion elimination, left-factoring), `FIRST`/`FOLLOW` sets, LL(1) parsing table, stack trace, and top-down parse tree rooted at `P`.
   - **Bottom-Up (`LR(0)`, `SLR(1)`, `CLR(1)`, `LALR(1)`):**
     - Numbered augmented grammar, `FOLLOW` sets (for `SLR(1)`), item-set DFA, parsing tables with SR/RR conflict detection, `LALR(1)` core-merge case analysis, shift-reduce stack simulation, and bottom-up parse tree.

3. **Semantic Analyser**
   - **SDD Rules:** Static productions + semantic rules alongside dynamic evaluation steps and computed values for the current program.
   - **Annotated Parse Tree & AST:** Visualizes synthesized (`type`, `val`, `node`, `names`, `list`) and inherited (`env`, `ret`, `loop`) attributes.
   - **Type Checks & Symbol Tables:** Chained scope tables and semantic diagnostics.

4. **Error Recovery & Execution**
   - `recovery.py` walks the program statement by statement, reports one error per mistake (`Unknown word 'agr', did you mean 'agar'?`), repairs the tokens, and marks unknown values with `?` so they cause no false semantic errors.
   - Errors are reported by phase (`Lexical`, `Syntax`, `Semantic`) and filtered according to the active phase tab in the UI.
   - Error-free programs are executed by `run.py` and their output is shown in the Console.

---

## HC Language Quick Reference

- **Entry & Blocks:** `genesis[] shuru ... khatam`
- **Comments:** `## single-line` and `#[ block comment ]#`
- **Types:** `atom` (integer), `real` (float), `text` (string), `state` (`on` / `off`), `chain<type, size>` (arrays), `vacuum` (void return)
- **Declarations:**
  - `mix x : atom <~ 5~` (mutable local variable)
  - `inert LIMIT : atom <~ 5~` (constant)
  - `formula square[n : atom] -> atom shuru yield n *: n~ khatam` (function)
- **Operators:** `+:`, `-:`, `*:`, `/:`, `%:`, `^:`, `==:`, `!=:`, `~=:`, `<:`, `<=:`, `>:`, `>=:`, `<~` (assignment), `@[i]` (array index), `and`, `or`, `not`, `boost`, `decline`
- **Control Flow:** `agar ... tu shuru ... khatam warna ...`, `jabtak ... shuru ... khatam`, `karo shuru ... khatam jabtak ...~`, `cycle i from 0 till 5 shuru ... khatam`, `skip~`, `ruko~`
- **I/O & Built-ins:** `emit`, `emitln`, `absorb`, `hypothesis`, `length`, `root`, `absval`, `halt`
