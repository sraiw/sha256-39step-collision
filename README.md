# Exact Prefix Counts and Conditional Collision Costs for 39-Step SHA-256

Public verification and computational artifact suite accompanying the paper:

> **Exact Prefix Counts and Conditional Collision Costs for 39-Step SHA-256**  
> Sebastian R. Wain

The paper manuscript itself (`main.tex` / `main.pdf`) is distributed separately via IACR ePrint / arXiv.

## Repository Contents

- `verify_r39_breakthrough.py` — Self-contained deterministic verifier for the core 39-step conditional local-collision trace, carry-free transition counts, cross-step carry checks, and paper-level numeric claims.
- `verify_r39_live.c` — Standalone C verification harness for live witness/differential checks.
- `SHA256_R39_DualQ0.lean` — Lean 4 formalization of the dual-$q_0$ carry-free and constant-cancellation invariants.
- `audit_scripts/` — Supporting C/C++/Python solvers, algebraic solvers (`r39_algebraic_solver.h`, `r39_algebraic_solver.c`, `test_r39_algebraic_solver.c`), prefix census table (`T23.dat`), experimental logs (`logs/task-*.log`), and DIMACS CNF benchmarks (`sat_artifacts/c100_*.cnf`, `c103_*.cnf`, `c104_*.cnf`).

## Quick Verification

Run the Python verifier from the repository root:

```bash
python3 verify_r39_breakthrough.py
```

Compile and check the C algebraic solver unit tests:

```bash
cc -O3 -Wall -Wextra -Werror -std=c11 \
  audit_scripts/r39_algebraic_solver.c \
  audit_scripts/test_r39_algebraic_solver.c \
  -o /tmp/test_r39_algebraic_solver && /tmp/test_r39_algebraic_solver
```
