# 普通 EH 条件下精确差6素数对或全偶数双侧近似哥德巴赫
# Exact gap six or two-sided approximate Goldbach for all even integers under ordinary Elliott–Halberstam

**条件性定理 / Conditional theorem.** 假设普通 Elliott–Halberstam (EH) 猜想对每个固定的 (0<\theta<1) 成立。记 G(N) 为 N 可表示为两个真素数的和，则以下至少一项成立：

1. 存在无限多个精确相差 6 的素数对 p, p+6。
2. 存在 N₀，使每个偶数 N≥N₀ 都满足 (G(N−6) ∨ G(N)) ∧ (G(N) ∨ G(N+6))。

The global inclusive disjunction requires ordinary EH, not GEH, GRH or BSD. The gap-six pairs need not be consecutive primes. The second alternative covers **all sufficiently large even integers**, not just multiples of six. It does not assert either branch separately, or exact Goldbach for every even integer. The development also establishes the disjunction at a particular implicitly defined fixed exponent strictly below 1 (see `Resolution.exponent`), without claiming a numerical level.

## Verification

- `Lean/EHReflect/BothSides.lean`: `StandardProblem.theta_all_even_both`, `psi_all_even_both`, `fixed_all_even_both`.
- `reports/Independent_build.log`: 324/324 modules, 3161 separately audited theorems, compiler-root audit passed.
- `reports/Independent_replay.log`: 46155 declarations rechecked in an empty trust-zero kernel environment; graph passed. Only Classical.choice, propext, Quot.sound.
- `reports/dependencies.tsv`: SHA256 bdb71cc43134325f4be968dd917a923f5d3786f96554b51a3bb199b22fc3d88f.

## Reproduce

Lean 4.19.0 (commit 6caaee842e94) and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. With pinned Mathlib and its dependencies built, run from Lean/:

```sh
MATHLIB_DIR=/path/to/pinned/mathlib4 python3 check.py
python3 verify_graph.py ../reports/dependencies.tsv
```

Machine checking is not external peer review. Archive only; no priority claim.
