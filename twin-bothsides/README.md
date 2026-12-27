# 普通 EH 条件下的孪生素数或近似哥德巴赫二选一（双侧扩展）
# Twin primes or two-sided approximate Goldbach under ordinary Elliott–Halberstam

**条件性定理 / Conditional theorem.** 假设普通 Elliott–Halberstam（EH）猜想对每个固定指数 0 < θ < 1 成立。定义 G(N) 为 N 是两个真素数之和。下列至少一项成立：

1. 存在无限多个精确间隔为 2 的素数对 p, p+2。
2. 存在 N₀，使每个充分大的 6 倍数 N 同时满足
   (G(N−2) ∨ G(N)) ∧ (G(N) ∨ G(N+2))；
   且每个充分大的偶数 N 距某个真哥德巴赫数至多 2。

This global inclusive disjunction requires only the ordinary EH hypothesis, not GEH, GRH or BSD. It does not assert either alternative separately, unconditional results, or exact Goldbach for every even integer. If N is a sufficiently large multiple of 6 and G(N) fails in the second branch, both neighbors must be Goldbach numbers. The second branch is not the assertion G(N−2) and G(N+2) for every N.

The development also proves sufficiency of an implicitly specified fixed exponent strictly below 1. No numerical exponent is claimed for the twin-prime disjunction.

## Verification

* `Lean/EHReflect/Contract.lean`: ordinary EH and the exact adjacent disjunction, with only Mathlib imported. The admissible bases are N ≡ 0 or 4 modulo 6.
* `Lean/EHReflect/BothSides.lean`: `StandardProblem.theta_both_sides`, `psi_both_sides`, `fixed_both_sides`; derives the two-sided and all-even distance-2 conclusions via the admissible base N or N−2.
* `reports/Independent_build.log`: 324/324 modules, 3176 separately audited theorems, compiler-root audit passed.
* `reports/Independent_replay.log`: 46145 declarations rechecked in an empty trust-zero kernel environment; graph audit passed. Axioms only Classical.choice, propext, Quot.sound.
* `reports/dependencies.tsv`: recorded dependency graph, SHA256 780302038805533090556b75de20a94e4ffff7daf06405a2c14f7369d5c4046d.

## Reproduce

Lean 4.19.0, commit 6caaee842e94, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. With pinned Mathlib and its dependencies built, run from Lean/:

```sh
MATHLIB_DIR=/path/to/pinned/mathlib4 python3 check.py
python3 verify_graph.py ../reports/dependencies.tsv
```

The logs record machine checking, not independent external peer review. Archive only; no priority claim.
