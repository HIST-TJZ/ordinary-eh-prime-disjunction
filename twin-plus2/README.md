# 普通 EH 下孪生素数与 N+2 近似哥德巴赫二选一
# Twin primes or one-sided adjacent Goldbach under ordinary Elliott–Halberstam

**条件性定理 / Conditional theorem.** 假设普通 Elliott–Halberstam（EH）猜想在每个固定指数 \(0<\vartheta<1\) 成立，则以下至少一个成立：

1. 对任意 \(X\) 都存在素数 \(p\ge X\)，使 \(p+2\) 也为素数。
2. 存在 \(N_0\)，对每个满足 \(N\ge N_0\)、\(6\mid N\) 的整数，\(N\) 或 \(N+2\) 可表示为两个真素数之和。

The assertion is a global, inclusive disjunction. It establishes neither alternative separately and does not establish the EH hypothesis. It does not claim the N−2 version or unconditional Goldbach.

A stronger central-triple statement is checked: sufficiently large multiples of 6 have an integer n in the central third for which at least two of n, N−n, N+2−n are prime. The development also proves the sufficiency of a fixed nonnumerically specified exponent strictly below 1. No numerical EH threshold is claimed for this version.

## Verification and reading order

* `Lean/EHReflect/Contract.lean`: independent ordinary EH and exact target, importing only Mathlib.
* `Lean/EHReflect/CrossCheck.lean`: direct elaboration checks for the log-prime and von Mangoldt statements.
* `Lean/EHReflect/OneContract.lean`, `OneConclusion.lean`: existence of a fixed level and its sufficiency.
* `reports/Independent_build.log`: 323/323 modules, 3147 theorems separately audited, 4372 safe declarations. 228 modules rebuilt; 95 reused only when source bytes and transitive project dependencies match previously independently checked objects.
* `reports/Independent_replay.log`: empty trust-zero kernel replay of 46113 declarations, independent graph traversal; only propext, Classical.choice, Quot.sound. Graph SHA256: 3059bafce65fea9bbb4875c95051b509c046e147a4807277a1deafce7a6bd4bd.
* `reports/LocalTriangle.lean`: auxiliary finite combinatorial certificate, not an imported analytic hypothesis.

The source modifies the previously verified gap-six derivation in 18 modules, replacing the reflected shift with 2 and revising the local residue calculation at 3 (local factor 1/2). The variable switch, half-interval elimination, and remaining analytic chain are retained and were independently rechecked. The graph checker permits subsets of the three standard axioms and updates the forbidden gap predicate to GapTwo.

## Reproduce

Lean 4.19.0, commit 6caaee842e94, pinned Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. With the pinned Mathlib and its dependencies built, run from Lean/:

```sh
MATHLIB_DIR=/path/to/pinned/mathlib4 python3 check.py
python3 verify_graph.py ../reports/dependencies.tsv
```

Fresh clean build plus independent kernel replay can be computationally substantial. The logs are machine-verification evidence, not external peer review. Archive only, no priority claim.
