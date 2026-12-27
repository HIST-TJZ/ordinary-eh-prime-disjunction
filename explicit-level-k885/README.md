# Explicit fixed ordinary EH threshold: K = 885

**Conditional theorem (gap six, not gap two):** For any fixed 1 - 2^(-885) ≤ θ < 1, assume ordinary EH at level θ (the logarithmic-prime or von Mangoldt form). Then infinitely many genuine prime pairs p,p+6 exist, or every sufficiently large multiple N of six has N or N+6 expressible as the sum of two genuine primes. The theorem does not assert either arm separately, and does not prove ordinary EH or unconditional Goldbach.

The Lean endpoint is `EHReflect.Resolution.ABudgetPhysical885.closed885q34`, with type `StandardProblem.FixedResult (1 - 1/((2^885:ℕ):ℝ))`. The previously published full-EH twin and all-even results have different scopes; they do not inherit K=885.

## Reproducibility

- [Complete source, verification logs and dependency graph](EH-K885-verified.zip)
- SHA256: `97136589e568b4501a8c52daff87e2c42ce02bfa2cc7c063e94a62ebaf292f88`
- 1204/1204 frozen source modules individually hashed and checked; ten explicit level endpoints (1666,1602,1538,1474,1410,1346,1282,962,898,885) checked.
- 59237 declarations replayed into an empty trust-zero kernel environment; only propext, Quot.sound, Classical.choice.
- Graph SHA256: `b4b7b8bcbe4ca1741e476e7db2616a00fd2b198411144a4c294830549ccd29c8`
- Build-log SHA256: `e9497b2e7a3a01654da37106c0890bedaf73c53f247e899bad662484b8880588`
- Lean 4.19.0 (6caaee842e94), mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. See the archived README and Lean/check.py and verify_graph.py for verification. The incremental independent verifier check_reuse.py reuses only byte-identical source with recursively identical, previously individually verified imports.
- Independent internal verification, not external peer review.

Research timestamp, 2026-12-28. No claims are made for smaller experimental numerical budgets or for a fixed numerical EH threshold for the twin-prime branch.