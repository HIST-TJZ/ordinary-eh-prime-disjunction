# Explicit fixed ordinary EH level / 明确固定普通 EH 层级

**Conditional theorem (not an unconditional conjecture proof).** This independent snapshot strengthens the first verified archive by proving that the following single sufficient level of ordinary Elliott–Halberstam is enough:

$$t=1-2^{-4730868738},\qquad t\leq\theta<1.$$

The assumption is standard EH at the **one fixed** exponent θ, with every fixed log-power saving, for either the log-prime or von Mangoldt form (`Lean/EHReflect/OneContract.lean`). No GEH or other distribution assumption is required. The result is the same global disjunction:

1. Infinitely many pairs of genuine primes at exact distance 6 (not necessarily consecutive); **or**
2. For every sufficiently large multiple N of 6, at least one of N and N+6 is a sum of two genuine primes.

The stronger central-interval result is also included. This is a sufficient threshold, not a claim of sharpness; it is much closer to 1 than 0.999999. Neither branch is asserted separately, and EH is not proved.

**中文：** 对上述单个固定层级的普通 EH 假设，机器形式化地推出「无穷多差恰为6的真素数对」或「每个充分大的6倍数 N，N 或 N+6 至少一个是两真素数和」。阈值极端接近1，不声称 EH(0.999999) 足够，不声称无条件结果，不声称外部同行评议。

## Formal entry points

- `Lean/EHReflect/FifthContract.lean`: `StandardProblem.singletonLevel`.
- `Lean/EHReflect/FifthConclusion.lean`: `EHReflect.Resolution.Fifth.singleton_result`, `singleton_theta`, `singleton_psi`.
- `Lean/EHReflect/OneContract.lean`: ordinary EH at one exponent and exact `FixedResult` specification; `Contract.lean`: true-prime global disjunction.

The fixed parameters in FifthConclusion are `Plan 4834 4832 14692 34227`, `Speed.Params 34227 314143 19 419999`, and `e=419999*11264+2=4730868738`.

## Independent machine audit (2026-12-27)

- Lean 4.19.0 commit `6caaee842e94`; Mathlib pinned at `c44e0c8ee63ca166450922a373c7409c5d26b00b`, clean tracked checkouts checked.
- 322 previously independently compiled modules were confirmed byte-identical and reused; all 139 new/changed modules were independently compiled. All 461 project modules audited; 4,213 theorem dependency closures.
- Empty trust-zero kernel replay accepted 47,614 declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are used in the transitive dependencies.
- The regenerated graph exactly matches the frozen graph, SHA-256 `4f35f546678d1267763544027e121bbd48defa6e644e33f2e8a24a127b2778a7`. The verifying script was corrected to allow subsets of the three standard axioms in auxiliary theorems (no newly allowed axiom). No Lean proof source was changed.
- `reports/Independent_Verification.log` SHA-256 `d9f0c23486427d5c3a6c413b9013bb1f9a8114ff751f3b675ce53028d56353a8`, ends in `VERIFICATION PASS`.

To cold reproduce from this directory's Lean project: set up Lean 4.19.0 and the pinned mathlib cache, then `cd Lean; MATHLIB_DIR=/path/to/mathlib4 python3 check.py`. The checker builds from source, checks dependencies, and replays into an empty kernel. See the initial archive at repository root for the base construction's English proof and both language explanations. This later version provides its complete Lean formal derivation and verification, not a peer-reviewed paper.
