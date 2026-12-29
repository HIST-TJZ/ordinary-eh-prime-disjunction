# 普通 EH 条件下的孪生素数或近似哥德巴赫二选一
# Twin primes or approximate Goldbach under ordinary Elliott–Halberstam

## 双侧条件性定理 / Two-sided conditional theorem

假设普通 Elliott–Halberstam（EH）猜想对每个固定指数 0 < θ < 1 成立。令 G(N) 表示 N 可表示为两个真素数之和，则至少一项成立：

1. 存在无限多个精确差 2 的素数对 p,p+2。
2. 存在 N₀，使得每个充分大的 6 倍数 N 同时满足

   (G(N−2) ∨ G(N)) ∧ (G(N) ∨ G(N+2))，

   因而每个充分大的偶数距某个真哥德巴赫数至多 2。

Under ordinary EH alone, either infinitely many twin prime pairs exist, or every sufficiently large multiple of six satisfies the two-sided alternatives above, and every sufficiently large even integer is within distance 2 of a true Goldbach number.

This is a global inclusive disjunction, not a proof of either branch separately, ordinary EH itself, unconditional Goldbach or an unconditional twin prime theorem. The full ordinary-EH versions also prove the sufficiency of a fixed exponent strictly below one, without a numerical threshold.

- [双侧完整证明 / Two-sided verified statement and source](twin-bothsides/README.md)
- [双侧完整核验压缩包 / Two-sided verification archive](EH-TwinOrBothSides-verified-source.zip)
- 324 modules, 46145 declarations independently replayed in an empty trust-zero kernel, dependency graph audited, standard axioms only.

## 双向扭曲条件强化 / Both conclusions under two additional twists

**Additional conditional corollary (2026-12-29; literature-level deduction, not a new Lean verification).** For any fixed 0 < ε < 1, ordinary EH at the single level θ = 1 − ε/2 together with both reflected Möbius-twisted EH for Λ(n)μ(N−n) and shifted Möbius-twisted EH for Λ(n)μ(n+2), each at level ε with the original endpoint uniformity, implies **infinitely many twin prime pairs AND exact Goldbach for every sufficiently large even integer**. A common intermediate cutoff 1 − 3ε/4 leaves strict margins on both sides. This uses Huang–Li and Murty–Vatwani, not the original disjunction; the extra twists are not proved here. Full ordinary EH is unnecessary under these additional hypotheses. The existing ordinary-EH-only Lean records are unchanged.

中文：添加两个方向的微扭曲分布条件后，孪生素数与充分大的精确哥德巴赫可同时成立；原来仅需要普通 EH 的二选一证明不受影响。

* [Statement, proof reduction, and references / 条件、推导与原文](twisted-dual-conditional/README.md)

## 最强已独立核验的固定层级 / Strongest independently verified fixed-level ordinary EH: K = 91

**Fully Lean-kernel checked and independently replayed (2026-12-29).** Under ordinary EH at a single fixed exponent `1 - 2^(-91) <= theta < 1` (log-prime or von Mangoldt formulation), the theorem `EHReflect.Arithmetic.Frozen91.fixed_gap2_91` gives:

- Infinitely many prime pairs with gap exactly 2; **or**
- For every sufficiently large multiple of six, both `G(N-2) or G(N)` and `G(N) or G(N+2)` hold; and every sufficiently large even integer is within distance 2 of a true Goldbach number.

This is an inclusive global disjunction, not a proof of either branch individually, exact Goldbach for all even integers, or an unconditional result. No GEH, GRH, or separate analytic reference bound is assumed.

在单一普通 EH 指数达到 `1 - 2^(-91) <= theta < 1` 时，严格成立上述至少一支；六的倍数才具有双侧结论，所有充分大偶数的结论仍然是距离不超过 2 的近似哥德巴赫。

- [Verified theorem, complete source and reproduction instructions](twin-explicit-k91/README.md)
- [Portable source and verification ZIP](EH-twin-K91-verified.zip)
- 1,300 project modules, 68,996 declarations replayed into an empty trust-zero Lean kernel; 60,501 declarations in the final theorem's direct/transitive closure, separate dependency graph audit PASS; standard three axioms only.
- SHA-256 of public ZIP: `c9c96520cce148924b857b9908680de670bb344dfa267465b51a0733a5582b85`.

## Latest research candidate: K = 8 (exact finite ledger and local Lean replay; not a completed proof)

This timestamped candidate targets the same inclusive gap-2 / nearby-Goldbach disjunction under ordinary EH at fixed 255/256 <= theta < 1. The finite ledger has cost ratio 0.96109761012 and strict directed rational margin 0.018598924235; 36 global and 512 local checks passed. A local ordinary-EH residue-sieve-square transport theorem was independently replayed (18 modules, 249 theorem roots, 37,800 dependencies in an empty trust-zero kernel; standard axioms only). **The full analytic transfer and complete K8 Lean proof are not established. The strongest independently verified fixed-level theorem is K91 above.**

- [K8 scope, finite certificate and open obligations](drafts/k8/README.md)
- [Frozen source and independent local Lean replay archive](drafts/k8/K8-G270-research-and-local-Lean.zip)

## Earlier research candidate: K = 9 (exact finite ledger; not a completed Lean proof)

This timestamped research candidate targets the same gap-2 / nearby-Goldbach inclusive disjunction under ordinary EH at fixed `511/512 <= theta < 1`. The outer cost ratio is 0.9194347418937768 with positive margin 0.08056525810622318; local expense 2.5188406514442248 is strictly below 2.8886901184618092. All 73 finite guards and six evidence hashes passed; seven JSON outputs were independently clean-replayed. One local algebraic Lean theorem was independently kernel-replayed. The actual analytic transfer and complete Lean verification of the EH implication are **not finished**. This is not an unconditional result or a proof of either branch individually.

- [K9 draft, scope, exact ledger and open obligations](drafts/k9/README.md)
- [Reproducible offline finite certificate](drafts/k9/replay.sh)
- [Local algebraic Lean component](drafts/k9/lean/Adjacent.lean)

## Earlier research candidate: K = 16 (exact finite ledger; not a completed Lean proof)

This timestamped research candidate targets the same gap-2 / nearby-Goldbach disjunction under ordinary EH at fixed `1 - 2^(-16) <= theta < 1`. The exported ledger has outer ratio 0.834151293459309, positive margin 0.165848706540691, local ratio 0.5194654620571776, and 51 recorded finite guard flags. The actual analytic transfer, complete Lean formalization and independent kernel replay are **not finished**. This is not a proof of either branch or an unconditional result.

- [K16 draft, paper notes, exact ledger and limitations](drafts/k16/README.md)
- [Independent finite ledger verification script](drafts/k16/verify_ledger.py)

## Earlier research candidate: K = 32 (exact finite ledger; not a completed Lean proof)

This timestamped draft targets the same gap-2 / nearby-Goldbach disjunction under ordinary EH at a fixed exponent `1 - 2^(-32) <= theta < 1`. The recorded exact rational budget ratio is 0.7556234246585207 < 1, with positive margin 0.2443765753414793 and 64 recorded guards satisfied. The analytic transfer and complete independent kernel replay are **not finished**. The strongest independently verified fixed-level theorem is K = 91 above.

- [K32 candidate, exact numerical ledger, reproducibility and limitations](drafts/k32/README.md)
- [Finite arithmetic verification script](drafts/k32/verify_ledger.py)

## Earlier independently verified fixed-level ordinary EH: K = 497

The gap-2 result is independently kernel-replayed under the single ordinary EH condition `1 - 2^(-497) <= theta < 1` (log-prime or von Mangoldt). The inclusive alternatives are the same as above: infinitely many exact gap-2 prime pairs, or both two-sided alternatives for all sufficiently large multiples of 6 plus distance-at-most-2 near-Goldbach for all sufficiently large even integers. The theorem does not establish both branches or unconditional results.

- [Verified fixed-level statement and complete source](twin-explicit-k497/README.md)
- [Portable source and verification ZIP](EH-twin-K497-verified.zip)
- 1,559 project modules; 72,014 declarations re-inserted in an empty trust-zero kernel; independent dependency graph passed; standard axioms only.

## Explicit fixed-level ordinary EH: K = 898

The independently kernel-replayed gap-2 theorem now needs only ordinary EH at a fixed exponent `1 − 2^(-898) ≤ θ < 1` (log-prime or von Mangoldt formulation). It gives the same inclusive twin-primes OR two-sided/nearby-Goldbach conclusion above. It does not establish either branch individually or unconditional EH.

- [Verified fixed-level statement and complete source](twin-explicit-k898/README.md)
- [Source and verification ZIP](EH-twin-K898-verified.zip)
- 1,101 source modules plus root; 58,365 dependencies replayed in an empty trust-zero kernel; independent graph audit passed. Standard axioms only.

## 单侧版本 / One-sided N+2 variant

- [单侧证明 / Verified statement and source](twin-plus2/README.md)
- [单侧完整核验压缩包 / Verification archive](EH-TwinOrAdjacent-plus2-verified-source.zip)
- 323 modules, 46113 declarations independently replayed.

This repository is a timestamped research archive; machine verification is not independent external peer review. Earlier versions and experiments are retained unchanged in the [historical archive](history/README.md). Only the twin-prime versions are featured here.
