# Ordinary Elliott–Halberstam: fixed gap 2, K=91

**The conditional statement is independently Lean-kernel checked.** It is not an unconditional twin-prime or Goldbach theorem.

The exact theorem is `EHReflect.Arithmetic.Frozen91.fixed_gap2_91`, defined in `source/EHReflect/K91Theorem.lean`:

```lean
∀ {θ : ℝ}, 1 - 1 / ↑(2 ^ 91) ≤ θ → θ < 1 →
  ThetaAt θ ∨ PsiAt θ → GapTwo ∨ BothSides ∧ AllEvenNear
```

The only arithmetic hypothesis is ordinary EH at the displayed fixed exponent (log-prime `ThetaAt` or von Mangoldt `PsiAt`). The sum over all moduli ≤ X^θ of the maximum reduced-residue-class error is ≤ C_A X/(log X)^A for every natural A, eventually. No GEH, GRH, or external analytic reference bound is assumed. `eventual_not_bad91` uses the proved frozen reference cap, not a supplied hRef.

- GapTwo: for every natural X there exists a prime p≥X with p+2 prime.
- BothSides: for sufficiently large N divisible by 6, both G(N−2)∨G(N) and G(N)∨G(N+2).
- AllEvenNear: for every sufficiently large even N there is an exact two-prime Goldbach number G at distance ≤2.
- The result does not prove either branch separately; BothSides is restricted to multiples of six, not every even N.

## Evidence and trust boundary

All 1300 project files were compiled with Lean 4.19.0, exact source and dependency fingerprints and pinned Mathlib cache. Independent replay into a genuinely empty trust-zero Lean kernel rebuilt 68,996 declarations in the union of every safe project declaration and its dependencies (69,629 kernel constants including generated inductive constants). Final theorem closure: 60,501; eventual theorem closure: 60,207. All types and proof values were compared to the original imported proof terms. A second independent Python graph traversal passed. Only propext, Quot.sound, Classical.choice appear as axioms; unsafe/partial compiler roots were excluded, and the audited closure rejects such dependencies. This is Lean-kernel checking, not a proof of Lean's kernel or a different proof assistant independently checking Lean. See `audit/replay.log`, `audit/graph.log`, `audit/stage8-statement.log`, `audit/result.json`, `audit/dependencies.tsv`. The Lean source is the reproducible proof certificate. The private archive also contains exact build receipts and restore references; ordinary public distribution need not include the private restore identifiers.

## Reproduce

Use the official Lean 4.19.0 Linux x86_64 release, Mathlib v4.19.0 commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its pinned packages; run the official Mathlib cache command to obtain compiled dependencies. Exact versions and SHA256 receipts are in `toolchain/`. The release asset has a recorded download hash, not an independently signed upstream digest.

Portable preflight:
```sh
python3 build_verify.py --lean /absolute/lean-4.19.0-linux/bin/lean --mathlib /absolute/mathlib4 --preflight-only
```
Fresh compile and independent replay:
```sh
python3 build_verify.py --lean /absolute/lean-4.19.0-linux/bin/lean --mathlib /absolute/mathlib4 --output new-verification
```
This verifies pinned source, external and recursive hashes; builds project modules serially in topological order; verifies exact statements; exports and independently audits the dependency graph; and rechecks all declared proof terms from an empty kernel. Exact archived objects may instead be checked with `--existing-objects /absolute/path` to reuse their verified hashes while still performing the final independent replay. Fresh build receipts can differ in binary object encoding across paths/platforms; the source proof terms and kernel replay, not binary reproducibility on a different system, are the acceptance criterion. The current historical evidence is archived separately from future runs. No publication or endorsement is implied.
