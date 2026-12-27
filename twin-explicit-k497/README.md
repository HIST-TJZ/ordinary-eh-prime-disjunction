# Conditional twin-prime / near-Goldbach alternative, K = 497

This is a conditional result under one ordinary Elliott–Halberstam condition at a fixed level of distribution. It is not an unconditional proof of either twin primes or strong Goldbach.

The checked Lean theorem is `StandardProblem.gap2_497_both`:

```lean
theorem gap2_497_both {θ : ℝ}
    (hl : 1-1/((2^497:ℕ):ℝ)≤θ) (hu : θ<1)
    (h : ThetaAt θ ∨ PsiAt θ) :
    GapTwo ∨ (BothSides ∧ AllEvenNear)
```

Here `ThetaAt` and `PsiAt` are the explicit ordinary EH prime-log and von Mangoldt versions defined in `EHReflect/OneContract.lean`, with the unweighted sum of maxima over reduced residue classes, over moduli through X^θ. Only one form is required. The condition may be taken at θ = 1−2⁻⁴⁹⁷.

* `GapTwo`: arbitrarily large primes p with p+2 prime.
* `BothSides`: for every sufficiently large multiple N of 6, both (G(N−2) or G(N)) and (G(N) or G(N+2)) hold, where G is true two-prime representation.
* `AllEvenNear`: every sufficiently large even N has a G with G ≤ N+2 and N ≤ G+2 and a two-prime representation. The constructive proof uses N or N±2.

The two alternatives are disjunctive, not necessarily exclusive. No claim is made that either branch is independently proven or that a counterexample to strong Goldbach is ruled out.

## Verification

Pinned toolchain: Lean 4.19.0 (commit 6caaee842e94) and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. With these installed and cached, run from `Lean/`:

```sh
MATHLIB_DIR=/path/to/mathlib4 python3 check.py
```

This recompiles the entire portable source dependency graph, performs kernel axiom and compiler-root checks, and independently re-inserts the full safe declaration dependency closure into an empty trust-zero Lean kernel. The checker verifies the graph closure and exact target. No native_decide, sorry, admit, or custom proof axiom is used. Standard axioms are propext, Classical.choice, Quot.sound. The input EH is an explicit theorem argument, not a global axiom.

## Checked result

- 1,559 project modules; 28,928 safe declarations and 24,434 theorems in the separate axiom audit.
- 72,014 declarations re-inserted in an empty trust-zero Lean kernel; 72,603 total rebuilt constants. The target dependency closure contains 60,949 declarations, including 18,873 project ancestors.
- Graph SHA-256: `53b0d157533e32a2992fce9132f61ac190cdb320f4eb7e5b3c962bda362afb10`.
- Verification transcript SHA-256: `4cd2189b8c07c63073e2cdfb87cf04751a7d8740206332b6870682ec3d399b32`.
