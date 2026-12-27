# Fixed-level ordinary Elliott–Halberstam: twin primes or nearby Goldbach (K = 898)

The Lean theorem `StandardProblem.gap2_898_both` assumes **only** a fixed-level ordinary Elliott–Halberstam hypothesis in either its log-prime (`ThetaAt`) or von Mangoldt (`PsiAt`) formulation, for a real exponent `θ` with `1 − 2^(-898) ≤ θ < 1`.

It concludes the inclusive disjunction:

1. Infinitely many prime pairs of exact gap 2 (`EHReflect.GapTwo`); **or**
2. Both of the following hold: every sufficiently large multiple of 6, N, satisfies `(G(N−2) ∨ G(N)) ∧ (G(N) ∨ G(N+2))`; every sufficiently large even integer has a Goldbach number at distance at most 2. `G(N)` means a sum of two genuine primes.

This does not identify which branch holds, assert both branches, prove unconditional Goldbach/twin primes, or prove EH. The fixed exponent addresses a strictly weaker hypothesis than the full ordinary EH assumption, but remains an extremely strong level-of-distribution hypothesis. No claim of peer review or priority is made. This repository is a timestamped research record.

## Verification

- 1,101 project source modules plus root; compiled under Lean 4.19.0 (`6caaee842e94`) and pinned mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- Kernel audit: 15,850 declarations, 12,993 theorems. Compiler roots audit passes.
- Independent empty trust-zero kernel replay: 58,365 dependencies; 58,953 total rebuilt constants. Independent graph: 58,365 nodes, 50,583 target closure, 9,149 project ancestors. All theorem dependencies are `propext`, `Classical.choice`, `Quot.sound` only.
- Graph SHA-256: `0e39b65daddaa4642b095a945753111938ced3cc5c634611b9a63ed852eae549`.
- `Lean/verification.log` is the successful local transcript with absolute workspace path prefixes made relative; source files and dependency graph are unmodified. The full source manifest is included.

## Rebuild

Install Lean 4.19.0 and mathlib at the pinned revision. From `Lean/`, run `lake update`, `lake exe cache get`, then `python check.py` (or set `MATHLIB_DIR` to the existing pinned mathlib checkout). The checker compiles all modules from source, verifies standard axioms and compiler roots, replays the dependency closure in a fresh trust-zero kernel, and compares the graph to the included reference. Source compilation may take over an hour. Style-only warnings are allowed; proof errors and unapproved axiom dependencies are not.

This archive is the verified gap-2 tier, not a publication of later exploratory K candidates.
