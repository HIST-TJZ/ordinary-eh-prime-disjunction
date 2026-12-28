# K = 9: finite research certificate (draft, not a completed EH theorem)

**Status: research candidate.** This directory records the G217 exact finite budget and a local formal algebraic component. It does not establish the complete implication from Elliott–Halberstam, full Lean verification of that implication, unconditional twin primes, or exact binary Goldbach.

Let G(N) mean that N is a sum of two primes, and T denote infinitely many pairs of primes at exact distance 2. The target is the inclusive global disjunction: assuming ordinary EH at a fixed exponent 511/512 ≤ θ < 1, either T holds or every sufficiently large even integer lies within distance 2 of a genuine Goldbach number. The intended alternative additionally gives both adjacent disjunctions for sufficiently large multiples of 6. Neither branch is separately proved here.

## Exact finite evidence

- θ = 511/512 = 0.998046875; K = 9.
- G217 ledger SHA-256: 26157951d130bdbee855c437354fdfa6039760d8ec05107acee370659cfcd7b0.
- Outer cost ratio 0.9194347418937768; strict margin 0.08056525810622318.
- Local expense 2.5188406514442248 < 2.8886901184618092; strict margin 0.36984946701758464.
- 73 finite guards recorded true; all six evidence SHA-256 hashes independently matched.
- The clean offline replay reproduced seven JSON files byte-for-byte. The local Adjacent.common Lean theorem was independently replayed in an empty trust-zero kernel (5169 reachable declarations; standard axioms only). This is a local algebra result, not a formalization of the EH implication.

Run `sha256sum -c SHA256SUMS`, then `bash replay.sh /tmp/replay-G217-new` in this directory (Python 3.11+ standard library, fresh output directory). The source reconstructs the finite arithmetic and independently checks the ledger. See notes/G211-G220.md and its preceding reports for the derivation and explicit open obligations. The local Lean file Adjacent.lean uses Lean 4.19.0 and mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b.

**Open proof obligations:** actual common-head Fourier signs, full ordinary EH transport of genuine prime densities, weighted window switch and genuine row/source identities, analytic limits and joint sieve errors, and the complete arithmetic implication and full Lean/dependency replay. No generalized EH or extra unproved analytic input is silently treated as established. The finite checks cannot in themselves establish the analytic hypotheses.

Published as a dated research record only, without claim of full proof or priority. Older verified packages and historical drafts remain preserved.
