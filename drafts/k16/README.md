# K = 16: finite research certificate (draft, not a completed EH theorem)

**Status: research candidate.** This directory records a conditional analytic approach and exact finite budget; it does not claim a complete proof under EH, full Lean verification, unconditional twin primes, or exact binary Goldbach. The original independently verified theorem packages and historical drafts remain unchanged.

Let G(N) mean N is the sum of two primes, and let T denote infinitely many pairs of primes with difference exactly 2. Target: under ordinary Elliott–Halberstam at a fixed exponent θ ≥ 1 − 2^(-16) = 65535/65536 (θ < 1), prove the global disjunction T or, for every sufficiently large even integer N, at least one of G(N−2), G(N), G(N+2). The stronger intended conclusion in the second branch is both adjacent disjunctions for sufficiently large multiples of 6 only. Neither branch is established separately here.

Ordinary EH(θ) is the prime distribution hypothesis
\[
\sum_{q\le Y^\theta}\max_{(a,q)=1}\left|\sum_{p\le Y,\ p\equiv a\pmod q}\log p -Y/\varphi(q)\right| \ll_{A,\theta} Y(\log Y)^{-A}
\]
for every A > 0, with p prime. No generalized EH or parity-breaking theorem is claimed.

## Exact finite budget

- G095 ledger SHA-256: e914c914946686e354644291e520b4e4d90e04d11c4b4d1e568442345527679d.
- Outer cost ratio 0.834151293459309, positive margin 0.165848706540691.
- Local cost ratio 0.5194654620571776, positive local margin 4.397066767716439.
- Opposite-side (odd) cost 6.27973225946819e-8 < 1/256.
- 51 recorded finite guard flags are true, four evidence hashes independently matched. These flags do not independently establish their analytic hypotheses.

Run `python3 verify_ledger.py` (Python standard library only) and `sha256sum -c SHA256SUMS` to check the exported rational ledger identities, strict inequalities, and attached evidence integrity. The verifier does not recompute the entire generating-function construction from scratch or prove the source equations. The accompanying notes document retained-head spectral truncation, the joint head exception, and the unital cancellation used for the improved finite candidate. The full private calculation was clean-replayed, but this publication contains the reviewed finite evidence and paper notes, not the private exploration or full environment.

**Open proof obligations:** actual ordinary EH to the new common fixed-rank/open-set densities and short-test spectral identities; real weighted-window switch, retained-head and local profile transport with all source conditions; full Lean formalization and independent kernel replay. The prior verified Lean packages do not automatically establish these new inputs.

Published as a dated research record only; no claim of priority or novelty beyond the evidence.
