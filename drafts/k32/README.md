# K = 32: exact rational research candidate (not a completed Lean proof)

**Status:** Timestamped numerical/paper candidate, not an independently kernel-replayed theorem or a proof of Elliott–Halberstam (EH). The strongest independently replayed fixed-level result remains K = 497. This draft records a proposed improvement only.

For ordinary EH at a fixed exponent 1 − 2⁻³² ≤ θ < 1, the intended conclusion is the same inclusive disjunction as the verified versions: infinitely many twin prime pairs, or every sufficiently large even integer is within distance 2 of a true Goldbach number. The two-sided alternative is for sufficiently large multiples of six. Neither individual conjecture nor the unconditional disjunction is asserted here.

## Finite arithmetic record

| Quantity | Value / strict check |
|---|---:|
| K | 32 |
| Total fee ratio | 0.7556234246585207 < 1 |
| Margin | 0.2443765753414793 > 0 |
| Local margin | 0.19437521770239993 > 0 |
| Coarse fee (old scale) | 2.6214562307363884 < 2.622 |
| Near | 0.72323178681007 |
| High | 0.02831631537538246 |
| Far | 0.004075322473068155 |
| Opposite-side estimate | 0.00007698774229003132 < 1/256 |
| Recorded finite guards | 64 / 64 true |

Parameters include b = 3·2⁻¹⁹, d = 2⁻¹⁹, C = 3.595 and B = 0.8; the inner positive SOS profile uses λ = 38. This candidate combines a compact weighted coarse profile, fixed-node contact interpolation, an exact signed anchor cutoff (grade 96, W = 12, order 8), and a separate control of the far and opposite-side costs. The full analytical transfer to the primes and all proof interfaces remain to be independently verified/formalized; the finite ledger alone cannot establish them.

Run the included Python 3 check from this directory: python verify_ledger.py. It checks exact rational aggregate costs, strict margins, and input certificate hashes. It checks the recorded guard flags, not the underlying analytic assertions that generated them.

The exact numerical certificate was frozen before publication. Its original SHA-256 was 6e7c5645cceac4802c9856ce21168b1d3df5dc4af89f771693454799214d02dc; the public copy changes only the provenance path hiEvidence to a relative filename. The combined coarse certificate is unchanged (SHA-256 0f3bcdc07fb85c7bd3a0166b757ae24e6e7faa1a3f395c61a351ea5f0e2a0ff5). This is a compact public numerical record, not the full working source archive.
