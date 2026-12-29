# K = 8: fixed-level ordinary EH research candidate

Timestamped candidate, not a completed binary Goldbach or twin-prime theorem. This draft targets the inclusive disjunction under ordinary EH at fixed `255/256 <= theta < 1`. The alternatives are infinitely many exact gap-2 prime pairs, or eventual approximate Goldbach of distance at most 2 (with the two-sided alternatives on sufficiently large multiples of 6).

## Verified scope

- Finite ledger G261: lower 0.47809207336; upper 0.45949314912; directed rational margin 0.018598924235; cost ratio 0.96109761012. 36 global and 512 local checks, seven evidence SHA256 hashes; eight JSON outputs reproduced. G262–265 independently check the finite bounds.
- G266–270 independently proved and replayed a **local ordinary-EH residue-sieve-square transport lemma** (EHReflect.Arithmetic.Mode.eh_cut_pair). The 18 local modules contain 249 theorem roots; 37,800 total dependent declarations reconstructed in an empty trust-zero Lean kernel. Only standard axioms propext, Classical.choice, Quot.sound.
- **Not established:** the full analytic transfer from the finite ledger to the actual arithmetic setting; the complete K8 conclusion and its full Lean proof. The stronger fully verified fixed-level theorem in this repository remains K497.

## Sources and replay

[Research source, finite checks, local Lean source and replay logs](K8-G270-research-and-local-Lean.zip). The frozen G270 source is retained byte-for-byte. Unpack it and read G270/README.md and G270/notes/G261-G270.md. Its original private-review status is historical; this repository publishes it here as an explicitly labelled research draft. The archive includes SHA256SUMS, finite.sh, replay.sh, lean.sh and the exact dependency graph/replay record.

The finite costs and verified local lemma are distinct acceptance categories. No extra distribution conjecture is assumed by the local comparison lemma; it does not by itself prove the global target at K8.
