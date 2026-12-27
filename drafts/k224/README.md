# K=224: working candidate snapshot, NOT a verified theorem

Status: unpublished-in-the-mathematical-sense research draft; a public timestamp only.
This snapshot is not an end-to-end Lean proof. It contains a frozen conditional
proof ledger, numerical certificates and partial Lean sources; some transport
lemmas, final integration, and independent kernel replay remain incomplete.
The code is not a standalone build and references baseline modules from
the verified K497 version and work-in-progress transport modules.
No claim is made that the target follows from ordinary EH at this level yet.

Intended hypothesis: ordinary Elliott–Halberstam at θ ≥ 1−2^(-224), θ<1,
with the exact endpoint convention stated in the ledger.
Intended conclusion: infinitely many prime pairs at exact gap 2, OR
every sufficiently large even integer is within 2 of a genuine Goldbach number.
Neither branch separately nor exact pointwise Goldbach is claimed.

For the previously completed conditional theorem see the verified K497
directory. This draft must not be cited as a completed formalization.
The frozen ledger describes obligations; passing an individual module is
not evidence of the full dependency chain. Candidate files may change after
formal verification and audit.

The legacy-local directory contains reusable partial algebra from an older baseline; the target here is gap 2, not a published gap-6 claim.
