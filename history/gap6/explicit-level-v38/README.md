# Ordinary EH at an explicit level: gap-six / adjacent Goldbach disjunction (v38)

This is a timestamped, independently verified conditional result. It is separate from the earlier all-even and gap-two variants.

Fix a real exponent `theta` with `1 - 2^(-13378) <= theta < 1`. Assume ordinary Elliott-Halberstam at this single exponent, with every fixed logarithmic saving, for the standard prime-weighted arithmetic-progression error (or its von Mangoldt version separately).

Then for every sufficiently large multiple of 6, N, there exists an integer n in [N/3, 2N/3] such that at least two of n, N-n and N+6-n are prime. Consequently at least one of:
- Infinitely many prime pairs p, p+6.
- For every sufficiently large multiple of 6, N or N+6 is a sum of two primes.

This is a global disjunction, not a proof of either branch separately, not an unconditional result, not a numerical lower bound on the actual EH exponent, and not an all-even version of the explicit-level theorem.

The complete source and independent verification record are included in the [archive](EH-Codex-v38-13378-verified.zip). Archive SHA-256: `1e312e5151c5b716a9fa9fc8d49afdaa8b200bf09542a327a1ec7fc123d9f10a`.

Independent verification: 767 Lean 4.19.0 modules; compiler roots, empty-kernel replay and proof dependency graph passed. Standard axioms only: Classical.choice, Quot.sound, propext. Graph SHA-256: `60dca6033095a8918dce5eccc2c373fd59ad9ce625169ef29af7004e1aba34ed`. Entry points appear in the archive's Lean/EHReflect/OppConclusion.lean (alternate_result, alternate_theta, alternate_psi); the exact statement and numerical level are in the associated contract modules. See the archive's README and reports/Lean_audit_v38.txt for reproduction instructions and the completed independent audit.
