# Explicit ordinary Elliott–Halberstam level: gap six / adjacent Goldbach (v44)

Conditional theorem, independently kernel-checked 2026-12-27. Assume ordinary Elliott–Halberstam at one fixed exponent theta satisfying 1 - 2^(-2434) <= theta < 1, in either the theta-weighted or von Mangoldt-weighted form specified in Lean/EHReflect/OneContract.lean.

Then either infinitely many prime pairs p,p+6 exist (not necessarily consecutive), or for every sufficiently large multiple of six N, at least one of N and N+6 is a sum of two genuine primes. The theorem also supplies the central three-form pair statement. It does not establish either arm separately, twin primes, or exact eventual Goldbach.

[Complete source and independent verification](EH-Codex-v44-2434-verified.zip). SHA256: 52fab6e3aca435f561e25f2a0edb309ba112f79daebcca46d305d29855cbdb03.

Lean 4.19.0, 881 source modules; standard axiom audit, compiler root audit, empty trust-zero kernel replay, dependency graph and verification all passed. The original replay reached its shell time limit; the same hash-checked compiled objects were restaged and the replay completed. Dependency graph SHA256: fb02e2cc835b03ab2dcc34a9daefcba21531369345849ddd55bb17ad683ad37b. Only propext, Classical.choice and Quot.sound. Reproduction instructions and complete proof source are in the archive; this is not a peer-review claim.\n