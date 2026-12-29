# 双向微扭曲条件下的强化结论 / Both conclusions under two additional Möbius twists

**Status (2026-12-29):** a conditional corollary of two published analytic results, recorded here as a separate research direction. The ordinary-EH-only disjunction and its Lean verification remain unchanged. This section is not a new independent Lean formalization, not a proof of the additional hypotheses, and not an unconditional result.

## Fixed-level statement / 固定水平的条件性定理

For any fixed real \(0<\varepsilon<1\), assume all three of the following:
1. Ordinary Elliott–Halberstam at the single fixed exponent \(\theta_E=1-\varepsilon/2\).
2. The Huang–Li reflected Möbius-twisted EH hypothesis at exponent \(\eta_G=\varepsilon\), for the sequence \(\Lambda(n)\mu(N-n)\), uniformly in sufficiently large even \(N\).
3. The Murty–Vatwani shifted Möbius-twisted EH hypothesis at exponent \(\eta_T=\varepsilon\), for \(\Lambda(n)\mu(n+2)\).

Both twisted hypotheses retain their original endpoint-uniformity and residue-class conditions.

Then **both** of the following hold:
- There are infinitely many primes \(p\) for which \(p+2\) is prime.
- There exists \(N_0\) such that every even \(N\ge N_0\) is a sum of two genuine primes.

This replaces the *nearby* Goldbach statement by *exact* eventual Goldbach, and replaces the inclusive OR by an AND, at the cost of the two extra hypotheses. It does not infer the shifted twist from the reflected one.

## Proof / 推导

Choose the common divisor cutoff exponent
\[
\theta_0=1-\frac{3\varepsilon}{4}.
\]
Since \(\theta_E-\theta_0=\varepsilon/4>0\), the ordinary EH input covers the fixed logarithmic-factor overhead at exponent \(\theta_0\). Also \(1-\theta_0=3\varepsilon/4<\varepsilon\), so both twisted inputs cover the complementary level.

For the reflected sequence, apply Huang–Li, Theorem 1 and Corollary 1, retaining the exact moving divisor-switch cutoff \(n<N-kD\) and uniformity in the endpoint. This gives exact Goldbach for all sufficiently large even integers. For the fixed shift \(h=2\), apply Murty–Vatwani, Theorem 1.1(b), to obtain a positive linear lower bound for the von Mangoldt correlation \(\sum_{n\le X}\Lambda(n)\Lambda(n+2)\). Proper prime powers contribute negligibly, giving infinitely many genuine twin primes.

The full ordinary EH conjecture is not needed for this conditional corollary. More generally, any fixed ordinary level \(\theta\) and two fixed twisted levels \(\eta_G,\eta_T\) with \(\theta+\min(\eta_G,\eta_T)>1\) suffice. A single reflected twist is not sufficient for the claimed conjunction. This is a consequence of existing theorems, not a deduction of the two branches from the original disjunction.

中文：在单个固定水平普通 EH 以及上述反射、平移两个扭曲分布假设下，可同时推出充分大的强哥德巴赫和孪生素数猜想。两个额外扭曲假设均未在本仓库证明。现有普通 EH 二选一 Lean 结果仍保留独立意义。

## References

- Jing-Jing Huang and Huixi Li, *On the connection between the Goldbach conjecture and the Elliott-Halberstam conjecture*, Theorem 1 and Corollary 1, [arXiv:2005.03811v2](https://arxiv.org/abs/2005.03811).
- M. Ram Murty and Akshaa Vatwani, *Twin primes and the parity problem*, Journal of Number Theory 180 (2017), 643–659, Theorem 1.1, [author PDF](https://mrammurty-ai.github.io/TwinPrimes-Parity.pdf).
- *A Moving-Cut Correction to the Huang–Li Conditional Goldbach Argument*, [technical note](https://zenodo.org/records/21939906), concerning the exact switched cutoff and the necessity of the original endpoint-uniform formulation.
