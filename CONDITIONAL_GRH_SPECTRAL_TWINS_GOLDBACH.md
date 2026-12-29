# Conditional simultaneous twin primes and eventual binary Goldbach from GRH and additional L-function spectral bounds

**研究稿 / Working research note — 2026-12-30.** This is a conditional mathematical reduction, recorded for a public timestamp. It is **not** an unconditional solution, **not** a consequence of GRH alone, and **not** a Lean-verified theorem. The additional spectral bounds below have not been established by us. It is separate from the repository's ordinary Elliott–Halberstam disjunction.

## Statement and scope / 命题与假设

Let `GRH` denote the generalized Riemann hypothesis for Dirichlet L-functions (in particular, it can be assumed as part of a broader automorphic GRH). In addition, assume the following two independent spectral inputs.

### H1. A weakened Dirichlet L-function zero pair-correlation bound

Use the functions \(F_q(x,T;a)\) and \(F_q^+(x,T;a)\) of Kandhil, Languasco and Moree, [*Pair Correlation of zeros of Dirichlet L-Functions: A possible path towards the conjectures of Chowla, Elliott–Halberstam and Montgomery*](https://arxiv.org/abs/2411.19762), Conjecture 2 and Remark 2. In their notation, assume the relaxed bounds, for every fixed \(\epsilon>0\),

\[
 F_q(x,T;a),\ F_q^+(x,T;a)\ll_\epsilon \varphi(q)^{7/5} T x^\epsilon
\]

uniformly in \((a,q)=1\), \(q\le x^{1-\epsilon}\), and \(x^\epsilon\le T<x\). The functions are the weighted pair correlations of the zeros on the critical line, summed over Dirichlet characters modulo \(q\), with character weights at \(a\); the second uses only nonnegative ordinates, including central zeros. These are **additional assumptions**, not part of the assertion that each zero has real part \(1/2\).

The cited Remark 2, with \(\alpha=2/5\), gives a pointwise progression-error estimate
\[
 |\psi(y;q,a)-y/\varphi(q)|\ll_\epsilon y^{1/2+\epsilon}q^{-3/10}
\]
in its stated strict range. Summing over \(q\le X^{\beta}\) for any fixed \(\beta<5/7\) gives a power saving \(X^{1/2+7\beta/10+\epsilon}\). For \(y\le X^{0.9}\), the trivial progression-count bound (summed over the moduli) is \(O(X^{0.9}\log^2 X+X^\beta\log X)\); for larger \(y\) and \(\beta\le0.705\) the strict range of the pointwise bound is available uniformly. Thus this input implies ordinary Elliott–Halberstam at level \(\theta=0.705\), including the maximal endpoint form needed here. No restriction to well-factorable moduli is made.

### H2. An upper bound for a specified signed L-function spectral combination

Write \(L=\log X\). Use the two rows separately:

- **G:** every sufficiently large even \(X\), \(1\le n<X\), \(m=X-n\), \(a=X\).
- **T:** an unbounded sequence of \(X\), \(1\le n\le X\), \(m=n+2\), \(a=-2\).

Put
\[
\mathfrak S(a)=2\prod_{p>2}(1-(p-1)^{-2})
\prod_{p\mid a,\ p>2}\frac{p-1}{p-2},
\quad
\mathcal D_X f=\frac{L}{\mathfrak S(a)X}\sum_n\Lambda(n)\mu^2(m)f(m).
\]
For a squarefree product \(m=p_1p_2\) with distinct primes \(p_1<p_2\), write \(x_i=\log p_i/L\). Define
\[
 U_X(c)=\mathcal D_X\left(1_{\Omega(m)=2}x_1x_2\min(c,x_1)\right),\quad A_c=c(1-c).
\]
Assume **in both actual rows with the quantifiers above**
\[
  \limsup U_X(c)\le A_c/2,\qquad c=57/1000. \tag{H2}
\]
The value \(A_c/2\) is the reference integral \(\int_0^{1/2}\min(c,x)\,dx\); it is not known to be the true fixed-row limit. This upper bound concerns genuine two-factor composites, not the existence of a prime pair itself. It is an additional arithmetic spectral hypothesis; a reformulation using only L-function data and explicit transforms follows below.

**Conditional implication.** Under GRH + H1 + H2, there are infinitely many twin prime pairs, **and** every sufficiently large even integer is the sum of two primes. The proof has a strictly positive margin, does not identify the two rows, and does not claim a numerical effective finite threshold for Goldbach. The ordinary EH level used inside is 0.705 (equivalently \(K=-\log_2(0.295)\approx1.761213\)). Neither EH alone nor automorphic GRH alone suffices for the argument as written.

## Reduction and proof sketch of the semiprime gate

We record the analytic transfer and improved boundary estimate explicitly, to permit independent review.

Let \(h=1-\theta\), and let \(P_X=(\mathfrak S(a)X)^{-1}\sum_{n:m\text{ prime}}\Lambda(n)\log m\). For squarefree \(m\), let
\[
 \phi_t(m)=\sum_{d\mid m,\ \log d/L\le t}\mu(d),\quad Q_f(m)=\int f(t)\phi_t(m)\,dt.
\]
For fixed smooth \(f,g\) with upper support endpoints whose sum is strictly below \(\theta\), opening the two divisors and ordinary EH give the Selberg comparison identity
\[
 \mathcal D_X(Q_fQ_g)=\int f(t)g(t)\,dt+o(1). \tag{1}
\]
Here is the normalization behind (1). Squarefree divisor distributions use the local factors \(A=\prod_{p\nmid a}(1-1/[p(p-1)])\) and \(r(p)=(p-1)/(p^2-p-1)\) for \(p\nmid a\), with \(r(p)=0\) for \(p\mid a\). Expand \(\mu^2\) by square divisors, truncate at a sufficiently large fixed logarithmic power, and pay the remainder by divisor moments; ordinary EH with strict support room controls the retained moduli and their bounded divisor-multiplicity weights (via Cauchy and arbitrary logarithmic savings). If \(F,G\) are the upper primitives of \(f,g\), smooth compact extensions and Laplace inversion reduce the comparison multiplier to
\[
 \frac{LA}{\mathfrak S(a)}
 \prod_p\big[1-r(p)(p^{-z/L}+p^{-w/L}-p^{-(z+w)/L})\big].
\]
Dividing by \(\zeta(1+(z+w)/L)/(\zeta(1+z/L)\zeta(1+w/L))\) gives a convergent local-factor ratio; the normalized limit is \(zw/(z+w)\). Domination is polynomial on fixed positive real contours by the prime harmonic bound, and inversion gives (1). Factors dividing the moving \(a\) have a uniformly negligible variation on compact contours, using \(\sum_{p\mid a}\log p\ll L\). The same estimate holds for uniformly smooth test families localized near \(y=\log m/L=1\); outside fixed neighborhoods of \(1\) the contribution is negligible by divisor bounds.

Choose \(c+h<T<\theta/2\), and work in \(L^2(0,T)\). Along convergent subsequences of the bounded prime statistic, split the Gram form (1) by even and odd squarefree rank as \(E+O=I\), \(E,O\ge0\). Then \(J=E-O\) is a real self-adjoint contraction. The identity \(\phi_{y-t}=-\mu(m)\phi_t\) implies, by reflecting the right test in (1) with strict support room, that \(J\) has propagation at most \(h\). On \((0,T-h)\) the constant row is \(O1=P/2\), where \(P\) is the subsequential limit of \(P_X\): use a smooth half-partition with \(\psi_y(t)+\psi_y(y-t)=1\), for which \(Q_{\psi_y}=\Lambda(m)/(2L)\) on odd squarefree rank. Replacing the constant function by that partition in a test supported before \(T-h\) loses no Gram pairing, by the same reflection and propagation.

On even squarefree rank, the half integral of \((y-2t)\phi_t\) is \(x_1x_2\) at rank two and zero at higher even ranks, by the divisor mixed difference of the quadratic polynomial \(t^2-yt\). On rank two \(Q_{1_{[0,c]}}=\min(c,x_1)\) for \(y>2c\); lower \(y\) is negligible. Smooth approximation justified by (1) and the fixed-rank divisor-log moments gives
\[
 U_X(c)=(1-P_X/2)A_c-\langle 1_{[0,c]},[J,D]1\rangle+o(1),\qquad D(t)=t. \tag{2}
\]
In particular, the limiting identity is valid along every subsequence, not only averaged over even centers.

### Boundary improvement

The commutator in (2) is skew-adjoint. Only the cross-block between \(I=(\max(0,c-h),c)\) and \(I'=(c,c+h)\) contributes, because of propagation. Put \(u=\min(c,h)\) and \(v=h\). The block \(1_IJ1_{I'}\) has operator norm at most one. In orthonormal bases consisting of the normalized indicator and the centered linear coordinate on each interval, the finite-rank pairing with the commutator is bounded by the nuclear norm of
\[
 \sqrt{uv}\begin{pmatrix}(u+v)/2&v/\sqrt{12}\\-u/\sqrt{12}&0\end{pmatrix}.
\]
Its sum of singular values is \(\sqrt{uv}(u+v)/\sqrt3\), by the two-by-two trace-and-determinant formula. Hence
\[
 P_X\ge 2\left(1-\frac{U_X(c)+e}{A_c}\right)+o(1),
 \qquad e=\frac{\sqrt{uv}(u+v)}{\sqrt3}. \tag{3}
\]
This bound uses the unequal boundary intervals, rather than charging \(h^2\) indiscriminately.

Take \(\theta=0.705\), \(h=59/200=0.295\), \(c=57/1000=0.057\). The strict opening \(c<(1-3h)/2=0.0575\) holds. Then \(u=c\), \(v=h\), \(A_c=0.053751\), and \(e<0.026354\). Under H2, (3) gives
\[
 \liminf P_X >0.0194
\]
on each of the two specified rows. All proper prime powers in the other coordinate have negligible total weight \(O(\sqrt X\log^3 X)\). The positive lower bound consequently forces a genuine prime pair for every sufficiently large even \(X\) in G, and an unbounded collection of genuine gap-two prime pairs in T. This proves the stated conditional implication (subject to the analytic reduction above being independently reviewed).

## Exact L-function formulation of H2

The identity \(\min(c,x_1)=\int_0^c 1_{x_1\ge t}\,dt\) rewrites the weight using two prime factors. Define \(b_t(p)=\log p\,1_{p\ge X^t}\) on genuine primes and zero elsewhere. Let
\[
 A_X(m)=\frac{1}{2L^2}\int_0^c (b_t*b_t)(m)\,dt
\]
for \(0<m\le X+2\), where \(*\) denotes Dirichlet convolution. Equal-factor squares have negligible weight. Thus \(U_X(c)=L(\mathfrak S(a)X)^{-1}\sum_n\Lambda(n) A_X(m)+o(1)\).

For G, use characters of \((\mathbb Z/X\mathbb Z)^*\), taking \(A_X\) restricted to \(m<X\); removing nonunits costs only negligible prime-power terms. Set \(\widehat A(\chi)=\sum_m A_X(m)\chi(m)\), \(\widehat B_0(\chi)=\sum_{n<X}\Lambda(n)\chi(n)\). Since \(m\equiv -n\), the normalized spectral expression is
\[
 \frac{L}{\mathfrak S(a)X\varphi(X)}
 \sum_\chi \chi(-1)\widehat A(\chi)\overline{\widehat B_0(\chi)} .
\]
The same-position pairing is negligible (true distinct semiprimes are not prime powers), so the reflection is twice the even-character contribution, or minus twice the odd-character contribution, up to negligible terms.

For fixed gap T choose a prime \(Q>X+2\) of size \(O(X)\). The corresponding expression has no reflection factor and uses \(\widehat B_+(\chi)=\sum_{n\le X}\Lambda(n)\chi(n+2)\). This is still a combination of ordinary character prime sums: expand \(\chi(u+2)\) on the multiplicative group in its character basis, with explicit coefficients
\[
 c_{\chi,\eta}=\frac{1}{Q-1}\sum_{u\in\mathbb F_Q^*}\chi(u+2)\overline{\eta(u)},\qquad
 \widehat B_+(\chi)=\sum_\eta c_{\chi,\eta}\sum_{n\le X}\Lambda(n)\eta(n).
\]
The coefficients are Jacobi-type character sums; the reduction itself is exact and does not assert their mixed spectral cancellation.

The prime-only root transforms are recoverable from ordinary L-functions via
\[
 \sum_p (\log p)\chi(p)p^{-s}=\sum_{j\ge1}\mu(j)\left(-\frac{L'}{L}(js,\chi^j)\right),\qquad \Re s>1.
\]
Hence H2 can be expressed as a **one-sided joint spectral bound involving three character-prime transforms**, with explicit Mellin windows and Jacobi coefficients. It is not supplied by GRH alone: individual square-root estimates meet at the critical exponent when multiplied, and the needed signed cross-correlation does not follow merely from locations of zeros, standard absolute L-value moment estimates, or Rankin–Selberg at the same prime. No Hardy–Littlewood, ABC, BSD, or unqualified GEH assumption is used in this reduction.

## Research status

- H1 is an explicitly stated weakened pair-correlation hypothesis on Dirichlet L-functions, using the conditional implication in the cited paper. We are studying whether an automorphic L-function theory can establish it or a weaker low-height replacement.
- H2 is a separate hypothesis on the actual joint spectral combination. We are studying ways to derive its upper bound from such theory.
- The conditional implication above is a research proof sketch/claim for independent verification. It has not been independently peer-reviewed or Lean-formalized. Neither hypothesis is established here.
- This document does not alter the ordinary EH conditional disjunction presented elsewhere in this repository.
