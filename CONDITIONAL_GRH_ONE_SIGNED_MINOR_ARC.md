# Grand GRH + one signed minor-arc hypothesis: simultaneous twin primes and eventual binary Goldbach

**Conditional research reduction, 30 December 2026.** The additional hypothesis below is OPEN. This is not a consequence of GRH alone, an unconditional proof, a peer-reviewed result, or a Lean-verified theorem. This independent reduction leaves the earlier two-input note and ordinary-EH disjunction unchanged.

## 1. The single additional hypothesis

Let grand GRH include GRH for Dirichlet L-functions (only that special case is used here, including RH for the zeta function). For even X tending to infinity write L=log X, Y=X^(9/100), R=X^(1/200), e(t)=exp(2πit). Define

$$F_X(\alpha)=\sum_{1\le n\le X}\Lambda(n)e(n\alpha),\quad B_X(\alpha)=\sum_{2\le m\le X+2}g_X(m)e(m\alpha).$$

Set g_X(m)=0 unless m is squarefree and every prime factor is at least Y. On rank j=Ω(m) use

$$g_j=-10^{-j}\frac{\sin((2j-3)\pi/19)}{\sin(\pi/19)}.$$

Only ranks 1,...,11 occur for sufficiently large X. The prime coefficient is 0.1; g_2=-0.01, g_3,...,g_10<0, g_11=0.

Let M_X consist of disjoint arcs |α−b/q|≤R/X on the circle for q≤R and reduced b/q. Let m_X be its complement. Define the actual affine products

$$I_G(\alpha)=F_X(\alpha)B_X(\alpha)e(-X\alpha),\quad I_T(\alpha)=F_X(\alpha)B_X(-\alpha)e(2\alpha).$$

For even a write

$$\mathfrak S(a)=2\prod_{p>2}(1-(p-1)^{-2})\prod_{p\mid a,\ p>2}\frac{p-1}{p-2}.$$

Put E_G(X)=L/(S(X)X) Re ∫_{m_X} I_G, E_T(X)=L/(S(2)X) Re ∫_{m_X} I_T, where S denotes this singular series.

**Signed Minor-Arc Hypothesis (SMA):** assume the single uniform one-sided estimate

$$\liminf_{X\to\infty,\ X\text{ even}}\min\{E_G(X),E_T(X)\}\ge-69/1000.$$

It is the same joint spectral condition in both actual affine geometries; it is NOT proved here or supplied by individual L-function zero locations. The uniform minimum preserves the pointwise G quantifier; only an unbounded sequence of T would be needed for twin-prime infinitude.

**Conditional theorem.** Grand GRH + SMA imply infinitely many twin prime pairs **AND** exact Goldbach for every sufficiently large even integer. No EH, GEH, twisted EH, or quantitative Chen lower bound is an extra assumption in this reduction.

## 2. True major-arc term under GRH

For a0=.09, set

$$J_j=\frac1{j!}\int_{x_i\ge a_0,\ \sum_i x_i=1}\frac{dx_1\cdots dx_{j-1}}{\prod_i x_i},\quad d=\sum_{j=1}^{11}g_j J_j.$$

J_1=1. Symmetry and sum x_i=1 give J_j=1/(j−1)! times the integral of ∏_{i<j}dx_i/x_i over x_i≥a0, sum_{i<j}x_i≤1−a0. Thus J_2=log(91/9), and J_j≤log((1−(j−1)a0)/a0)^(j−1)/(j−1)!. Outward-rounded upper values for −g_j and J_j are:

| j | upper −g_j | upper J_j |
|---:|---:|---:|
|2|.010000000001|2.313635|
|3|.002891635|2.440934|
|4|.000446992|1.528631|
|5|.000055639|.616997|
|6|.000006055|.161936|
|7|.000000589|.026186|
|8|.000000051|.002240|
|9|.000000004|.000069|
|10|.000000001|.000001|
|11|0|.000001|

The entries can be verified by alternating sine Taylor bounds and the log series 2 Σ ((x−1)/(x+1))^(2k+1)/(2k+1) with its geometric remainder. Substitution gives d>0.0690867. This is an independent prime-factor density, not a shifted-prime asymptotic assumption.

### Uniform prime-product estimates

Let I_j(t)=1/j! ∫_{y_i≥Y,∏y_i≤t} ∏dy_i/log y_i, I(t)=Σg_j I_j(t), h_X(t)=I'(t). On GRH, replacing each independent prime variable by its continuous density in turn gives, uniformly for t≤X+2,

$$\sum_{m\le t}g_X(m)=I(t)+O(X^{1-a_0/2+o(1)}).$$

Indeed, fixing the other variables with product P leaves upper endpoint Z=t/P≥Y in any nonempty inner prime sum. Its square-root PNT error is ≤ZY^(-1/2)polylog X. Sum over the other variables using harmonic sums and analogous integrals. Repeated prime roots cost O(X/Y polylog X). The same last-variable argument for a nonprincipal Dirichlet character χ modulo q≤R yields Σ_{m≤t}g_X(m)χ(m)=O(X^(1−a0/2+o(1))) uniformly: the inner prime character sum has square-root cancellation and the remaining χ factors are bounded. Since q<Y, rough integers are units modulo q. No stronger square-root estimate for the full product is needed.

Changing prime logarithmic coordinates shows I'_j(t)=J_j(a0 L/log t)/log t, using the minimum-coordinate parameter in J_j. On the support h_X is O(1/L) and has total variation O(1/L), since J_j increases with t and 1/log t decreases. Uniformly on εX≤t≤X+2 for any fixed ε>0, h_X(t)=(d+o(1))/L.

### Circle calculation

Put V_X(β)=∫_1^X e(βt)dt and W_X(β)=∫_2^{X+2}h_X(t)e(βt)dt. On α=b/q+β in M_X, expand additive phases in characters on the units. The principal coefficient is μ(q)/φ(q); by Parseval the sum of absolute nonprincipal coefficients is at most √φ(q). Nonunit source prime powers cost polylog X. Partial summation against e(βt) costs O(1+R). Therefore ordinary Dirichlet GRH and the preceding relative power saving give

$$F_X(b/q+\beta)=\frac{\mu(q)}{\varphi(q)}V_X(\beta)+O(X^{1/2+3/400+o(1)}),$$
$$B_X(b/q+\beta)=\frac{\mu(q)}{\varphi(q)}W_X(\beta)+O(X^{1-a_0/2+3/400+o(1)}).$$

The total arc measure is O(R³/X). Mixed integration errors are O(X^(0.5225+o(1))+X^(0.9775+o(1))); the product of errors is smaller. All are o(X/L) uniformly in X. By variation, |W_X(β)|≪min(X/L,1/(L|β|)), and |V_X(β)|≪min(X,1/|β|). Extending β to the real line costs O(X/(LR)) times the absolute singular-series sum. Summing the principal coefficients over b yields c_q(a)μ²(q)/φ(q)^2, where c_q is the Ramanujan sum.

Uniformly for even a=X or 2 the absolute series is O(S(a)). Under its normalized squarefree multiplicative weights, expected log q is O(1+Σ_{p|a}log p/p)=O((log log X)^2), by splitting p at (log X)^2 and using Σ_{p|a}log p≤log X. Markov bounds its relative tail q>R by o(1). The complete Ramanujan series equals S(a) by the Euler factors. Thus this argument preserves each moving a, not merely an average over a.

The continuous Fourier convolution in either row is the integral of h_X over an interval of length X+O(1), which equals (d+o(1))X/L by the bulk approximation and boundedness. It follows that GRH yields the actual major-arc terms

$$\frac{L}{\mathfrak S(a)X}\Re\int_{\mathfrak M_X}I_{G/T}(\alpha)d\alpha=d+o(1),$$

for a=X and 2 respectively. This is only the major-arc result; it says nothing about the required residual sign.

## 3. Conditional closure

Fourier orthogonality over the whole circle gives ΣΛ(n)g_X(m) with m=X−n or n+2. By SMA and Section 2, in each actual row the normalized lower limit is at least d−.069>.00008. Since the only positive target coefficients are genuine primes, this strictly positive bound forces true prime targets. Proper prime powers on the source side contribute O(√X polylog X)=o(X/L), so they cannot account for the margin. Thus every sufficiently large even X admits a true prime pair summing to X, and there are infinitely many distinct prime pairs of gap 2 (a fixed finite set cannot supply the growing lower bound).

**Remaining open task:** prove SMA, not another EH level. Individual GRH bounds and absolute Cauchy still allow O(X) minor-arc error, compared with the X/log X scale at fixed gap. The present reduction does not derive SMA, claim novelty priority, certify an effective finite threshold or report a Lean proof. It preserves the previous verified EH-disjunction archive and the earlier two-hypothesis GRH research note.
