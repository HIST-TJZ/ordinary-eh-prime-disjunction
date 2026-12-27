# Ordinary Elliott–Halberstam and a reflected triple of linear forms

**Private mathematical verification copy.** Sections 1–8 use ordinary EH for primes at all fixed levels below one. Section 9 proves that one fixed sufficiently high level already suffices. The result is conditional. The proof in this document follows the Lean development, including its finite normalization and the order of its limits. The source files and the independently elaborated statement in Contract.lean determine the exact scope of the formal result.

The [abstract by Chris Karalis and Robert Cleveland](https://aixiv.online/abs/2612.06665) motivated the use of a prime-variable switch and a simplex formulation of the asymptotic sieve. The earlier research notes supplied with the problem also described a half-interval test. The abstract refers to a fixed slope-one setting. No result or estimate from the preprint is invoked here, and no claim of priority is intended. [Polymath8b, §9](https://arxiv.org/pdf/1407.4897) gives context for a related disjunction under a generalized distribution hypothesis.

The arithmetic part below applies the distribution estimate to a single prime variable with exact reduced residue classes and two integer endpoints. The difficult range of moduli that occurs on opening a large square in each of two columns is avoided. Instead, completion gives two approximate identities on simplices. The proof uses these identities for all fixed ranks with the same constants. A separate estimate on the limiting measure allows access to the nonsmooth half-interval profile.

## 1. Statement and logical reduction

Put $\vartheta(x;l,a)=\sum_{p\le x,\,p\equiv a\bmod l}\log p$ with $p$ a prime. The ordinary hypothesis used here is that for each **fixed integer** $k\ge2$ and each integer $D\ge0$ there are $C_{k,D}>0$ and $x_0(k,D)$ such that for every integer $x\ge x_0$,
$$
\sum_{\substack{1\le l\le x\\l^k\le x^{k-1}}}
 \max_{a\in(\mathbb Z/l)^\times}
 \left|\vartheta(x;l,a)-\frac{x}{\varphi(l)}\right|
 \le C_{k,D} x(\log x)^{-D}. \tag{1}
$$
The class modulo one is included. These are levels $\theta=1-1/k$, cofinal in all fixed levels below one. Larger integer $D$ implies the corresponding real-exponent estimates. No uniformity as $\theta\uparrow1$ and no maximal partial sum inside the sum over moduli are needed. Evaluation at real endpoints with a fixed level margin follows by taking floors. The total centering error is $O(\sum_{l\le x}1/\varphi(l))=O((1+\log x)^2)$ from $l/\varphi(l)\le\mathrm d(l)$, where $\mathrm d$ is the divisor function. In particular the $l=1$ term gives the prime number theorem in log weights.

**Theorem.** Assume (1). For every sufficiently large multiple $X$ of 6 there is an integer $n$ in $I=[X/3,2X/3]$ for which at least two of
$$
B=n,\qquad A=X-n,\qquad C=X+6-n
$$
are primes.

This implies the requested global disjunction. If prime pairs of difference 6 are bounded, fix $P$ greater than all possible smaller members. For $X>3P$ the two reflected entries $A,C$ cannot both be prime. Thus for every sufficiently large $6\mid X$, either $X=B+A$ or $X+6=B+C$ is a sum of two primes. If the boundedness assumption fails, the first branch holds with no requirement about intervening primes.

For a contradiction pass to an unbounded sequence of multiples of 6 for which **all three** pairs are absent throughout $I$. Fix an ultrafilter extending the eventual filter on the sequence indices. All arithmetic limits in $X$ use this same ultrafilter. In particular inequalities valid for all sufficiently large $X$ are retained. Put $L=\log X$, $H=X/3$, $t(m)=\log m/L$ and $\mathcal D=6X(X+6)$. Use the abbreviations
$$
a=\lfloor L^{1/4}\rfloor,\qquad w=2^a,\qquad K_0=a^2,\qquad
P_X=\{p\ {\rm prime}:w<p\le X\}.
$$
Thus $w$ exceeds every fixed power of $1+L$, $\log w=o(L)$, $K_0\log w=o(L)$ and $2^{-K_0}$ beats every negative power of $1+L$. Let $\rho_p$ count the distinct elements of $\{0,X,X+6\}$ modulo $p$. Define
$$
 C_X=\prod_{p\le w}\left(1-\frac{\rho_p-1}{p-1}\right),
\quad D=\sum_{\substack{1\le n\le X\\p\mid n\Rightarrow p\le w}}\frac1n,\qquad
 \mathcal N_X=\frac{3(L/D)^2}{X C_X}.
$$
Products here and below with index $p$ are over primes. At 2 and 3 there is one root, and at primes at least 5 there are at most three. In particular $C_X>0$. This finite normalization is common to all orientations.

Require that the three entries have no prime factor at most $w$, that all three be squarefree, and that no prime above $w$ dividing $\mathcal D$ divide any of the three entries. Call this condition $\mathcal R$. It implies pairwise coprimality, since shared factors divide $X$, $X+6$ or $6$. These are restrictions on the rows used in the contradiction. The original obstruction holds on every remaining row.

There are two types of positive sums. With $P=A$ or $C$, let $Y=B$ and let $Z$ be the other reflected column. Set
$$
\mathcal M_P(f)=\mathcal N_X
 \sum_{n\in I,\ \mathcal R}1_{\mathbb P}(P) (\log P) f(Y,Z).
\tag{2}
$$
For the second type fix $0<d\le1/12$ and set $J_d=\int_d^{2d}(1-2x)\,dx=d(1-3d)$. With $Y,Z$ the reflected columns in either order set
$$
\mathcal M_d(f)=\mathcal N_X
 \sum_{\substack{n=mP\in I,\ \mathcal R\\m,P\in\mathbb P,\ d<t(m)\le2d}}
 \frac{t(m)(1-2t(m))}{J_d}\,(\log P) f(Y,Z).
\tag{3}
$$
Here $m<P$ for all sufficiently large $X$. The progression variable is $P$ in both sums. Denote the loss of available logarithmic width by $\tau=0$ or $2d$ respectively. For uniform notation, (2) has a single formal mark $m=1$ with weight $\beta_m=1$, and in (3) $\beta_m=t(m)(1-2t(m))/J_d\in[0,3]$. Put $R_o(X)=\sum_m\beta_m/m$ for the mode $o$ under consideration. It tends to one, as shown in §2.

Write $\mathbf t(Y)$ for the list of coordinates $t(p)$ of the prime factors of $Y$. Where order matters, average uniformly over the orderings of each list, independently. This is only a finite symmetrization of each row. The entries within and between the two integers need no probabilistic independence. Their sums of coordinates lie in $[1-\log3/L,1]$ for $X\ge36$.

### 1.1. Common von Mangoldt convention

The equivalence of (1) with the corresponding ordinary EH for $\psi$ is proved in PsiBase through PsiStatement. Here is the argument at each fixed real level $\theta<1$. Choose a fixed $k\ge2$ with $\theta\le1-1/k$, and write
$$
 U=X^{1/(4k)},\quad R=(1+\log X)/\log2,\quad H_k=(1+\log X)^{2^{k+1}}.
$$
Let $T$ be the set of proper prime powers $p^j\le X$, $j\ge2$, so $|T|\le\sqrt X R$. For each modulus $q$, let $M_q$ be the largest number of elements of $T$ in a residue class, and let $C_q$ count pairs $m<n$ from $T$ with $q\mid n-m$. Then $M_q^2\le M_q+2C_q$, whence $U^3M_q\le2U^6+C_q$. For the divisor function $\mathrm d$ use the moment estimate established at the start of §2. The inequality $\mathrm d(t)\le U^2+\mathrm d(t)^{k+1}/\sqrt X$ follows by splitting at $U^2$. Hence
$$
\sum_{q\le X^{1-1/k}} C_q
 \le\sum_{m<n\in T}\mathrm d(n-m)
 \le |T|(|T|U^2+\sqrt X H_k)
 \le XU^2 R(R+H_k).
$$
The number of moduli is at most $X/U^4$. Consequently $U\sum M_q\le X(2+R(R+H_k))$. The contribution to the sum of worst-class errors is at most $(1+\log X)\sum M_q$, which is $O_{k,D}(X/(\log X)^D)$ for every fixed $D$. This proves both directions by the triangle inequality. Only the unconditional error estimate used the larger set of moduli. The assumed distribution level in this comparison is unchanged.

## 2. The short arithmetic estimate

Call a function of $X$ rapid if its absolute value is eventually at most $(1+L)^{-D'}$ for every fixed nonnegative integer $D'$. Constants or thresholds may depend on fixed test parameters. The sum of finitely many rapid errors and a rapid error times a fixed power of $1+L$ are rapid.

### 2.1. What ordinary EH pays for

Write $\mathrm d(n)$ for the number of positive divisors. For positive integers $n$, $n/\varphi(n)\le 2^{\omega(n)}\le\mathrm d(n)$. Also
$$
\sum_{n\le Y}\frac{\mathrm d(n)^j}{n}\le(1+\log Y)^{2^j},
\qquad
\sum_{n\le Y}\mathrm d(n)^j\le Y(1+\log Y)^{2^j}
$$
for integers $Y\ge1$. Indeed the first sum at $j+1$ is bounded by the square of the first at $j$, by expanding one copy of the divisor count and using $\mathrm d(uv)\le\mathrm d(u)\mathrm d(v)$ on each factorization $uv=n$.

Let $E(T,q)$ denote the maximum error at integer endpoint $T$ in (1). Trivial counting gives $E(T,q)\le 3(1+\log T)T\mathrm d(q)/q$ for $q\le T$. For each fixed EH exponent and each fixed $j$,
$$
\left(\sum_q \mathrm d(q)^jE(T,q)\right)^2
 \le\left(\sum_q E(T,q)\right)
       \left(\sum_q \mathrm d(q)^{2j}E(T,q)\right).
$$
The sums use the EH range for $T$. The second factor is at most $3T(1+\log T)^{1+2^{2j+1}}$. Thus the left-hand sum before squaring, divided by $T$, is rapid by (1). This remains true uniformly for $\sqrt X\le T\le X$, since the maximum over such $T$ is taken **after** summation over $q$. The prime variable may use two different endpoints for each fixed outer mark $m$. We take no sum of maxima over such endpoints.

For the divisor expansion below write $H=X/3$. At fixed $m$ the prime variable ranges over an interval $(T_0,T_1]$ with exact integer endpoints
$$
(b_0-2H-1,b_0-H]\quad (b_0=X\text{ or }X+6)
\quad\text{or}\quad
(\lfloor(H-1)/m\rfloor,\lfloor2H/m\rfloor].
$$
Both endpoints lie in $[X/(4m),X/m]$ for all sufficiently large $X$ in the indicated modes. The length differs from $H/m$ by at most one. If $q$ is a product of primes above $w$ and $\log q\le(1-\tau-\delta)L$ for a fixed $\delta>0$, then adjoining any set $S$ of at most $K_0$ distinct primes up to $w$ gives
$$
\log(q\textstyle\prod_{p\in S}p)\le\log T_i-\delta L/2.
$$
Indeed $m\le X^\tau$ and $K_0\log w+\log4\le\delta L/2$ eventually. Hence the enlarged modulus is admissible at each endpoint for the fixed integer $k_\delta=\lceil2/\delta\rceil+2$ in (1). This is where the size of the margin enters the distribution hypothesis.

### 2.2. Which tests are evaluated

For a squarefree $T$ and a real profile $F$ set
$$
 \Lambda_F(T)=\sum_{D'\mid T}\mu(D')F(t(D'))=QF(\mathbf t(T)),\qquad
 QF(t_1,\dots,t_s)=\sum_{J\subseteq\{1,\dots,s\}}(-1)^{|J|}F\!\left(\sum_{j\in J}t_j\right).
$$
The Möbius function here records the signs of the finite subsets. A slot is a linear weight $\Lambda_F$ or its square. A profile vanishing from $v$ onwards costs width $v$ or $2v$ respectively. In the main term replace a linear slot by
$$
 \mathcal K_X(F)=\frac LD\sum_{S\subseteq P_X}(-1)^{|S|} F(t(m_S))/m_S,
 \qquad m_S=\prod_{p\in S}p.
$$
For a square slot use
$$
 \mathcal B_X(F)=\frac LD\sum_{S,T'\subseteq P_X}
 \frac{(-1)^{|S|+|T'|}F(t(m_S))F(t(m_{T'}))}{m_{S\cup T'}}.
$$
The normalization for either slot has a single factor $L/D$. In particular the kernel of the square includes the possible overlap of its two divisor choices.

A test has fixed prefix length $l$. Sum over ordered, distinct prime factors $p_1,\dots,p_l$ of $Y$, with $x_i=t(p_i)$, weight $\prod x_i$ and remaining integer $T=Y/\prod p_i$. The empty prefix has product one. There can be an additional mark $p$ from any subset of $\{1\}\cup P_X$. The mark divides a specified one of $T,Z$ and is removed from that integer. The mark $1$ means no removal. Multiply the two resulting slots by a coefficient $J(x,p)$. Slots may depend on $X,x,p$. The slot profiles and coefficients must satisfy the stated bounds at each admissible choice, and the slots operate on the residual integers at the prescribed places. In particular the coefficient cannot depend arbitrarily on the progression prime. Denote this entire test by $\mathcal T(Y,Z)$.

Let $\widehat{\mathcal T}$ be the following finite product model. Sum $p_i$ independently over $P_X$ with measure $t(p_i)/p_i$ and $p$ over its allowed set with measure $1/p$. Multiply $J$ by the two corresponding normalized kernels. No exclusions between the choices remain in this model. Suppose each fully opened coefficient, including the prefix weights, has absolute value at most $M$, and that on the nonzero terms
$$
\sum_i x_i +t(p)+\text{width of first slot}+\text{width of second slot}
 \le1-\tau-\delta.
$$
It suffices that the corresponding log-modulus bound hold for all nonzero admissible terms after expansion. Then for the fixed mode $o$, all sufficiently large multiples of six, and **all** tests of this kind,
$$
 |\mathcal M_o(\mathcal T)-R_o(X)\widehat{\mathcal T}|
 \le M e_{\delta,l}(X),\qquad e_{\delta,l}\ \text{rapid}. \tag{4}
$$
This is Test.actual_estimate in ActualEstimate.lean. The uniform statement allows the moving but bounded coefficients needed below.

### 2.3. Proof of (4)

Besides the prefix and the optional mark, label the two pairs of divisor subsets by $(A_1,A_2),(B_1,B_2)$. For a linear slot use an empty second set. For a valid row, the prefix primes, the nontrivial mark, $A_1\cup A_2$ and $B_1\cup B_2$ use disjoint prime groups, and no prime in them divides $\mathcal D m$. Within the two sets of a single square, overlap is allowed. The product of the distinct prime labels is $q$.

For each large prime label $\ell$, the required divisibility of $Y$ or $Z$ determines one class of the progression variable $P$. In the direct mode $P=b_0-n$, so the forbidden or required values of $n$ are the roots $0,X,X+6$ modulo $\ell$. The two alternative classes of $P$ are nonzero because $\ell\nmid\mathcal D$. In the switched mode $n=mP$ and $\ell\nmid m\mathcal D$, so the required class of $P$ is obtained using the inverse of $m$. The Chinese remainder theorem gives one reduced class modulo $q$.

For a prime $p\le w$, $P>p$ and the root belonging to the prime column is automatically avoided. In the switched mode the mark $m$ is coprime to all these primes, since $d$ is fixed and $w<X^d$ eventually. Exactly $\rho_p-1$ distinct reduced classes must be avoided in either mode. For the union of these events truncate inclusion-exclusion at $K_0$. The absolute truncation error is bounded by the layer of cardinality $K_0$, by the binomial identity for any number of hits. The selected small primes enlarge the existing modulus by their product. Each selection of roots gives a reduced class. In the volume terms both the last layer and the discarded tail are bounded by
$$
 2^{-K_0}\prod_{p\le w}\left(1+2\frac{\rho_p-1}{p-1}\right)
 \le 2^{-K_0}\big(18(1+L)\big)^5.
$$
Here one uses the elementary product estimate in §2.4. Also $C_X^{-1}\le(18(1+L))^5$. The local bounds hold separately at 2 and 3, where the omitted-root counts are zero. These are rapid losses even after division by $C_X$.

At a fixed $q$ the ordered prefix, mark and four subset products form an injective code with $l+5$ divisor entries, including empty positions represented by $1$. The small-prime set and root choices cost at most two further divisor entries in the modulus multiplicity. Indeed the set is determined by its product and the number of choices is at most $2^{|S|}$. The estimate in §2.1 thus absorbs the summed endpoint errors with $j=l+7$ or any larger fixed integer. This argument uses no independence across moduli. The main volume can be replaced by $(H/m)C_X/q$. The integer endpoint error costs at most one per class before division by the totient, and
$$
 0\le 1/\varphi(q)-1/q\le L/(w\varphi(q)),\qquad
 \sum_{q\le X}\mathrm d(q)^j/\varphi(q)\le (1+L)^{2^{j+1}}.
$$
For the first bound use $1-\prod_{\ell\mid q}(1-1/\ell)\le\sum_{\ell\mid q}1/\ell$ with $\ell>w$ and $\omega(q)\le L$ once $\log w\ge1$.

One can now remove disjointness and the exceptional-prime restrictions in the product model. A pair of subset slots in a square has absolute mass, before the coefficient bound, $\prod_{p\in P_X}(1+3/p)$, since each prime present has three possible positions. Requiring the presence of one fixed $p$ costs a factor at most $3/p$. A single prefix position or the extra mark has mass at most $1+\sum_{p\in P_X}1/p$ and its contribution at one $p$ is $1/p$. Thus all masses are polynomially bounded in $1+L$. Joining groups successively, any collision costs at most a fixed polynomial in $1+L$ times $\sum_{p>w}p^{-2}\le1/w$. The number of primes above $w$ dividing $\mathcal D m$ is at most $5L$ eventually, and their total cost obeys the same type of bound. This argument also allows repetitions in the product-model prefix. After these replacements the remaining sums are exactly the kernels in §2.2. All estimates were uniform in $m$ before averaging with $\beta_m/m$, whose total is bounded by a fixed power of $1+L$.

Finally, between opening the divisibility events and computing actual sums, rows passing the small-prime sieve but failing $\mathcal R$ must be removed. They have a witness $p>w$ dividing a column $Y'$ with either $p^2\mid Y'$ or $p\mid\mathcal D$. Since each column is injective into $[1,X]$, their number is at most $18X(1+L)/w$. If $D_n$ is the largest of the three divisor counts, then for every fixed $j$ Cauchy–Schwarz and the divisor moment bound give
$$
\sum_{\rm rejected}D_n^j
 \le X\sqrt{54(1+L)^{1+2^{2j}}/w}.
$$
The opened choices per row including the outer mark are bounded by $D_n^{2(l+5)+1}$ via their divisor encodings. The progression log, the outer mark weights, and the scale in (2),(3) contribute at most a fixed polynomial in $1+L$ times $1/X$. This gives a rapid error. On the remaining squarefree rows the divisibility expansion and the residual-integer evaluation agree term by term in both directions. This completes (4).

### 2.4. Normalizing the two kernels by finite harmonic inversion

For $R\subseteq P_X$ let $\mathcal H_R$ consist of the positive integers at most $X$ divisible by none of the primes in $R$. Write $D_R=\sum_{n\in\mathcal H_R}1/n$, so that $D=D_{P_X}$. Temporarily abbreviate $P_X$ to $P$.

Let $1\le v\le L$, $t_v(n)=\log n/v$, and $m_S=\prod_{p\in S}p$. For a smooth real function $F$ vanishing on $[1,\infty)$ set
$$
 A_R F(x)=\sum_{S\subseteq R}(-1)^{|S|} F(x+t_v(m_S))/m_S,\quad
 H_R F(x)=\sum_{n\in\mathcal H_R}F(x+t_v(n))/n.
$$
At every $x\ge0$ one has $A_R H_\varnothing F(x)=H_R F(x)$. Indeed, on adjoining a prime $p$ to $R$, both sides are transformed by $G(x)\mapsto G(x)-G(x+t_v(p))/p$. This deletes the remaining multiples of $p$ on the right. If the new integer exceeds $X$ then its shifted term vanishes because $v\le L$.

**Quantitative cancellation**

Assume the absolute values of $F$ and its first six derivatives are at most $B$ on $[0,\infty)$. Set $E F=H_\varnothing F'+v F$. Each mesh interval from $a=x+t_v(n)$ to $b=x+t_v(n+1)$ gives
$$
 |F'(a)/n-v(F(b)-F(a))|
 \le B\left(\frac1n-\frac1{n+1}\right)+B/n^2
 \le 3B\left(\frac1n-\frac1{n+1}\right).
$$
This uses $1/(n+1)\le v(b-a)\le1/n$ and the mean value theorem. The right endpoint vanishes at $n=X$. Thus $E$ preserves the support condition, commutes with differentiation, and maps a bound $B$ on derivatives through order $j+2$ to a bound $3B$ through order $j$. The identity
$$
 v A_R F=A_R(EF)-H_R F'
$$
may now be applied three times. In the crude estimate $|A_R G|\le(1+v)\|G\|_\infty$ all active products $m_S$ are distinct and do not exceed $e^v$. Since $D_R\ge1$, one application gives $|A_R F|\le7B D_R$. A second gives $v|A_R F|\le22B D_R$. A third gives
$$
 v\,|v A_R F+H_R F'|\le66B D_R .
$$
The three estimates use two, four, and six derivatives respectively.

**The finite normalizer**

For any positive divisor-closed finite set $A$ and any prime $p$, reindexing the terms with $p\mid n$ gives
$$
 (p-1)\sum_{n\in A} \nu_p(n)/n\le\sum_{n\in A}1/n .
$$
Here $\nu_p(n)$ is the exponent of $p$ in $n$. Consequently the harmonic mean of $\log n$ on $A$ is at most $a=\sum_{p\in S}\log p/(p-1)$, where $S$ contains every prime factor of a member of $A$. For any positive upper bound $a_0$ on $a$, at least half the mass has $\log n\le 2a_0$, whence $\sum_{n\in A}1/n\le2(1+2a_0)$. Summing $\sum_{p\mid n}\log p\le\log n$ over $n\le Y$ gives $\sum_{p\le Y}\log p/p\le2\log Y$ because each $p\le Y$ occurs at least $Y/(2p)$ times. Thus $a_0=4\log w$ suffices for $\mathcal H_P$, giving
$$
 \log w\le D\le18\log w.
$$
The lower bound uses all $n\le w$. If $U\subseteq P$ with $\log m_U\le L$, allowing primes in $U$ increases the bound for $a$ by at most $L/w\le1$, so $D_{P\setminus U}\le22\log w$. These arguments also bound $\prod_{p\le X}(1+1/p)\le18(1+L)$ by using the set of all divisors of the corresponding primorial.

For $v=L$, replacing $F'(x+t_v(n))$ by $F'(x)$ in $H_P F'(x)$ costs at most $4BD\log w/L$. This proves
$$
 \left|(L/D) A_P F(x)+F'(x)\right|\le70 B\log w/L .
$$
In particular the normalized one-slot kernel tends to one for each of the actual half-interval approximants, whose derivatives at zero are $-1$.

**A square in one column**

Write
$$
 B_P(F,F)=\sum_{S,T\subseteq P}
 \frac{(-1)^{|S|+|T|}}{m_{S\cup T}} F(t_v(m_S)) F(t_v(m_T)).
$$
Expand $m_{S\cap T}=\sum_{U\subseteq S\cap T}\prod_{p\in U}(p-1)$. The exact finite identity is
$$
 B_P(F,F)=\sum_{U\subseteq P}
 \frac{\prod_{p\in U}(p-1)}{m_U^2}
 \left[A_{P\setminus U}F(t_v(m_U))\right]^2.
$$
Only $\log m_U\le v$ occurs. For these $U$ the map $(U,j)\mapsto j m_U$ with $1\le j\le w$ is injective, so
$$
 (\log w)\sum_{\log m_U\le v}1/m_U\le1+v+\log w\le 4v
$$
when $\log w\le2v$. The four-derivative estimate yields
$$
 0\le v B_P(F,F)\le4(484B)^2\log w.
$$
This is uniform down to the last nonempty range of the small-prime decomposition.

For the fixed smooth cutoff $W$ of the project use $v=bL$. For each fixed $0<b\le1$, take the limit of $(L/D)B_P(W,W)$ along the same ultrafilter as the bad sequence. This defines a nonnegative $M_b\le4(484B)^2/b$ simultaneously for all $b$. This route does not need its explicit value. Equation (4) ensures that this limit is the same in all modes and at all prefix lengths.

Use the baseline $G(z)=\operatorname{smoothTransition}(1-z)$, so $G(0)=1$ and $G(z)=0$ for $z\ge1$. With $F_s(x)=F(x/s)$ for $s>0$, put $W_b(T)=\Lambda_{G_b}(T)^2$. We have proved that $M_b=\lim_X \mathcal B_X(G_b)$ exists on the chosen ultrafilter for each fixed $0<b\le1$. The uniform finite bound $\mathcal B_X(G_b)\le C/b$ holds even when $b$ varies subject to $bL\ge1$ and $\log w\le2bL$. We take $C\ge1$ throughout. With a profile having four derivatives bounded, together with its own absolute value, by $B$, the same bound holds with $C$ replaced by $Q_B=4(484B)^2$. These estimates use the scale $v=bL$. We will not need an evaluation of $M_b$ or a lower bound away from zero.

The finite identities are formalized in HarmInverse, Single, PrimeSets, Calibrate, KernelSquare, RoughMass, SquareLimit and Normalized. Their real-variable origin explains why no prime-variable convolution estimate is needed.

### 2.5. Prefix limits

Partial summation of the modulus-one term of (1) gives
$$
 \sigma_X=\sum_{p\in P_X}\frac{\log p}{pL}\,\delta_{t(p)}
 \ \Longrightarrow\ dt\quad\text{on }[0,1].
$$
Indeed with $\vartheta(s)=s+o(s)$ the integral of $\vartheta(s)/s^2$ from $1$ to $Y$ is $\log Y+o(\log Y)$, and the endpoint term is bounded. The primes up to $w$ have mass at most $2\log w/L$. For any fixed positive $v\le1$, taking $Y=\lfloor X^v\rfloor$ therefore gives cumulative mass tending to $v$. The endpoint $v=0$ contributes zero. The total mass is at most $2$, and the statement extends to any fixed finite Cartesian power by partition into rectangles and uniform continuity. This is the argument of Mertens, PrimeQuad, ProbeLimit and TopProbe. In particular
$$
 R_o(X)\longrightarrow
 J_d^{-1}\int_d^{2d}(1-2t)\,dt=1
$$
in (3). In (2) it is identically one. No rate uniform as $d$ tends to zero is being used.

Let $\Delta_r$ be the simplex of positive lists of length $r$ with sum one, $\lambda_r$ ordinary Lebesgue measure in $r-1$ coordinates and the remaining coordinate fixed by the sum. At rank one use unit mass on $[1]$. The same convention at total $s$ gives $\lambda_{r,s}$. For $r\ge2$ the boundary is null. With $y=1-\sum_i x_i$ for an $l$-letter prefix, write
$$
 \operatorname{probe}_X(f)=\int f(x)\,d\sigma_X^{\otimes l}(x).
$$
When $f(x)=g(y,x)$ is continuous and $g$ vanishes for $y\le0$, the limit is $\int_{\Delta_{l+1}} g\,d\lambda_{l+1}$. This convention includes the empty prefix.

### 2.6. Absolute values, including very small factors

Here $\Lambda_{F_s}$ has physical width $v$ and $F$ is supported below 1 on the nonnegative axis. Let its derivatives through order five, including order zero, be bounded by $B$. A marked prime $p\mid T$ gives an exact difference
$$
 \Lambda_{F_s}(T)=\frac{t(p)}s\Lambda_{(D_{t(p)/s}F)_s}(T/p),\qquad
 D_u F(x)=\frac{F(x)-F(x+u)}u .
$$
The derivatives of the divided difference through order four obey the same bound $B$. Define a nonnegative sum
$$
 V_{a,s}(F;T)=\Lambda_{F_s}(T)^2+
 \sum_{\substack{p\mid T\\ t(p)\le a}}
 (t(p)/a)^2\,\Lambda_{(D_{t(p)/s}F)_s}(T/p)^2.
$$
If a prime in the sum exists then $\Lambda_{F_s}(T)^2\le(a/s)^2V_{a,s}(F;T)$. Without this condition the same left side is at most $V_{a,s}$. In (4) this entire test is a single marked square with total width $a+2v$, coefficient bound $B^2$, and kernel bound $3Q_B/s$. Indeed $1+\sum_{p\in P_X,\,t(p)\le a}(t(p)/a)^2/p\le3$ by the elementary bound on $\sum\log p/p$. Here $0<s\le1$ with $sL\ge1$, $\log w\le2sL$.

For $0<r_0\le s$ with $r_0<1$ put $z_i=2^{-i}$, $u_i=r_0 z_i^2$ and $b_i=\max(\log w/L,u_i/4)$. Assign $T$ to the first $i$ such that its least coordinate is at least $u_i/4$, using 1 for the least coordinate of the empty list. Only finitely many indices are needed at each $X$. On this band
$$
 W_{b_i}(T)=1,\qquad
 \Lambda_{F_s}(T)^2\le z_i^4 V_{u_i,s}(F;T),\qquad
 z_i^2/b_i\le4/r_0.
$$
At $i=0$ use the unmarked square, and at $i>0$ use the marked inequality. It follows that
$$
 |\Lambda_{F_s}(T)|\le z_i\big(V_{u_i,s}(F;T)+z_i^2 W_{b_i}(T)\big).
$$
For the direct verification, set $c=V_{u_i,s}(F;T)$. The left side is at most $z_i^2\sqrt c$, and $z_i\sqrt c\le c+z_i^2$. We can sum over all available $i$, dropping the band conditions on the right by positivity.

Take $r_0=s=v$. Let $\mathcal A$ be the sum in (2) or (3) after opening an ordered prefix in $Y$ with weights $\prod x_i$ as in (4), leaving $T,Z$. Let $f\ge0$ be a prefix function bounded by $D_0$ on this rank and cube. If $\sum x_i+3s+2b\le1-\tau-\delta$ wherever $f\ne0$, (4) and $\sum_i z_i\le2$ give
$$
 \mathcal A\big(f|\Lambda_{F_s}(T)|W_b(Z)\big)
 \le2\left[R_o(X)\frac{E(B,C)}{sb}\operatorname{probe}_X(f)
    +D_0(B^2+1)e_{\delta,l}(X)\right],
 \quad E(B,C)=(3Q_B+4C)C. \tag{5}
$$
The terms $z_i^2$ cancel the possible increase in $1/b_i$, and the outside geometric factor sums even the error terms. The proof is uniform in the choice of the profile with the specified bounds.

Two consequences used below are worth making explicit.

* If $Y$ has exactly three prime factors in (2), then one coordinate exceeds $1/4$ for large $X$. Choose the other two as an ordered prefix of sum at most $3/4$. At most six orderings are needed. The remaining prime has $W_{1/64}=1$. On the event that $Z$ has least coordinate at most $\rho\le1/64$, dominate $W_b(Z)$ by $(\rho/b)^2 V_{\rho,b}(G;Z)$. For $0<b<1/12$, the total width $3/4+2/64+\rho+2b$ is at most $1-1/64$. The prefix measure is bounded by 4. Thus at each fixed $b$ the rank-three contribution with this small-factor event, including the bounded log-coordinate weights, is $O_b(\rho^2)$ in the limit. This is third_tail.
* For a pair of fixed profiles $F,G'$ of widths $v_1,v_2<1/2$, take $s=1$, $5r_0\le\min(1-2v_1,1-2v_2)$, and $\tau\le r_0$. In (3) on bands $i,j$ the absolute product of the two linear slots is at most
$$
 z_i z_j\left[z_j^2 V_{u_i,1}(F;Y)W_{b_j}(Z)
       + z_i^2 W_{b_i}(Y)V_{u_j,1}(G';Z)\right].
$$
Each term uses only one long square. Its total width is at most $2v_1+3r_0$ or $2v_2+3r_0$, hence at most $1-\tau-r_0$. The bracket contributes at most a constant independent of $i,j$ after summation over rows, by (4) and $z_i^2/b_i\le4/r_0$. If either least coordinate is below $u_J/4$, the corresponding index exceeds $J$. The sum of the outside factors over this union is at most $8\cdot2^{-J}$. For the actual half-interval approximants this proves mixed_tail, with $J$ chosen before small fixed $d$, and the arithmetic limit taken last in that estimate. Absolute control is essential because the two linear slots are signed.

### 2.7. Uniform upper bounds and limiting densities

Fix $b>0$ with $\Delta=b+\tau<1/12$. If $\mathbf t=\mathbf t(Y)$ has length $r$, write
$$
 c_\Delta(\mathbf t)=\max\!\left(0,\min\!\left(1,
 \frac{\max_i t_i-12\Delta}{8\Delta}\right)\right).
$$
For any continuous nonnegative test $g$ on the rank-$r$ list space,
$$
 \limsup_X\ \mathcal M_o\!\left(1_{\Omega(Y)=r}\,
 r!\left(\prod_i t_i\right)c_\Delta(\mathbf t)g(\mathbf t)\,W_b(Z)\right)
 \le \frac{4C^2}{b}\int_{\Delta_r}g\,d\lambda_r .\tag{6}
$$
Here we average over orderings as in §1, and $\Omega(Y)$ is the number of factors. The estimate holds at each fixed rank, with the constant independent of that rank.

First remove the cap and suppose $g$ vanishes when its first coordinate is at most $6\Delta$. Open the other $r-1$ factors as an ordered prefix $x$. Its remaining integer $T$ must be prime. With $t=t(T)$ and $y=1-\sum x_i$,
$$
 0\le t\le y\le1,\qquad 0\le y-t\le\log3/L.
$$
For any fixed $\epsilon>0$, uniform continuity on the relevant cube gives, eventually,
$$
 1_{\mathbb P}(T)t g(t,x)
 \le 1_{y>6\Delta}y\big(g(y,x)+\epsilon\big)W_{y/4}(T).
$$
Indeed in a nonzero prime term $t\ge y/4$ and this square is exactly one. The total width including $W_b(Z)$ is $1-y/2+2b\le1-\tau-\Delta$. In (4) the factor $y$ cancels the denominator in $C/(y/4)$. Use the prefix limit of §2.5 for $g(y,x)$ and bound the $\epsilon$ term by $2^{r-1}\epsilon$. Let $\epsilon$ tend to zero to obtain the bound. The factor $r!$ in (6) accounts exactly for the ordered prefix and its remaining first coordinate.

To recover (6), split $c_\Delta g$ with fractions
$$
 \frac{(t_i-6\Delta)_+}{\max(\Delta,\sum_j(t_j-6\Delta)_+)}.
$$
The fractions add to one on the nonzero support of the cap. Move each marked coordinate to the front using permutation invariance of both the symmetrized rows and the simplex measure. Applying the previous bound and adding costs no extra factor of $r$.

At fixed $b,o,r$ the capped functionals on the left of (6) converge along our ultrafilter. For each test this follows from boundedness on the compact box and (6) with the constant function one. They give a positive linear functional dominated by $(4C^2/b)\lambda_r$. Equivalently, after representation as a finite measure and taking a Radon–Nikodym derivative, there is a measurable symmetric density $a_r$ such that the limit equals $\int g a_r\,d\lambda_r$ and $0\le a_r\le4C^2/b$. A bounded symmetric version can be chosen by deleting the union of exceptional null sets over the finitely many permutations at each rank. The zero-sum boundary issues are accounted for by the domination in (6). If $50r\Delta\le1$, the cap equals one on all actual rows of this rank for large $X$ since their sums are at least $1/2$.

The measure used for *unweighted* lists is
$$
 d\nu_{r,s}=\frac{d\lambda_{r,s}}{r!\prod_i t_i},
 \qquad \nu_r=\nu_{r,1},\qquad \nu=\sum_{r\ge1}\nu_r.\tag{7}
$$
For a positive lower cutoff on every coordinate the reciprocal product is bounded. This is the reason that (6) can later be converted to a bound on the projection of an unweighted joint measure. At $r=1$ the atom of $\nu_{1,s}$ has mass $1/s$.

## 3. Completion using degrees two and three

Continue at fixed $b,o$ with $\Delta=b+\tau$ and set $h=4\Delta$. Use the densities of §2.7 with the same opposite weight $W_b$ and the same value $M_b$ in both degrees.

Define
$$
\gamma_r=(-1)^r(a_r-M_b),\qquad
e_r(\mathbf x;y)=\int_0^y\gamma_{r+1}(\mathbf x,u,y-u)\,du-y\gamma_r(\mathbf x,y),
\qquad y=1-\sum x_i.
\tag{8}
$$
We write a semicolon before the marked coordinate. The other coordinates are interchangeable. All pointwise assertions concerning such densities are almost everywhere assertions relative to simplex measure. Slices obtained by splitting or merging use ordinary Fubini and affine changes of variables of determinant one.

For $y\ge 100h$ we obtain the rank-independent bounds
$$
 |e_r|\ll h/b,\qquad
 \left|y e_r(\mathbf x;y)-\int_0^y e_{r+1}(\mathbf x,u;y-u)\,du\right|\ll h^2/b .
\tag{9}
$$
At these arguments the largest of any two or three residual parts is at least $y/3$, so the requisite densities exist. For every $y$, including $y<100h$, the extended densities imply $|e_r|\ll y/b$ by (8).

The proof of (9) needs two precautions. The polynomial cut off in an application of (4) must use the ideal coordinate $y=1-\sum_i x_i$, determined by the prefix. Its shift from the true coordinate $t=t(T)$ may depend on the arithmetic row. We handle the two issues separately.

### 3.1. Exact completion at the ideal endpoint

For $j=2,3$ write $P_{j,y}(v)=(y-v)^j$. Let $\chi(z)=\operatorname{smoothTransition}(3-2z)$, which equals one for $z\le1$ and zero for $z\ge3/2$. Put
$$
 S_{j,y,h}(v)=P_{j,y}(v)(1-\chi((y-v)/h)),\qquad
 G_j(z)=(2z)^j\chi(2z).
$$
Test against a continuous nonnegative $g(y,x)$ vanishing when $y\le200\Delta=50h$. Write $f(x)=g(y,x)$. On its nonzero support the short profile vanishes from $y-h$ onwards and has derivative $-jy^{j-1}$ at zero. The total width for the prefix, the short weight and $W_b(Z)$ is at most $1-h+2b\le1-\tau-\Delta$. At fixed $h$, derivatives through order six are bounded by a constant $B_h$ uniformly in $y\le1$ on the nonnegative half-line. The normalized linear kernel in (4) therefore differs from $jy^{j-1}$ by at most $70 B_h\log w/L$. The mass of the prefix measure is at most $2^l$. By §2.5 the limit of the signed short calculation is $\int j y^{j-1} M_b\,g(y,x)\,d\lambda_{l+1}$.

Since $T$ is squarefree, replacing a divisor by its complement gives the exact identity
$$
 \Lambda_{P_{j,y}}(T)-\Lambda_{S_{j,y,h}}(T)
 =\mu(T)h^j\Lambda_{[G_j(\,\cdot+\sigma)]_{2h}}(T),
 \qquad \sigma=\frac{y-t}{2h}.
$$
Here the subscript $2h$ scales the argument after forming the translated profile. Eventually $0\le\sigma\le1$. By the fundamental theorem of calculus the absolute value of the last linear weight is at most
$$
 |\Lambda_{(G_j)_{2h}}(T)|+
 \int_0^1|\Lambda_{[G'_j(\,\cdot+z)]_{2h}}(T)|\,dz .
$$
Now every profile on the right is fixed independently of $T$. Their supports on the nonnegative axis are at most $3/4$, and they share a bound $B_j$ through order five independent of $h$. Interchange the finite sum of rows with the integral and apply (5) to both terms with $s=2h$ and $\delta=\Delta$. The width is allowed since $1-y+6h+2b\le1-\tau-\Delta$ on the support. After multiplication by $h^j$ the error in the limit is at most
$$
 2 E(B_j,C)\frac{h^{j-1}}b\int g\,d\lambda_{l+1}.
$$
The factor here comes from $4h^j/(2h)$. No cancellation of $\mu(T)$ is needed.

### 3.2. The true endpoint and the two identities

Let the residual factor list have sum $t$, with $0\le e=y-t\le\log3/L$. On the nonzero support $t\ge h$ and $e\le t$ eventually. For $j=2,3$ one has
$$
 0\le QP_{j,t}\le QP_{j,t+e}\le
 \left(1+\frac{6\log3}{hL}\right)QP_{j,t}.
$$
For one factor the shifted value is $(t+e)^j-e^j$. For two factors $u,v$ the values are $2uv$ and $3uv(t+2e)$ respectively. For three factors $u,v,w'$ the values are $0$ and $6uvw'$. All higher differences are zero. These formulas prove the displayed inequalities. If $0\le u\le v\le(1+\alpha)u$ then $|u-c|\le |v-c|+\alpha|c|$ for every real $c$. Apply this to the nonnegative sums using the true and ideal full powers and to the fixed signed main value $c$. The extra error vanishes for fixed parameters. No previously unknown estimate for a lower rank has entered the comparison.

Split the ordered residual list by length. Dividing by the log-coordinate product and the factorial for its orderings gives the three possible contributions. For a residual consisting of one part, the coefficients are $y,y^2$ in the limit. For two parts they are $1,3y/2$ and for three they are $0,1$. The cap at these ranks equals one on all contributing rows for sufficiently large $X$, since a residual of total exceeding $50h-o(1)$ has a part exceeding $20\Delta$ even after splitting into three. Consequently on $y\ge100h$ the limiting identities are
$$
\begin{aligned}
 y a_r + \int_0^y a_{r+1} &= 2y M_b + O(h/b),\\
 y^2 a_r+\tfrac32 y\int_0^y a_{r+1}
     +\int_{u,v>0,\ u+v<y}a_{r+2} &= 3y^2 M_b+O(h^2/b).
\end{aligned}
\tag{10}
$$
The extra arguments of $a_{r+1}$ are $u,y-u$, and those of $a_{r+2}$ are $u,v,y-u-v$. The other coordinates are unchanged. The estimates against all nonnegative continuous tests vanishing below $50h$ give the asserted almost-everywhere bounds by measure comparison on this open region. Fubini justifies the displayed densities of the merged lists, with unit Jacobian for the simplex coordinates. By symmetry $\int_0^y(y-u)\gamma_{r+1}=(y/2)\int_0^y\gamma_{r+1}$. Substitution in (8) yields (9), with signs removed by absolute values.

All ranks are countable. For an integer $m\ge2$, independent of any local use of $m$ for a prefix product, set
$$
 b=m^{-64},\qquad K=m^{14},\qquad d=Kb=m^{-50}.
$$
All these parameters are fixed while $X$ tends to infinity. Only afterwards does $m$ increase. Dyadic roughness thresholds suffice. Weak limits and the indicated bounds can be arranged simultaneously on a countable exhaustion of the regions in (6). The argument is unaffected by null sets because the density estimates were proved by integrating against tests, and all later operations are integrals or identities holding almost everywhere. At rank one there is no null-set ambiguity.

## 4. What the merge identities determine

Define $H$ to split the marked entry $y$ uniformly into $u,y-u$, keeping the second child marked. Define $T_x$ to split an unmarked entry $x$ uniformly into two unmarked parts. Thus the operators always go one rank higher when evaluating their argument. In particular
$$
(H e)(\mathbf x;y)=\int_0^1 e(\mathbf x,vy;(1-v)y)\,dv.
$$
The index on $e$ is often omitted. Whenever the integrals exist we have
$$
x(e-T_x e)(\mathbf z,x;y)
 = y(e-T_y e)(\mathbf z,y;x).
\tag{11}
$$
On expanding the left the four terms are $x$ times the split of $y$ in $\gamma$, $y$ times the split of $x$, $-xy\gamma$, and minus the double split integral, which is symmetric. Also $T_x$ commutes with $H$ when the split coordinates are distinct.

In §§4–6, $A$ when used as a bound denotes a common constant, distinct from the integer column of (2). Choose $A$ at least as large as the coefficient $4C^2$ in (6) and the square-kernel bound constant, also large enough so that $|a_r-M_b|\le A/b$ everywhere and the errors in (10) at $y\ge100h$ are at most $Ah/b$ and $Ah^2/b$ respectively. Then, at **all** ranks,
$$
|e|\le C,\qquad |y(e-He)|\le Cb.
$$
where the letter $C$ now denotes a defect bound. In (2) we can take $C=C_0=5\,760\,000 A$, and in (3) we can take $C=C_0K^2$. Indeed for $y\ge100h$ use (9) with the same $A$. For smaller $y$, the size bound gives $|e|\le2Ay/b$ so that the global estimate is $|e|\le200Ah/b$. Applying this to the children gives $|y(e-He)|\le40\,000 Ah^2/b$ there. Here $h=4b$ in (2) and $h=4(b+2d)\le12Kb$ in (3), using $d=Kb$. Both constants above are valid for $K\ge1$. For any unmarked coordinate $x$,
$$
|e-T_xe|\le4C\sqrt{b/x}.
$$
Indeed $R=e-T_xe$ obeys $|R|\le 2C\min(1,y/x)$ by (11), and $|R-HR|\le2Cb/y$ by commutation. Set $a=\sqrt{bx}$. For all integers $j\ge0$ simultaneously at all ranks,
$$
|R|\le 4C\sqrt{b/x}+2C\,2^{-j}y/x.
$$
At $j=0$ this follows from (11). For $y\le a$ the first term alone suffices. For $y>a$, in the marked split of $y$ use the inductive estimate on the full interval, improving its constant term to $2C\sqrt{b/x}$ whenever the new marked part is at most $a$. This saves $2C\sqrt{b/x}\,a/y=2Cb/y$ and absorbs the full split error. The average of the linear term halves. This proves the induction. Letting $j$ increase gives the asserted bound for the unmarked coordinate.

All iterations preserve conull sets in the following sense. A null set on a simplex of one rank higher has null preimage under almost every split of almost every parent by Fubini. This applies also to an arbitrary coordinate by exchangeability of the simplex measure. The intersection of the conull conditions at all finite depths suffices.

Here are quantitative details of the moment argument. For a word $w=(k_1,\ldots,k_r)$ of nonnegative integers, put $N_w=r+\sum k_i$ and
$$
 \mathcal L_w(f)=(N_w-1)!\int_{\Delta_r}f_r(\mathbf t)
       \prod_i \frac{t_i^{k_i}}{k_i!}\,d\lambda_r .
$$
The uniform density 1 has all these moments equal to 1. For a parent word $w$ having $n+1$ in slot $i$, denote by $w_j$ the word obtained by replacing that slot by $j,n-j$ in this order, and by $w^-$ the word obtained by replacing it by $n$. Write $D_i f$ for the integral over the split of $t_i$ of $f_{r+1}$ minus $t_i f_r$. When the marked coordinate of an error is split, the first child is marked in this formula. The split parameter is interchangeable with its complement. Fubini and the binomial formula give
$$
 \frac1{n+1}\sum_{j=0}^n \mathcal L_{w_j}(f)-\mathcal L_w(f)
 = \frac{N_w-1}{n+1}\mathcal L_{w^-}(D_i f). \tag{12}
$$
For a zero word of length $r$, its moment is the average of the $r$ moments obtained by raising one exponent to one, by $\sum t_i=1$. The corresponding children in (12) are all the zero word of length $r+1$. Together with the rank-one mass, (12) therefore also proves the assertion for density 1 by induction on degree. If the left side of (12) is bounded in absolute value by $\epsilon$ for all $N_w\le N$, successive zero words have moments differing by at most $\epsilon$ up to length $N$. Each split of a positive degree reduces that degree by one while retaining $N_w$. Hence each such moment differs from the rank-one value by at most $2N\epsilon$.

We have $|D_i e|\le4C\sqrt b$ for all coordinates when $b\le1$. With $c=e_1(1)$ the preceding argument gives
$$
 |\mathcal L_w(e)-c|\le 8N^2 C\sqrt b \quad (N_w\le N). \tag{13}
$$
For $f=\gamma$ one has $D_i f=e$ with slot $i$ marked. To remove the common source $c$ put
$$
 B_w=\tfrac12(N_w-1)\#\{i:k_i=0\}. \tag{14}
$$
This is the normalized moment of half the sum of the codimension-one face measures for $r\ge2$, and is zero at rank one. Directly, the average of the child $B_{w_j}$ minus the parent $B_w$ equals $(N_w-1)/(n+1)$, since the two children give two new zero exponents in total over the $n+1$ choices, counting both even at $n=0$. Also $B_w$ obeys the zero-word averaging relation. Thus $\mathcal L_w(\gamma)-c B_w$ has discrepancy at most $8N^3 C\sqrt b$ in (12). When every exponent is positive, $B_w=0$. Since $\gamma_1=M_b-a_1$, we obtain
$$
 \left|\mathcal L_w(a)-
 \begin{cases}
 a_1 & r\ \mathrm{odd},\\
 2M_b-a_1 & r\ \mathrm{even}
 \end{cases}\right|\le16N^4 C\sqrt b . \tag{15}
$$
The error is absolute. Taking all exponents equal to one suffices below. This proof uses no compactness for the signed densities as $b$ decreases.

### 4.1. Consequence before switching

Take $P=A$, $Y=B$, $Z=C$ in (2), or $P=C$, $Y=B$, $Z=A$. Then $a_1=0$ by the contradiction hypothesis. For a fixed odd $r$ take all exponents equal to one in (15) along $b=m^{-64}$. By positivity the resulting product moment tends to zero as $m$ increases. We will need this fact only at $r=3$.

Fix one sufficiently small $b$ on this path and keep the very same forward rows. For every $\rho>0$, on the event that all factors of $Z$ have coordinates at least $\rho$, $W_b(Z)$ is bounded by a constant depending on $\rho$ since the number of factors is bounded there. For any $b'<\rho$ one has $W_{b'}(Z)=1$ on that event. Use the resulting comparison with the forward third-rank product moment at the smaller width $b'=m'^{-64}$ and let $m'$ tend to infinity. The event that a factor of $Z$ has coordinate below $\rho$ contributes $O_b(\rho^2)$ by third_tail in §2.6. Let $\rho$ tend to zero. For this fixed $b$, the third-rank density therefore has zero product moment. It is nonnegative, and the polynomial $\prod_i t_i$ is strictly positive almost everywhere for $\lambda_3$. Hence $a_3=0$ almost everywhere. This use of two different fixed widths is justified because both tests are on the same arithmetic table with the same normalization. There is no limit exchange between $X$ and the widths.

Write
$$
D_b(x)=2M_b-a_2(x,1-x).
$$
Equation (8) yields, for almost every $0<x<1$,
$$
e_2(x;1-x)=(1-x)D_b(x),\qquad e_2(1-x;x)=xD_b(x).
\tag{16}
$$
By using the larger coordinate as marked, (9) implies $|D_b(x)|\ll1$ uniformly. A bound alone would be insufficient for switching. We next obtain smallness on average near the endpoint.

## 5. Endpoint comparison by two integral inequalities

In this section $\tau=0$, $C=C_0$, $b=m^{-64}$ and $d=m^{-50}$. We claim
$$
\left|\frac1{J_d}\int_d^{2d}D_b(x)(1-2x)\,dx\right|\le \frac{2500 C}{m}. \tag{17}
$$
The estimate concerns a shrinking interval. Bulk convergence against fixed polynomials would not by itself give this result.

### 5.1. Prefixes at short total

Write $f(y,x,\mathbf z)=e(\mathbf z,x;y)$ with the marked coordinate first and the other entries in any order. The global estimates in §4 say that
$$
|f|\le C,\qquad |D_1 f|\le Cb,\qquad |D_i f|\le4Ct_i\sqrt{b/t_i}\quad (i\ge2). \tag{18}
$$
For a prefix $\mathbf z$ let $s=1-\sum\mathbf z>0$. Keep this prefix frozen and put $g_r(\mathbf t)=f_{r+\#\mathbf z}(s\mathbf t,\mathbf z)$ on the unit simplex. All estimates are for almost every prefix of each length and include the empty prefix. In fact the elementary disintegration by an additional frozen part and the rescaling of the remaining simplex have positive Jacobian $s^{r-1}$ for the latter map. Fubini over the countably many ranks and prefix lengths gives the bounds for almost every residual list and almost every next frozen part at all required ranks. In particular the empty prefix is a single initial state, with (18) valid at each rank.

When $s\ge d$ we have $|D_i g|\le4C\sqrt{b/s}$ for all $i$, since the integral of a split scales by $s$. Thus, by (12),
$$
|\mathcal L_w(g)-g_1(1)|\le8N_w^2 C\sqrt{b/s}. \tag{19}
$$

Take a nondecreasing function $W:\mathbb R\to[0,1]$. For $a>0$ and integer $n\ge1$ its Bernstein approximation $P_nW$ on $[0,1]$ satisfies
$$
\int_0^1 |W(x)-P_nW(x)|\,dx\le 2a+1/(na^2).
$$
Indeed $|W(x)-W(y)|\le W(x+a)-W(x-a)+(x-y)^2/a^2$. Average at $y=j/n$ with binomial weights $\beta_j(x)=\binom nj x^j(1-x)^{n-j}$, whose variance is $x(1-x)/n$. Integrating the two translates costs at most $2a$ even for discontinuous $W$. For $G(x)=g_2(x,1-x)-g_2(1-x,x)$ the identity
$$
 \int_0^1 \beta_j(x)G(x)\,dx =
 \frac{\mathcal L_{(j,n-j)}(g)-\mathcal L_{(n-j,j)}(g)}{n+1}
$$
follows directly by symmetry of the interval and the factorial normalization. Since $|G|\le2C$, (19) gives
$$
\left|\int_0^1 W(x)G(x)\,dx\right|\le B
:=16(n+2)^2C\sqrt{b/d}+2C(2a+1/(na^2)). \tag{20}
$$
Use $n=m^3$, $a=1/m$ so that $B\le150 C/m$. The bound is uniform in the prefix length.

### 5.2. Recursion at larger totals

Use the following (unnormalized) test, with $W$ as above,
$$
L(s,\mathbf z,W)=\int_0^s 1_{d<x\le2d}W(x)
       \left[f(x,s-x,\mathbf z)-f(s-x,x,\mathbf z)\right]\,dx .
$$
Write $M=|L|$. Trivially $M\le2C$. For $s\le d$ the test vanishes. For $d<s\le4d$ rescale $x$ by $s$. The effective weight is the difference of two nondecreasing weights $1_{d<s v}W(sv)$ and $1_{2d<s v}W(sv)$, each in $[0,1]$. Therefore $M\le2sB\le8d B=:w_0$.

Suppose $s\ge4d$ and write $S=s-2d$. Split the large part $y=s-x$ in the first term of $L$ as an unmarked coordinate and in the second as a marked coordinate. Their combined error before dividing by $y$ is at most $4Cy\sqrt{b/y}+Cb\le10C\sqrt b\sqrt S$ since $b\le y\le2S$ on the band. Use
$$
 W'(x)=W(x)\frac{S}{s-\min(x,2d)}
$$
as the next weight, where the prime on $W'$ denotes the next function. This is still nondecreasing with values in $[0,1]$, and $yW'(x)=S W(x)$ on the band. Changing the order of integration on $x,u>0,\ x+u<s$ gives
$$
\left|SL(s,\mathbf z,W)-\int_0^s L(s-u,(u,\mathbf z),W')\,du\right|
   \le10d C\sqrt b\sqrt S . \tag{21}
$$
The split in the marked term may exchange the integration variable and its complement. The remaining coordinates of $f$ are symmetric. The part $u\ge s-d$ vanishes. The band $S\le u\le s-d$ costs at most $d w_0$. Hence
$$
 S M(s,\mathbf z,W)\le d w_0+10d C\sqrt b\sqrt S
   +\int_0^S M(t+2d,(S-t,\mathbf z),W')\,dt .\tag{22}
$$

For completeness put $A=2d$, $P=dw_0+A w_0$, $Q=10d C\sqrt b$. For $S\ge A$ use the upper barrier
$$
 V(S)=P/A+2Q/\sqrt A-Q/\sqrt S .
$$
It obeys $S V(S)=P+Q\sqrt S+\int_A^S V(t)\,dt$. The missing piece $[0,A]$ costs at most $A w_0$. Initially $M\le V(S)+(2C/A)S$, and applying (22) successively halves the coefficient of $S$, since $\int_A^S t\,dt\le S^2/2$. This works simultaneously at every good prefix and every admissible weight, without a measurable supremum. Thus
$$
 M(s,\mathbf z,W)\le\tfrac32 w_0+2Q/\sqrt{2d}\le 1820\,d C/m . \tag{23}
$$
For the empty prefix and $W=1$, (16) gives
$$
 L(1,\varnothing,1)=-\int_d^{2d}(1-2x)D_b(x)\,dx .\tag{24}
$$
Since $d/J_d\le4/3$, (23) implies (17).

## 6. Switching the prime variable

Apply (3) first with $Y=A,Z=C$. Its first-rank density in the first coordinate with weight $W_b(C)$ satisfies the exact limit identity
$$
a^{\rm sw}_1=\frac1{J_d}\int_d^{2d}a^{(A)}_2(x,1-x)(1-2x)\,dx.
\tag{25}
$$
Indeed both sides count the same rows with $A$ prime, $B=pq$ marked by its smaller prime in the half-open interval $(d,2d]$ on the log scale, and weight $W_b(C)$. In the ordered second-rank density exactly one ordering has its first entry in the displayed window. The log weights including the selected factors agree exactly, since
$$
 (\log A)t(p)t(q)(1-2t(p))=(\log q)t(p)(1-2t(p))t(A).
$$
Thus (25) follows before taking limits at the level of the respective finite integrals. The endpoints are null by (6). This removes any possible error due to replacing a varying logarithm on the shrinking window. The same formula holds with $A,C$ interchanged.

For the switched measures $\tau/b=2K=2m^{14}$. Equations (15),(17),(25) imply, for either switched column and every fixed even rank $r$,
$$
 (2r-1)!\int_{\Delta_r}\left(\prod_i t_i\right)a^{\rm sw}_r\,d\lambda_r
 \le \big(16(2r)^4+2500\big) C_0/m . \tag{26}
$$
In fact $2M_b-a^{\rm sw}_1$ is the weighted average in (17). The error in (15) is at most $16(2r)^4 C_0 K^2\sqrt b$, and $K^2\sqrt b=m^{-4}$. The unused column carries $W_b$ in (26). For every fixed $\rho>0$, once $b<\rho$ the mass in (3) of rows where both columns have all factors above $X^\rho$ and at least one has even rank is therefore $O_\rho(1/m)$ in the limit in $X$. There are only finitely many possible ranks for this fixed $\rho$. This is a bound at the joint, three-prime normalization.

For clarity, take one ultrafilter extending the eventual arithmetic limit along the bad sequence, common to every fixed width, rank and test. Take another extending the eventual limit in $m$. In their iterated product the inner arithmetic threshold is allowed to depend on $m$. In each coordinate use uniform probability on orderings of the factor list in (3). Regard both lists as lying in the disjoint union $\mathcal S$ of finite words with strictly positive entries, keeping their original exponents on scale $X$. Compact subsets have bounded ranks and a common positive lower bound on all entries. Conversely a positive lower bound on the entries and the bound 2 on the sum define a compact set, since the rank there is bounded. Any fixed compact set has bounded mass along the iterated filter, by the one-column upper estimate. In fact on a rank $r$ with the other column rough above $v/2$, one can use the fixed auxiliary width $v/(200r)$ in (6). On any fixed patch this estimate applies once $m$ is large enough. To remove the product of log factors on the first column use a continuous multiplier equal to its reciprocal on the patch, vanishing when the smallest part is at most half the given lower threshold and bounded in between by the reciprocal. The passage from a sum over orderings to uniform probability on them introduces $1/r!$.

Consequently the ultralimits against compactly supported continuous functions define a positive linear functional on the pair of word spaces. By Riesz representation it defines a positive regular measure $\mu_*$. Both sums of the coordinates are one almost everywhere since at finite scale they tend uniformly to one. This construction works with arbitrary finite masses off each fixed compact patch. It does not require tightness of the full unweighted measures.

Its properties are as follows.
* It is supported on pairs of odd ranks by (26), and gives zero mass to $(\Delta_1,\Delta_1)$ by absence of a prime pair $A,C$.
* For dyadic $u,v\in\{1,1/2,1/4,\ldots\}$ let $U_u$ denote lists with minimum in $(u/2,u]$. In either orientation, for nonnegative measurable tests $f$ bounded on each rank and coordinate box,
$$
 \int_{U_u\times U_v}f(\mathbf t)\,d\mu_*
 \le \frac{200A}{v}\sum_{r\ge1} r\int_{U_u\cap\Delta_r} f(\mathbf t)\,d\nu_r .
 \tag{27}
$$
The sum has only finitely many nonzero ranks. To see the domination, take a fixed rank $r$ and a continuous nonnegative test with compact support in the open region where the first minimum exceeds $u/4$ and the second exceeds $v/4$. Use the auxiliary width $b'=v/(200r)$ in (6) for the first list. For all sufficiently large $m$, $50r(b'+2d)\le1$, the cap is one and $W_{b'}$ is one on the second list. On the first list, divide by $r!\prod t_i$ using a continuous bounded extension of the reciprocal from the support. The limiting projection is thus dominated there by $(200Ar/v)\nu_r$. Equivalently one can use a cutoff increasing to the indicator of the open region, and then regularity. Restrict this measure inequality to the Borel bands to get (27). No claim of a density of the joint measure has been used.
* For the fixed smooth half-interval approximants $F_i,F_j$ defined in §8,
$$
 \int QF_i(\mathbf t)QF_j(\mathbf s)\,d\mu_*=1. \tag{28}
$$
Each profile is supported strictly below $1/2$ and has derivative $-1$ at zero. For all sufficiently small fixed $d$, the sum of the two linear widths leaves a positive margin after the loss $2d$. By (4) and the linear kernel estimate, the arithmetic integral tends to one. By the two-column bound of §2.6 the contribution of the absolute product over the complement of a fixed rough region is uniformly small as the minimum cutoff tends to zero, for all sufficiently small $d$. On that rough region, continuous cutoffs produce compactly supported tests, since sums are bounded and ranks are bounded. Applying the compact limits first to nonnegative cutoffs of the absolute value gives the corresponding tail bounds on $\mu_*$. Thus the product is integrable and its integral equals the arithmetic limit. This is the passage in VagueTail, FinitePair and PairEnd.

The remainder uses only (27), (28), the support statement and positivity. In particular it never passes a square at the level endpoint through (1).

## 7. An elementary square identity and the half-interval estimate

This part needs only (27), (28) and positivity. It uses neither a conjecture about correlations nor a square of a divisor sum at the arithmetic level endpoint.

Write $\nu=\sum_{r\ge1}\nu_r$ on $\mathcal S$, use $r$ for the rank, and let $U_u$ denote the lists with least member in $(u/2,u]$, $u=1,1/2,1/4,\ldots$. With any fixed $a>0$ we have
$$
\int_{U_u} a^r\,d\nu\ll_a u^{-a}. \tag{29}
$$
Indeed inserting $\sum_i t_i=1$ and eliminating the marked part cancels its denominator. Dropping the sum constraint on the others gives at most $a\exp(a\int_{u/2}^1dt/t)$. The same argument at a total $0<S\le1$, with the same absolute lower cutoff $u/2$ on all parts, gives at most $a(2/u)^a/S$. The variable-total measure $\nu_{r,S}$ means simplex Lebesgue measure at sum $S$ divided by $r!\prod t_i$. At $r=1$ its atom has weight $1/S$.

### 7.1. A variance identity

For $F$ continuously differentiable on $[0,S]$, put
$$
B_{m,S}(F)=\sum_{r=1}^m \int |QF|^2\,d\nu_{r,S}.
$$
Then
$$
 B_{m,S}(F)\le \int_0^S |F'(t)|^2 dt. \tag{30}
$$
Equality holds for polynomials of degree at most $m$. This estimate takes place in the continuous reference measure and is independent of $X$.

To prove it, $B_{0,S}=0$. For $m\ge1$, mark a part by inserting $\sum_i t_i=S$. Symmetry and the factorial weight, followed by Fubini, give the exact recurrence
$$
 S B_{m,S}(F)= |F(0)-F(S)|^2+
 \int_0^S B_{m-1,S-h}(F(\cdot)-F(\cdot+h))\,dh.
$$
The first term is the contribution of rank one. For $g=F'$, the second term is at most
$$
 \int_0^S\int_0^{S-h}|g(t)-g(t+h)|^2\,dt\,dh
 = S\int_0^S g(t)^2 dt-\left(\int_0^S g(t)dt\right)^2 .
$$
For the equality, put $s=t+h$ and use symmetry of the two triangles in the square. Adding the rank-one term proves (30). The difference reduces the polynomial degree by one, giving the stated equality by the same induction. All nonnegative recurrences are justified by Tonelli before finiteness is known. Letting $m$ increase gives the same upper bound over every rank.

Let $\phi_\eta$ be supported in $|t-1/2|\le C_0\eta$, with $|\phi_\eta^{(j)}|\le C_j\eta^{1-j}$ for $j=0,1,2$. For sufficiently small $\eta$ we claim
$$
 \int_{U_u}|Q\phi_\eta|^2\,d\nu\ll
 \eta\min(1,u/\eta)^2 . \tag{31}
$$
The bound without the minimum is immediate from (30). For $u\le\eta$, sum over all choices of one part $h\in(u/2,u]$, which overcounts the lists in $U_u$. Rank one is absent. The remaining measure has total parameter $S=1-h$ with multiplier $dh/h$. Its profile is $\phi_\eta(\cdot)-\phi_\eta(\cdot+h)$. The derivative is $O(h/\eta)$ and supported on a set of length $O(\eta)$. Now apply (30) at this $S$ and integrate in $h$.

### 7.2. Two other estimates

For fixed $a>0$,
$$
 \int_{U_u}a^r |Q\phi_\eta|\,d\nu \ll_a \eta^2 u^{-2a}. \tag{32}
$$
Here is a proof using only integrations on products of intervals. Take the lower cutoff $l=u/2$. Mark and eliminate a part as in (29), and in the terms containing that part complement the subset. For each remaining list of length $j$ in the cube we thus have to control $|QF|$ for $F(t)=\phi_\eta(t)$ and $F(t)=\phi_\eta(1-t)$. The rank-one term vanishes. Write either function as $tG(t)$ on the nonnegative axis, with $G(0)=0$. We have $\int_0^1 |G(x+z)|dx\le D\ll \eta^2$ for every $z\ge0$, since the bump stays away from both ends.

Let $A_j$ bound the integral of $|Q(tG)|$ in $j$ independent variables on $(l,1)$ with density $\prod dt_i/t_i$, uniformly also over translates $G(\cdot+z)$, $z\ge0$. We may take $A_0=0$. Inserting a part $h$ changes the expression with the remaining list $\mathbf t$ to
$$
Q(tG)(\mathbf t)-Q(tG(\cdot+h))(\mathbf t)-hQ(G(\cdot+h))(\mathbf t).
$$
The last term has the factor $h$ cancelling $dh/h$. Expanding only that term and integrating in $h$ bounds its contribution by $(2\log(1/l))^jD$ for a remaining list of length $j$. Hence we may take
$$
A_{j+1}=2\log(1/l) A_j+(2\log(1/l))^jD=(j+1)(2\log(1/l))^jD .
$$
After marking, a remaining list of length $j+1$ has denominator $(j+1)!$. Summation with tilt gives $2Da^2\exp(2a\log(1/l))$, as required. This argument and the bounds below are uniform in finite rank truncations.

For each fixed smooth $G$ with bounded derivatives through order six on the nonnegative axis we have
$$
 \int_{U_v}r |QG|^4\,d\nu \ll_G v^4. \tag{33}
$$
For $0<l\le1$, put
$$
A_m(l,S,F)=\sum_{r=1}^m(9/8)^r\int_{\min t_i>l}|QF|^4\,d\nu_{r,S}.
$$
Use $H_k(l)$ for common upper bounds over $m$, $(k+1)/8\le S\le1$ and profiles $F$ with derivative bounds $B$ through order $k$, including order zero. By (29) and $|QF|\le 2^r B$ we have $H_0(l)=144 B^4 l^{-18}$ as an upper bound, since $16(9/8)=18$. At $l\ge1/16$ this gives a constant for all the required $k$. Decrease the cutoff from $2l$ to $l$ for $l\le1/16$. Mark a part $x$ in $(l,2l]$, overcounting the increment by positivity. The remaining profile is $x$ times the divided difference $(F(t)-F(t+x))/x$. Its derivatives through order $k-1$ have bound $B$, and $S-x\ge k/8$. Integrating $x^4\,dx/x$ gives the valid recursion for upper bounds
$$
 H_k(l)=H_k(2l)+(9/8)(2l)^4 H_{k-1}(l).
$$
For $k=1,2,3,4$ this gives upper bounds of orders $l^{-14},l^{-10},l^{-6},l^{-2}$. The increment at $k=5$ is $O(l^2)$, yielding a uniform constant. Finally the increment at $k=6$ is $O(l^4)$. Take $l=v/2$, $S=1$, and use $r\le8(9/8)^r$ to obtain (33). For $v\ge1/8$ the crude estimate suffices.

### 7.3. Strict room in the exponents

Set $x=Q\phi_\eta(\mathbf t)$, $y=QG(\mathbf s)$ on $U_u\times U_v$. Use (27) in both orientations. For $r$ the length of $\mathbf t$ put $D_r=(r+1)/200$. Then (29),(31),(32),(33) give the four bounds
$$
\begin{aligned}
 \int (3/4)^r |x|/D_r\,d\mu_* &\ll v^{-1}\eta^2 u^{-3/2},\\
 \int |x|^2/D_r\,d\mu_* &\ll v^{-1}\eta\min(1,u/\eta)^2,\\
 \int (5/4)^r/D_r\,d\mu_* &\ll v^{-1}u^{-5/4},\\
 \int |y|^4\,d\mu_* &\ll_G u^{-1}v^4 .
\end{aligned} \tag{34}
$$
All four integrals here are over the indicated pair of bands. The first three integrals use $r/D_r\le200$. Bernoulli's inequality and the strict numerical comparison
$$
D_r^{12}\le ((201/200)^{12})^r,\qquad (201/200)^{12}<(3/4)^2(5/4)^3
$$
show that $|xy|$ is bounded by the product of the four integrands in (34) to the respective powers $2/16,7/16,3/16,4/16$. Hölder gives
$$
 \int_{U_u\times U_v}|xy|\,d\mu_*
 \ll_G v^{1/4}\eta^{11/16}\min(1,u/\eta)^{7/8}u^{-43/64}.
$$
Indeed $3/16+15/64+1/4=43/64$, whereas $11/16=44/64$. Summing both geometric tails in $u$ and then the $v$ bands gives
$$
 \int|Q\phi_\eta(\mathbf t) QG(\mathbf s)|\,d\mu_*\ll_G\eta^{1/64}. \tag{35}
$$
The two direct geometric sums give exponent $1/64$. For the implementation write $\eta=2^{-n}/16$, $u=2^{-m}$, $v=2^{-\ell}$, $\varrho=2^{-1/128}$. After absorbing the fixed factors of 16, the uniform block bound used in Lean is $O_G(\varrho^{n+m+\ell})$. Indeed on raising to the sixteenth power the needed integer inequality is
$$
16(n+m+\ell)+2(192m+128\ell)+7(128\ell)
 +3(160m+128\ell)+4(128m)
 \le 2(256n)+7(128n+256(m-n)_+)+4(512\ell).
$$
The surplus on the right is $1392(n-m)+496\ell$ when $m\le n$, and $400(m-n)+496\ell$ when $m\ge n$. This is Dyadic16.slack. It allocates a positive geometric rate to all three indices, which alone suffices. With the coordinates interchanged we can put $y=1_{\Delta_1}$, since (33) holds immediately for this function. Thus
$$
 \int_{\Delta_1\times\mathcal S}|Q\phi_\eta(\mathbf s)|\,d\mu_*\ll\eta^{1/64}. \tag{36}
$$
This argument never assumes joint absolute continuity of the two lists.

## 8. The final contradiction

Let $F_0(v)=(1/2-v)_+$ for $v\ge0$. Write $\psi$ for a fixed smooth transition which is zero on $(-\infty,0]$ and one on $[1,\infty)$. Put $\eta=2^{-n}/16$ and $F_\eta(v)=(1/2-v)\psi((1/2-v)/\eta-1/2)$. This is linear up to $1/2-3\eta/2$ and zero from $1/2-\eta/2$ on. Then $F_\eta'(0)=-1$ and $F_\eta-F_{\eta/2}$ is of the type in (31). Consequently for a fixed opposite approximant $G=F_{\eta_j}$ supported strictly below $1/2$, (35) is summable along dyadic $\eta$, and
$$
\int QF_0(\mathbf t)QG(\mathbf s)\,d\mu_*=-G'(0)
$$
by (28). Indeed the series of differences converges absolutely in $L^1$, and on each finite list the pointwise limit is the asserted one. The identity
$$
F_0(v)-F_0(1-v)=1/2-v\qquad(0\le v\le1)
$$
and complementation of subsets give $QF_0=\tfrac12 1_{\Delta_1}$ on all odd ranks. The finite difference of an affine function in two or more variables is zero, and at rank one the evaluation is direct. Both ranks are odd $\mu_*$-almost everywhere. We have proved
$$
\frac12\int_{\Delta_1\times\mathcal S}QG(\mathbf s)\,d\mu_*=-G'(0).
$$
Take $G=F_\eta$ and use (36) to pass to the limit **after** the first coordinate has become the rank-one test. This gives
$$
\frac14\mu_*(\Delta_1\times\Delta_1)=1.
$$
But that set has zero mass by the absence of a prime pair $A,C$ at every finite $X$. This is the contradiction. It leaves a normalized gap of 1, or equivalently 4 units of rank-one pair mass. The two sequential limits are essential since (35) was only required for a fixed smooth opposite function.

### Scope of the first argument

The argument so far is qualitative under ordinary EH at every fixed level below one. All limits in the progression estimates have $X$ tending to infinity with the other parameters fixed. Next let $m\to\infty$, followed by the two successive half-interval limits. It gives no numerical level such as $0.999999$. The exact endpoints, finite factor $C_X$, and marked prime range are specific to the reflected model. The two prime entries in the conclusion are genuine primes. The proof imposes no adjacency condition on the primes of difference six.

## 9. A single sufficient level

The argument so far allows every fixed level below one. We now give a stronger formulation. There is a **fixed rational threshold** $t<1$, defined by an obstruction for nonnegative finite tables, such that the estimate at any one $\theta\in[t,1)$ suffices. All powers of the logarithm remain available at that one level. The definition of $t$ gives no practical numerical value.

Here it is important to specify how the choice of $t$ is made. An assertion that there exists some $k$ for which an implication follows would, by classical logic, already follow from the theorem using every $k$. In fact, if the conclusion were false then some hypothesis would have to fail. The following construction gives a stronger structural certificate. It excludes all abstract tables at a positive resolution before using any distribution assertion or the arithmetic conclusion. The threshold works with the same fixed constants even if the arithmetic tables are replaced by completely different finite tables.

### 9.1. The finite tables and the width restriction

Fix an ultrafilter $u$ on the sequence indices and a type of labels. In the application we take a fixed extension of the eventual filter on the natural numbers. One row consists of a finite set of labels with real weights and a pair of finite real lists attached to each label. A table consists of two sequences of forward rows, one sequence of switched rows for each $m$, and a real number $M_m$ for each $m$. For clarity, each sequence is indexed by the inner variable governed by $u$. The word “finite” refers to the individual rows, not to the total number of tests.

Fix a nonnegative constant $A$ and finite real costs $T_m$ and $P_{jk}$. Write
$$
 b_m=m^{-64},\quad d_m=m^{-50},\quad
 e_{jk}=\frac15\min(\eta_j,\eta_k),\quad \eta_j=2^{-j}/16.
$$
Use only $m\ge2$ for which $b_m+2d_m<1/12$. Require the positivity, ordering, asymptotically unit sums and absences used in §§4–8 for the relevant columns. Require the exact marked-window comparisons preceding (25), in both directions. In particular the two forward sequences themselves are independent of $m$.

For a prescribed resolution $\sigma>0$, impose the following additional tests. All limits, eventual inequalities and arbitrary positive error tolerances at this stage refer to $u$.

1. Whenever $b_m\ge\sigma$, require $0\le M_m\le A/b_m$, the rank tests (6) with $A$ in the numerator, and the two polynomial test inequalities from §3 with error coefficients $A$. Use width $b_m$ and loss zero in the forward direction, width $b_m$ and loss $2d_m$ after switching. Both orientations use the same $M_m$.
2. In the switched rows also require the rank upper tests with any $b\ge\sigma$ and $b+2d_m<1/12$. This includes the auxiliary widths in the proof of (27).
3. When $\sigma\le1/64$, the forward third-rank test of §4.1, restricted to the opposite list having a factor below $\rho$, has eventual upper bound $6(\rho/b_m)^2T_m$ for each $0<\rho\le1/64$. Here the product moment includes the extra product of the coordinates used in (15).
4. Whenever $\sigma\le e_{jk}$ and $2d_m\le e_{jk}$, require the mixed evaluation of $F_{\eta_j},F_{\eta_k}$ to tend to 1. For each integer $J\ge0$ the corresponding absolute evaluation on the set where either least coordinate is below $e_{jk}2^{-2J}/4$ must eventually be at most $8\cdot2^{-J}P_{jk}$.

These are precisely the conditions of `Resolution.Evidence`. They have no primality test or progression estimate. They still allow all fixed ranks and all fixed test functions. No convergence rate uniform in those tests is imposed.

### 9.2. The uniform obstruction

**Lemma.** For each fixed choice of labels, $u$ and costs, there is an integer $n\ge64$ for which no table satisfies the tests at $\sigma=1/n$.

Suppose otherwise. For each $i\ge0$ choose any successful table at $\sigma_i=1/(i+64)$. Let $v$ be an ultrafilter extending the eventual filter on the $i$-indices. Use the product in the order
$$
 \mathop{\rm lim}_{i\to v}\mathop{\rm lim}_{a\to u}.
$$
At the combined index $(i,a)$ take the actual rows of table $i$ at index $a$. No limit of individual rows or sets of labels is needed. Every positivity, ordering or absence assertion and every exact link for fixed $m$ persists for this product filter. The unit-sum condition persists by testing each positive tolerance separately.

Fix an admissible $m$. Eventually $\sigma_i\le b_m$. The corresponding means lie in $[0,A/b_m]$ and so have a limit $M_m$ along $v$. The two main integrals for any one polynomial test are linear in the mean. Give half the error tolerance to the change of this mean and the other half to the inner test. Thus both moment inequalities survive with the same costs. The upper rank tests are immediate, and any fixed auxiliary width $b>0$ is eventually available whenever $b+2d_m<1/12$. For a fixed third-rank test one can first make $6(\rho/b_m)^2T_m$ arbitrarily small. For any fixed pair of approximants, $2d_m\le e_{jk}$ eventually in $m$, $\sigma_i\le e_{jk}$ eventually in $i$, and $8\cdot2^{-J}P_{jk}$ can be made arbitrarily small by taking $J$ large independently of $m,i$. This proves both required tail conditions. The limit of the main mixed evaluation is 1 by the inner test followed by the limit of a constant.

Consequently these new rows satisfy all the hypotheses of the row argument of §§2.7–8 with no positive lower cutoff. Those sections after the arithmetic estimates need only the stated tests on nonnegative rows. The proof of §4.1 still uses the same forward rows at different widths, and the same mean occurs on both sides of the switch. The contradiction in §8 proves the lemma. In Lean, `ResolutionLimit`, `ResolutionMerge` and `ResolutionCutoff` implement these steps. The lemma is unconditional even when the costs and the row labels are arbitrary.

### 9.3. Realizing the tests at one level

Choose once and for all the constant $C$ for the square majorant, a smoothness bound $B$ through order five for the base profile, bounds $B_2,B_3$ for the reversed power profiles and the translates of their first derivatives as in §3.1, and one bound $H_j$ through order five for each half profile. All these choices are available without EH. With $Q_D=4(484D)^2$ and $E(D,C)=(3Q_D+4C)C$ take
$$
\begin{aligned}
 A&=\max(Q_B,4C^2,2E(B_2,C),2E(B_3,C)),\\
 T_m&=3(Q_B/b_m)(4C/(1/64))+1,\\
 P_{jk}&=\Pi(H_j,C,e_{jk})+\Pi(H_k,C,e_{jk}),\\
 \Pi(D,C,r)&=6Q_D(4C/r)+D^2.
\end{aligned}
$$
These are finite constants in the tests, not constants in the conjectured distribution estimate. The mean bound follows by applying the square-kernel estimate at each fixed width before taking its ultralimit. The $+1$ in $T_m$ absorbs an eventual error tending to zero. The two contributions to $P_{jk}$ are the two choices of the long square in §2.6.

Fix the label type consisting of an integer and three lists of integers, and fix $u$ as above. Let $n_*$ be the least integer given by §9.2 for these costs. Set
$$
 K_*=2n_*+2,\qquad t=\frac{K_*-1}{K_*}.
$$
Now assume only (1) at $k=K_*$. By monotonicity it gives all the integer levels $2\le k\le K_*$. Whenever the margin $\delta$ in §2.1 is at least $1/n_*$, one has $\lceil2/\delta\rceil+2\le K_*$. The rank and power tests have margin $b+\tau\ge b$. The third-rank tail has margin $1/64$. For each required mixed pair the tail margin is $e_{jk}$ and the signed main calculation can use $(\eta_j+\eta_k)/4\ge e_{jk}$. The prime quadrature uses only modulus one. This accounts for all uses of the distribution assertion. The progression errors can depend on the fixed test and its rank, since each limit is taken only after these parameters are fixed.

An unbounded sequence of counterexamples now gives exactly the forbidden table at $1/n_*$ by §§1–3 and the exact switching identities. This proves the central theorem and the global disjunction at $t$, and hence at any fixed larger level below one. The von Mangoldt equivalent follows at that same level by §1.1. The Lean theorem `EHReflect.Resolution.fixed_result` gives both implications using the independent statement `StandardProblem.FixedResult`. The choice of the threshold is qualitative. There is no assertion here that $n_*\le499999$ or that $\theta=0.999999$ suffices.
