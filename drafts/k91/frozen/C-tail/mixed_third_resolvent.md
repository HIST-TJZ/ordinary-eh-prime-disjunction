# Mixed third defects from pure third defects (C246)
New elementary functional-analytic lemma. It is independent of arithmetic; actual pure quartic estimates still require source extension. This is not a proof of full target by itself.

## 1. Marked probability state and null sets
Fix p=2 or 3 distinct marked positions. At each rank r≥p reorder labels into first p coordinates, keep remaining tail permutation-symmetric. State is countable disjoint union of standard unit simplices of each rank, with their usual finite simplex measures. Work in Banach product of their L∞ spaces restricted to functions invariant under tail permutations, norm supremum of essential sup over ranks. AllTests signed F represents an element of this space if size uniform M (Completion). For label i coordinate y_i>0 define T_i F = (1/y_i)∫_0^{y_i} F(split marked y_i into retained marked u and unmarked y_i−u appended to tail) du; at y_i=0 arbitrary identity representative. Each T_i respects almost-everywhere classes: affine split map from parent simplex×[0,y_i] onto next simplex is linear permutation with Jacobian one in simplex coordinates, so Fubini gives a.e. fork preservation; factor 1/y_i finite a.e. and tail permutation preserves simplex measure. All ranks countable. Thus T_i positive contraction on Banach space, as is multiplication by y_i. Distinct splits commute up to swapping appended tail parts; limits preserve tail symmetry, and multiplication by y_i commutes with T_j for i≠j. Hence bounded operators D_i=y_i(T_i−I) commute pairwise, ||D_i||≤2. This is exactly Moments.defect at persistent mark, with same marked child convention. D_i^3 F is ordinary same-head error^3 after permuting label i to first (F originally symmetric, iterates tail symmetric). Mixed D_i^2D_j and D_iD_jD_k coincide with needed marked-tail types by commutation.

U_i=I+D_i=(1−y_i)I+y_i T_i positive contraction. e^{t D_i}=exp(-t)Σ_{n≥0} t^n U_i^n/n! contraction for t≥0, strongly norm-continuous bounded-generator semigroup. Resolvent
R_i(t)=(I−tD_i)^−1=(1+t)^−1Σ_{n≥0}(t/(1+t))^n U_i^n
contraction, commuting with all D_j,R_j. Also R^k=∫_0^∞ e^-s s^{k−1}/(k−1)! e^{tsD} ds (Bochner integrals via resolvent or repeated convolution). All identities on quotient L∞; no dependence on pointwise versions under splitting.

## 2. Pure bounds and filters
Assume ||F||≤M, ||D_i³ F||≤δ for every label. If δ=0, limit argument below with T→∞ gives mixed exactly zero. Else let L=max(0,ceil(log2(M/δ)/3)), T=2^L.

W=I−R=−tDR. Use filter depending on derivative multiplicity a_i:
P1(t)=R(1+W+W²)=3R−3R²+R³,
P2(t)=R²(1+2W+3W²)=6R²−8R³+3R⁴.
I−P1=W³, I−P2=W³(1+3R). Contact order3 exactly, D_i commutes with these powers.

Gamma kernels:
P1=e^-s (3−3s+s²/2), P2=e^-s(6s−4s²+s³/2). L1 bounds via Cauchy on Exp(1), polynomial squared moments ∫ e^-s p1²=3, ∫ e^-s p2²=12. Therefore ||P1||≤√3<7/4, ||P2||≤√12<7/2.
Integrating by parts (D e^{tsD}=t^-1 d/ds), ||DP1||≤(3+√14)/t<7/t: derivative polynomial -6+4s−s²/2 has squared moment14 and kernel endpoint3. P2 endpoint0, derivative endpoint6; second derivative polynomial −20+25s−7s²+s³/2 squared moment106. Hence ||D²P2||≤(6+√106)/t²<17/t².
DR³ kernel derivative of e^-s s²/2 has absolute integral 4e^-2<11/20, so ||DR³||≤(11/20)/t. D²R³ kernel second derivative e^-s(1−2s+s²/2) has L² Exp(1) norm1; no boundary terms. Thus ||D²R³||≤1/t².

Let Q_a(t)=P_a(t)−P_a(2t). Since highpass factors t³D³R³,
||D Q_1(t)F|| ≤ (11/20)(1+4)t² δ = (11/4)t² δ,
||D² Q_2(t)F|| ≤ (1+3)(1+2)t δ =12 t δ.
Also ||Q_1(t)F||≤9 t³δ and ||Q_2(t)F||≤36 t³δ. These bounds remain valid after placing all commuting other operators outside pure derivative factor; no bound on pure derivative of a differently marked nonsymmetric function is assumed.

## 3. Mixed product telescope
For target multiindex α with positive entries on distinguished p labels, sum α=3, use corresponding P_{α_i} and product P(t)=∏P_i(t). Telescoping P(t)−P(2t) one factor at a time yields p terms, mixed D^α applied to each is bounded by Q along its own pure D_i³ and smoothing all other P factors, using commutation.
If p=3, α=(1,1,1), per middle scale 1≤t<T: ≤3*(11/4)*7² δ=404.25δ. If p=2, α=(2,1), per middle scale ≤12·7+(11/4)·17=130.75δ.
For small dyadic t=2^-j, j≥1, use bounded ||D^α||≤8, ||P1||≤7/4,||P2||≤7/2. p3 step≤3·9·8·(7/4)^2 t³δ; sum over j≥1 = step coefficient /7 ≤94.5δ (exact coefficient 661.5/7=94.5). p2 step≤8(36·7/4+9·7/2)t³δ=756t³δ, sum108δ.
Large remaining term D^α P(T)F bounded by smoothing p3≤7³ M/T³≤343δ, p2≤17·7 M/T³≤119δ. P(t)→I in operator norm as t→0, D^α bounded; telescope absolutely converges at small scales and finite middle. Therefore
  ||D_1 D_2 D_3 F|| ≤δ(404.25 L+437.5)≤512(L+1)δ,
  ||D_1² D_2 F|| ≤δ(130.75 L+227)≤256(L+1)δ.
Pure type already≤δ. Thus uniform mixed third defect control with logarithmic, not power loss; previous Volterra recurrence f^1.5 is avoided. This is not interpolation from lower-order mixed bounds; only pure third, size, Markov commuting structure needed.

## 4. Actual quartic bridge
For fine width f, signed Completion size ||F||≤A_f/f. For small marked y≤H f (H=26 or larger if quartic row cap needs), recursively ||D_i^k F(t)||≤(k+1) M y^k; integrate bound at retained child u then multiply y, gives k+2 coefficient. Thus pure D_i³≤4(A_f/f)(Hf)^3=4 A_f H³ f². For large y, quartic signed arithmetic to give O(A4 h³/f), h=2f+rad≤3f, ordinary EH same level. Algebra E=B−multiply y:
E³F=B³F−2y B²F+∫(2y²−u(y−u))F(u,y−u,l)du−y³F.
After signed convention (-1)^rank(a−M), every refined rank term corresponds to completed fourth polynomial divisor difference / (rank! prod), with coefficients rank1 y³, rank2 2y²−uv, rank3 2y, rank4 1; constant baseline cancels (B³1=y³/6 etc equivalently E³ const=0). Quartic main actual derivative 4 y³ M. PowerProfile/PowerSigned/PowerLimit generic j; compare_point j restriction replace by uniform positive product-box derivative representation: for r≤j, Q complete j at t+e = j_falling_r ∫_{[0,x_i]}(t+e−Σu)^{j-r} du. Base ≥volume*(t/2)^(j-r) by Jensen, e≤a t and e≤t, relative diff≤k2^{2k−1}a≤96a for j4,k≤3; r>j identically zero. Drift→0. Rank2 weight uv not merged-only Lift but ranked_slice symmetric unmerged test handles. Family.exact/Fubini for rank1..4; Large26δ anchor from 4 merged digits if cap threshold4.2δ, largest≥y/4>6δ; source transport needs explicit four-way lift. Reverse power j4 smooth, finite derivative energies and same direct-mark arithmetic support, no extra analytic hypothesis. Exact A4 rate and source proof to be established. Once pure global δ3=O(f²), this lemma supplies ALL third split defects for D348 face-corrected grade moments with log loss.

## 5. Explicit quartic signed rate and source lifting
Choose fine h=3f (rad≤f), reverse support Lh with L=37/10. On t∈[0,1], profile f_4(t)=t^4; on [1,1+a], derivative 4(1−(t−1)/a)^2, a=51/100; at t=1+a height H=1+4a/3, then cubic fall H(1−3z²+2z³) for z=(t−1−a)/(L−1−a). Nonnegative ≤t⁴; C1 with tiny smooth joins after t=1 and before endpoint preserving exact near-origin t⁴ and derivative-energy slack. Exact E1=16/7+16a/5+(6/5)H²/(L−1−a)=349028/63875<5.5, E2=144/5+64/(3a)+12H²/(L−1−a)^3=21978982544/297598005<74. Direct marked AMGM rate (E365/366) using v=.16, nearlinear R1.01, fine fixed base guard1.34 gives A4≤1.34(√(5.5·1.01/.16)+2√(74·1.01·.16))=17.1633174<18. Moving translation error via FTC integration over log3/(h logX)→0, no additive2/L. Arithmetic room (2L+v+1)h≤25.68 f<26 f exactly; source same marked least-prime window, arbitrary polynomial j. Other side profile fixed physical f, quotient norms uniform compact family. Old cap4.1→4.2δ, gain4δ and merged four digits father y>26δ imply greatest≥y/4>6.5δ, cap full and anchor leakage <4·4.2δ+δ=17.8δ<26; hence extend Family.triple to four-way by same cap/fork composition, or apply Family.exact direct rank k+4 with symmetric continuous unmerged polynomial and support. Rank2 unmerged (2y²−uv) test requires weighted fork integral, not merged-only Lift; allowed arbitrary rank test. The completed row signed quartic main 4 y³ M and each residual exact coefficient proven in §4; dual separation of nonnegative continuous tests on y>26f yields pointwise AE bound |D_i³ F|≤18 h³/f=486 f². Small y≤26f, |D_i³ F|≤4 A_f y³/f≤949104 f² with A_f=13.5. Thus global pure δ3=949104 f², and all mixed ≤512(L+1)δ3 with L=max(0,ceil(log₂((13.5/f)/δ3)/3)). No new distribution assumption other than fixed EHAt, quartic polynomial identity and direct-mark estimates. Exact numeric quartic_rate.py/log.
