# The global disjunction from ordinary Elliott–Halberstam

This is a public timestamped research archive. The formal theorem is a conditional implication. We first state it using full ordinary EH, then specify the single-level strengthening.

For every fixed integer $k\ge2$ and every nonnegative integer $D$, assume there exist $C>0$ and $x_0$ such that for every integer $x\ge x_0$,
$$
\sum_{\substack{1\le q\le x\\q^k\le x^{k-1}}}
\max_{\substack{0\le a<q\\(a,q)=1}}
\left|\sum_{\substack{p\le x\\p\ {\rm prime}\\p\equiv a\bmod q}}\log p
-\frac{x}{\varphi(q)}\right|\le \frac{Cx}{(\log x)^D}.
$$
The residue modulo $1$ is $0$. Constants and the initial threshold may depend on $k,D$. This is the log-prime form of ordinary EH. Since $1-1/k$ is cofinal below one and each summand is nonnegative, it is equivalent to taking every fixed real level $0<\theta<1$. The hypothesis only concerns a single endpoint in each estimate. It makes no assumption about convolutions or uniformity as the exponent tends to one.

Under that hypothesis at least one of the following two global alternatives holds.

1. For every natural number $X$ there is a prime $p\ge X$ such that $p+6$ is prime. No consecutiveness is required.
2. There is a natural number $N_0$ such that for every $N\ge N_0$ divisible by six, either $N$ or $N+6$ is a sum of two primes.

The proof excludes any unbounded sequence of multiples of six on which the three numbers $n,N-n,N+6-n$ never have two prime entries at the same $n$ in $N\le3n\le2N$. If the first alternative fails beyond a bound $P$, the reflected pair would have smaller entry $N-n\ge N/3\ge P$ whenever $N\ge3P$. The two remaining pairs give precisely the two sums in the second alternative.

## One fixed sufficient level

For some fixed rational $t\in(0,1)$ determined in advance by the positive row obstruction, it suffices to assume the displayed estimate for a single fixed level $\theta\in[t,1)$, using $1\le q\le x^\theta$ as the modulus range and retaining every fixed $D$. Equivalently one may use the usual von Mangoldt function at that same level. The constants may depend on the fixed exponent and on $D$.

To define $t$, restrict every test requiring distribution to a support margin of at least $1/n$. For fixed costs of the smooth profiles, there is an integer $n\ge64$ for which no abstract table can satisfy those tests. This follows by an iterated ultrafilter on hypothetical tables, prior to using any distribution assertion. Take the least such $n_*$ and set $t=1-1/(2n_*+2)$. The quantitative relation between the margin and the modulus level is proved in OneLevel.lean. The obstruction is proved in ResolutionCutoff.lean. OneBoard.lean turns genuine counterexample sequences into the forbidden tables. See §9 of Proof_EN.md for the full construction. A numerical evaluation of $n_*$ is not available.

## Source guide

OneContract.lean defines the single-level hypothesis and specification by importing only the independent Contract.lean. In OneConclusion.lean the theorem EHReflect.Resolution.fixed_result proves that specification at the particular threshold EHReflect.Resolution.exponent. The theorems fixed_theta and fixed_psi use the log-prime and von Mangoldt hypotheses respectively, and each implies both the stronger central assertion and the requested global disjunction.

The independently elaborated specification is in Lean/EHReflect/Contract.lean. It imports only mathlib. CrossCheck.lean directly verifies that the proof terms inhabit these types. EHReflect.explicit_prime_disjunction in Explicit.lean uses every real level below one with log-prime sums. EHReflect.mangoldt_prime_disjunction in PsiStatement.lean uses the standard von Mangoldt function. Psi.level_iff proves the equivalence at each fixed level below one. EHReflect.explicit_central_pair and EHReflect.mangoldt_central_pair prove the stronger central-interval assertion. Conclusion.lean contains the cofinal integer-exponent form. PowerEnd.lean and RealPowers.lean discharge all inputs to Board.incompatible, using rank_upper, third_tail, mixed_tail, mixed_main and the completed polynomial estimates. ActualEstimate.lean is the arithmetic passage back to the common table of integers. Proof_EN.md explains the arithmetic normalization by finite harmonic inversion and the full sequence of limit arguments. RowEnd.lean gives the last reduction to a positive joint measure with controlled odd ranks. The half-interval argument is sequential in the two coordinates. It forces the normalized rank-one pair mass to be 4, while the integer obstruction makes it zero.

Run the checker from the Lean directory with the official Lean 4.19.0 toolchain and a clean, built mathlib4 checkout at c44e0c8ee63ca166450922a373c7409c5d26b00b.

~~~sh
MATHLIB_DIR=/absolute/path/to/mathlib4 python3 check.py
~~~

The checker rebuilds all project source modules without using a prebuilt project library. It also replays the project and its complete transitive dependencies into an empty Lean kernel environment at trust level zero, then compares a regenerated dependency graph with the supplied version. It collects the transitive kernel dependencies of every safe project declaration and of all project theorems separately. The approved basic axioms are propext, Classical.choice and Quot.sound. The mathematics is conditional on EH and does not establish a single numerical level of distribution such as 0.999999.

## Additional verification for the 323-module snapshot

The transitive closure of all 4,355 safe project declarations contains 46,105 declarations. The official Lean kernel replay starts with an empty environment at trust level zero. The unmodified Rust checker nanoda also accepted the entire closure plus 11 standard Nat declarations needed for primitive reduction, with a hard allow-list of propext, Classical.choice, and Quot.sound. In a separate run Lean4Lean replayed the 323 project modules against their imports. Its fresh-from-scratch mode fails on standard-library Nat.gcd alone and is excluded from the full-closure claims. See report 16 and extra/cross.py for versions, scope, and reproduction. In particular, terms.txt hides proof bodies for readability. It is not the input to the Rust checker.
