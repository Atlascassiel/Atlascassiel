# The signed order-three count through prime products of size $B^{2.501}$

I subsequently [extended the upper endpoint to $B^{13/5-\varepsilon}$](FrequencyAverageCount.md) with the new [average over congruence lattices](FrequencyAverage.md).

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**In the expansion below I obtain**
$$
\boxed{\displaystyle
\sum_{\substack{T\subseteq\mathcal P\\q(T)\le B^{2.501}}}
\widetilde M_h(T)=\frac{12X}{\pi^2}+O\big(X(\log B)^{-1/12}\big).
}
\tag{1}
$$
**This passes the earlier threshold $B^{5/2}$ for this partial sum.** The new input is an average over nonzero short frequencies. The [lattice proof](FrequencyNorm.md) handles the case where their cubic values are nonzero multiples of the modulus. The remaining larger products include exact integer boundary effects and are still unresolved.

The argument uses [Carlo Pagano's parametrization and estimates with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf) and earlier written results linked at each step. The [Lean checks](FrequencyNorm.lean) cover five new algebraic identities. The estimates await independent review. This does not settle the second moment at 3 or the [general Sylow law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

## The expansion and its parameters

Use the [mixed differences with real lengths at incomplete determinant support](OutsideSquaresCount.md#define-the-expansion). Set
$$
X=B^4,\quad N=B^2,\quad A=10(3^{1000}+1),\quad Z=(\log B)^A,
$$
$$
\eta=1/100,\quad \tau=\eta/10000=10^{-6},\quad h=\tau/(10^5A),
\quad Q=B^{2-\eta},\quad D_*=B^{2.501}.
$$
The upper endpoint $D_*$ is now independent of $\eta$. Let $\mathcal P$ consist of the primes in $(Z,B^{20}]$ and $q(T)=\prod_{p\in T}p$. At primary tuple $q_0=(v,a,b,c)$ put $m=abc-v^3\ne0$. For each $T\subseteq\mathcal P$ test primes through $Z$ and those of $T$, keeping the [same real and arithmetic cuts](LongProducts.md#statement-and-conventions).

The contribution $\widetilde S_h(T)$ uses real lengths for the three middle coefficients at tuples with an untested determinant prime. It uses the exact normalized integer counts at every other tuple. Then
$$
\widetilde M_h(T)=\sum_{U\subseteq T}(-1)^{|U|}\widetilde S_h(T\setminus U).
$$
At full determinant support either version is zero unless $q(T)\ge B^{3-2h}$. Indeed $|m|\ge B^{3-h}$ and the product of the small and excess determinant powers is at most $B^h$. Hence through $D_*$ one can use lengths everywhere. At $T=\mathcal P$ we recover the fully tested value with its exact integer counts.

## Replace the old frequency bound

For each [direction lattice](DualCubicFrequencies.md#the-arithmetic-of-the-frequencies) write
$$
E_\Lambda=\frac1e\#\{u\in d\Lambda^*:0<\|u\|_\infty\le d B^{0.001}/N\}.
$$
The [new estimate (1)](FrequencyNorm.md#statement) is $\sum_{q_0,d,\Lambda} E_\Lambda\ll XB^{-0.001+o(1)}$ through $D_*$. For a semialgebraic weight $J$ of the type in the [earlier Poisson estimate (2)](DualCubicFrequencies.md#from-frequencies-to-integer-counts), bounded by $M_0$, it gives
$$
\left|\frac{d^2}{N^3}\sum_{n\in w+K\Lambda}J(n/N)
-\frac{\int J}{K^3 e}\right|
\ll \frac{M_0}{K^3}\left(B^{-100\tau}/e+E_\Lambda+B^{-10}\right)
\tag{2}
$$
for all $K\le B^{20\tau}$ and all translates. In fact use the same inner and outer smooth bounds of width $B^{-100\tau}$. Bound each retained nonzero Fourier coefficient by $O(M_0)$ before multiplying by $1/(K^3 e)$. The tail starts with decay argument at least $B^{0.001-120\tau}$, a positive fixed power, so it costs less than the last displayed error. This proof uses no pointwise packing estimate beyond the old endpoint.

Call a tuple irregular here if at least one of its lattices with $e\le B^{20\tau}$ has $E_\Lambda>0$. Their number is $O(XB^{-0.001+20\tau+o(1)})$. For regular tuples with such $e$, (2) gives the comparison to the complete mean used earlier, even with an additional periodic weight of period at most $B^{20\tau}$. Sum over cosets with the absolute coefficients for an upper bound. The [short generators](DualCubicFrequencies.md#counting-the-next-digit-by-short-translations) of size $O(NB^{-50\tau})$ also follow as before. A positive bump in each translated cube of scaled radius $B^{-50\tau}$ has positive main term of order $B^{-150\tau}/e$ and no retained nonzero frequency. The smooth tail is negligible, so the short connecting vectors generate the lattice. This step uses the smooth formula directly.

We also need to discard whole masses before imposing auxiliary tests. For any family $\mathcal B$ of primary tuples, (2) with a fixed enclosing box and $K=1$ gives
$$
\sum_{q_0\in\mathcal B}\sum_{d,\Lambda}
\frac{d^2}{N^3}\#\{n\in\Lambda:\|n\|_\infty\le C'N\}
\ll B^{o(1)}\left(\#\mathcal B+XB^{-0.001}\right).
\tag{3}
$$
For the subfamily $e>B^{20\tau}$ over all tuples the same sum is $\ll XB^{-20\tau+o(1)}$, retaining $1/e$ in the main term. The choices per tuple cost $B^{o(1)}$. These are **summed** mass bounds. They replace the pointwise large-$e$ estimate in the earlier proof wherever a whole lattice is charged. The nonzero product $F A_2 A_3 A_4$ on the actual support bounds the possible products of outside failure primes at a fixed integer point by $B^{o(1)}$. That bound is used before enlarging to the enclosing box.

## Check the ranges in the preceding estimates

**Through $Q$.** The [earlier length replacement and signed estimate](LongProducts.md#step-5-recover-the-main-term-with-a-power-saving) apply with this $\eta$ and yield $12X/\pi^2$ with a power-saving error.

**From $Q$ to $D_*$ with small product outside $m$.** Split the differences at each tuple according to whether $\prod_{p\in T,\,p\nmid m}p\le B^\tau$. In this part apply [the calculation with the restricted product](DualCubicCount.md#remove-the-large-products-of-error-terms) after the length replacement. The following checks specify why it extends.

* The [exceptional primary set there](DualCubicCount.md#uniform-upper-bounds) has size $O(XB^{-\tau/96+o(1)})$. Use (3) on this set and the new irregular set. Charge $e>B^{20\tau}$ before summing the other tests as above. All these costs absorb $B^{6h+o(1)}$. For the remaining terms the comparison on periods through $B^{20\tau}$ and the short translations still hold. Thus the same large products of local error terms save a power.
* In [the four-variable term](DualCubicCount.md#the-four-variable-term), the additional periods are at most $B^{13\tau}$, and the sum of coefficient suprema apart from the direction terms is at most $B^{4\tau+5h+o(1)}$. Expand the direction weights as in [the primitive direction calculation](DualCubicFrequencies.md#recovering-the-primitive-direction-weight). At fixed tuple all the contributing direction products divide $m$, so their multiplicity and the sum of the absolute scalar factors cost $B^{o(1)}$. Sum (2) across all tuples and lattices, including the positive remainder majorants. With the additional $B^{2h}$ for the real weight, the error is
$$
\ll X B^{4\tau+7h+o(1)}
\left(B^{-100\tau}+B^{-0.001}+B^{-10}\right).
$$
This saves a power. No exceptional tuples are omitted from the primary average.
* The [primary estimate through $Q$ and the model calculation](DualCubicCount.md#finish-the-estimate) use only the fixed $Q$, or errors summable over all products. They leave the signed primary character sum for $g>Q$. Its [logarithmic saving](CentralProducts.md#result) still holds. The estimates discarding additional error factors there use absolute majorants over all relevant divisors of $m$. The central interval is unchanged. For the part above it the [second uniform estimate](CentralProductsUniform.md#uniform-bounds-on-the-two-sides-of-the-central-interval) holds on **every** interval inside $[B^2\exp((\log B)^{1/20}),\infty)$. Thus changing the upper endpoint to $D_*$ is allowed. The absolute model tail above $Q$ still costs $O(XQ^{-1/2})$.

**Product outside $m$ greater than $B^\tau$.** Use the [outside-prime difference argument](OutsideSquaresCount.md#reduce-to-failures-outside-the-determinant) and [short tangent estimate](TangentHeight.md#application-to-the-signed-count). Replace all the charges for irregular tuples and large $e$ by (3) and its large-$e$ variant. Tuples admitting an exact nonzero sextic zero in the enlarged box have size $O(XB^{-1/360+o(1)})$. Their cost by (3) also saves a power after the common $B^{6h+o(1)}$. The smaller outside primes and primes dividing $vabc$ still use the same periods and short translations.

For a remaining large outside prime $p$ use $dp\le D_*$. The constant terms in [the low-dimensional lattice partition](OutsideSquares.md#summing-the-lattices) now cost, with $\theta=\tau/10$,
$$
\ll B^{2\theta}D_*^2/N^3=B^{2\theta-0.998}.
$$
The other contributions are unchanged. The short differences are nonzero and do not lie on the exact sextic. The full-dimensional cost is $O(B^{-\tau})$ and the other short incidences cost $O(B^{-\theta+o(1)})$ before the common factor. Since $6h<\theta$, this part saves a power too. This completes (1).

## What remains

Finite inversion and the [cost of the cuts on genuine representations](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation) give the identity for the [symmetric order-three count](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions)
$$
\boxed{\displaystyle
R(X)=\frac{12X}{\pi^2}+
\sum_{\substack{T\subseteq\mathcal P\\q(T)>B^{2.501}}}\widetilde M_h(T)
+O\big(X(\log B)^{-1/12}\big).}
$$
A proof that this signed remainder is $o(X)$ would give the predicted second moment. The count still includes the effects of restoring the integer middle coefficients at full determinant support. Near $d=B^3$ a typical lattice index $d^2$ is comparable to the box volume $N^3$. A volume approximation for each lattice alone does not determine the count there.

The new frequency argument uses a strict gap between the exponents $1.645$ and $1.654$ in the [plane case](FrequencyNorm.md#the-box-in-each-lattice). The next issue for larger moduli is to count the planes when the two normal evaluations can be nonzero multiples of the reduced modulus. The general distribution requires additional information beyond this moment.

[Proof of the frequency estimate](FrequencyNorm.md) · [Lean identities](FrequencyNorm.lean) · [Exact arithmetic checks](FrequencyNormCheck.json)
