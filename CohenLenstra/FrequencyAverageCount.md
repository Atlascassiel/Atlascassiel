# The signed partial count through $B^{13/5-\varepsilon}$

I subsequently [used the three normal quotients to reach $B^{97/36-\varepsilon}$](SmallNormal.md) with the corresponding parameters.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**For each fixed $0<\varepsilon\le1/20$, I obtain the signed order-three main term through prime products of size $B^{13/5-\varepsilon}$.** This improves the [exponent $2.501$](FrequencyNormCount.md) by averaging the lattice counts over a variable arithmetic progression. The [new frequency proof](FrequencyAverage.md) supplies the saving in the previous argument.

The written estimates await independent review. The [five Lean identities](FrequencyAverage.lean) and [finite checks](FrequencyAverageCheck.json) verify parts of the algebra and calculation. The argument uses [Carlo Pagano's parametrization and estimates with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The second moment at 3 and the [full Sylow law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open here.

## Statement

Set
$$
X=B^4,\quad N=B^2,\quad A=10(3^{1000}+1),\quad Z=(\log B)^A,
$$
$$
\beta=\eta=\varepsilon/100,\quad \tau=\eta/10000,\quad
h=\tau/(10^5A),\quad Q=B^{2-\eta},\quad D_*=B^{13/5-\varepsilon}.
$$
Write $\mathcal P$ for the primes in $(Z,B^{20}]$ and $q(T)=\prod_{p\in T}p$. Keep the [expansion $\widetilde M_h$](OutsideSquaresCount.md#define-the-expansion), changing the parameters as above. For $T\subseteq\mathcal P$ we test primes through $Z$ and those in $T$. At each tuple $(v,a,b,c)$ with $m=abc-v^3\ne0$, use real lengths for the three middle coefficients while a prime of $m$ is untested. Use exact normalized integer counts when all those primes are tested. Write $\widetilde S_h(T)$ for the sum and put
$$
\widetilde M_h(T)=\sum_{U\subseteq T}(-1)^{|U|}\widetilde S_h(T\setminus U).
$$
Then
$$
\boxed{\displaystyle
\sum_{\substack{T\subseteq\mathcal P\\q(T)\le D_*}}\widetilde M_h(T)
=\frac{12X}{\pi^2}+O_\varepsilon\big(X(\log B)^{-1/12}\big).
}
\tag{1}
$$
For example $\varepsilon=1/100$ gives the cutoff $B^{2.59}$. All cuts use the corresponding fixed parameter. The proof does not take $\varepsilon$ to zero with $B$.

## Which zero subspaces occur?

The [new estimate (7)](FrequencyAverage.md#adding-zero-subspaces) allows imposing the zero subspace at a prime only when at least one allowed line is available there. This suffices for all the direction lattices in the weighted calculation. We use a slightly sharper local majorant to see this.

Write $n$ for the three auxiliary integers, $D=F(n)/m^4$ for the signed discriminant and $W_p$ for the [local weight](LongProductsResidues.md#separate-the-local-weight) after taking real lengths. Here the additional primes of a direction modulus exceed $Z$ and are greater than 3.

* Suppose $p\parallel m$. If $n=0\bmod p$, homogeneity of degree six gives $p^6\mid F(n)$. This forces $p^2\mid D$, so the core test fails. Every nonzero successful residue lies on one of the [allowed lines](DualCubicFrequencies.md#the-arithmetic-of-the-frequencies), including in the shared chart. Thus $W_p$ is at most the sum of $p^2$ times their full-line indicators, with the empty sum zero. In particular no independent origin term is needed when there are no lines.
* The centered factor $U_p$ is zero off $p\mid m,\ p\nmid v$. On that support it is $p^3/(p-1)$ times the indicator of the nonzero allowed directions, minus one. Writing each punctured line as a full line minus the origin introduces a zero subspace only with a corresponding line available. With no lines the factor is the constant $-1$.
* For $p\parallel m$ the other factor $V_p=W_p-1-U_p$ uses these same majorants. In the [refined estimate at a unit prime](DualCubicCount.md#remove-the-large-products-of-error-terms), the error on the origin can be dropped since both $W_p$ and the punctured-line weight vanish there. For $p^2\mid m$ one has $V_p=-1-U_p$. The higher-power terms and all primes through $Z$ use the previous small-weight cuts or periodic tests. They require no further direction primes.

So every imposed zero subspace used here meets the comparison hypothesis. The restriction is relevant even though the zero vector itself has zero real weight. An auxiliary triple may reduce to the origin at one prime without vanishing over the integers.

## The comparison to real and local means

For each resulting direction lattice $\Lambda$ of index $d^2 e$ set
$$
E_\Lambda=e^{-1}\#\{u\in d\Lambda^*:0<\|u\|_\infty\le d B^{\beta/2}/N\}.
$$
By [the new count](FrequencyAverage.md#adding-zero-subspaces), uniformly through $D_*$,
$$
\sum_{q_0,d,\Lambda}E_\Lambda\ll X B^{-\beta/2+o(1)}.
$$
Here $\beta/2=5000\tau$. The [previous comparison (2)](FrequencyNormCount.md#replace-the-old-frequency-bound) holds unchanged with this $E_\Lambda$. Indeed in the smoothing and period calculation the Fourier tail now starts with decay argument at least $B^{\beta/2-120\tau}$. This still gives arbitrarily high power savings. The following are the quantitative replacements for the previous whole-mass bounds.

1. For a family $\mathcal B$ of tuples the total normalized box mass is $O(B^{o(1)}(\#\mathcal B+XB^{-5000\tau}))$. This follows by summing the comparison at period one.
2. Tuples with $E_\Lambda>0$ for at least one lattice with $e\le B^{20\tau}$ number $O(XB^{-4980\tau+o(1)})$. At the remaining tuples and small $e$ the same short generators of size $O(NB^{-50\tau})$ exist by the translated smooth bump argument.
3. For $e>B^{20\tau}$ the normalized whole mass summed over all tuples and such lattices is $O(XB^{-20\tau+o(1)})$ by retaining $1/e$ in the main term. One must count possible outside products at the actual nonzero integer point before charging the entire box, as in [the previous proof](FrequencyNormCount.md#replace-the-old-frequency-bound).

## The signed sum

Follow [the preceding calculation](FrequencyNormCount.md#check-the-ranges-in-the-preceding-estimates). Here are the effects of the new parameters at each stage.

* The length version suffices through $D_*$ since full determinant support on either nonzero contribution requires $q(T)\ge B^{3-2h}>D_*$. Through $Q$ the [smaller-product argument](LongProducts.md#step-5-recover-the-main-term-with-a-power-saving) applies for this fixed $\eta$.
* For $Q<q(T)\le D_*$ and product of additional primes outside $m$ at most $B^\tau$, the [large-error products](DualCubicCount.md#remove-the-large-products-of-error-terms) use just the whole masses above, periodic comparisons through $B^{20\tau}$ and short translations. The exceptional primary estimate of size $O(XB^{-\tau/96+o(1)})$ and these masses absorb $B^{6h+o(1)}$. In the [four-variable comparison](DualCubicCount.md#the-four-variable-term) the error becomes
$$
\ll X B^{4\tau+7h+o(1)}
   (B^{-100\tau}+B^{-5000\tau}+B^{-10}).
$$
The primary Fourier bound below $Q$ saves a power since $226\tau<\eta$. The [signed primary bound](CentralProducts.md#result) uses the same central interval. Above it the [uniform bound](CentralProductsUniform.md#uniform-bounds-on-the-two-sides-of-the-central-interval) allows every upper endpoint. The terms dominated by absolute divisor sums and the convergent model tail use no upper endpoint restriction.
* For the larger product outside $m$, use [the short-tangent argument](TangentHeight.md#application-to-the-signed-count). The set admitting a nonzero short exact sextic zero has size $O(XB^{-1/360+o(1)})$ and can be discarded by the new mass bound. In the [partition of low-dimensional lattices](OutsideSquares.md#summing-the-lattices) the constant terms now cost, with $\theta=\tau/10$,
$$
\ll B^{2\theta} D_*^2/N^3=B^{2\theta-4/5-2\varepsilon}.
$$
All other terms use the same volume bounds, short differences, periods and translations as before. The saving $B^{-\theta+o(1)}$ absorbs $B^{6h}$.

This proves (1).

## Remaining sum

By [finite inversion](DeterminantSieve.lean), [the genuine-field cut estimate](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation) and [the symmetric representation count](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions),
$$
R(X)=\frac{12X}{\pi^2}+
\sum_{\substack{T\subseteq\mathcal P\\ q(T)>B^{13/5-\varepsilon}}}
\widetilde M_h(T)+O_\varepsilon\big(X(\log B)^{-1/12}\big).
$$
I still need $o(X)$ for this signed sum. The [plane term in the new estimate](FrequencyAverage.md#exponents-and-conclusion) reaches exponent four at the limiting cutoff. It bounds a nonzero normal quadratic by its size. The three simultaneous congruences in (4) may contain more information than this one size bound. At the full determinant there is also the question of recovering exact integer middle coefficients when the modulus is comparable to the interval length.

Even a proof of the predicted second moment by this approach would leave the general distribution unsettled.

[Frequency estimate](FrequencyAverage.md) · [Lean algebra](FrequencyAverage.lean) · [Exact output](FrequencyAverageCheck.json) · [Unposted Activity draft](FrequencyAverageActivity.txt)
