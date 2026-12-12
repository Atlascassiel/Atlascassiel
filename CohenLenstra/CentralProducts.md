# Removing the signed primary term from the order-three count

I subsequently handled the [outside-prime arithmetic tests](OutsideSquares.md) through $B^{7/3}$ using a [changed expansion](OutsideSquaresCount.md). Its remaining tail includes the integer middle-coefficient effects when all determinant primes are tested.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**I obtain a logarithmic saving for the whole remaining four-variable sum in the restricted count.** This removes one of the [three sums left by the lattice argument](DualCubicCount.md#the-remaining-signed-sum). Two remain. One involves additional primes outside the determinant. The other is beyond the lattice range. The second moment at 3 and the [full odd-prime distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) are open here.

The proof uses [uniform bounds outside a central interval](CentralProductsUniform.md) and a [sieve inside that interval](CentralProductsSieve.md). The modulus switch alone cannot shorten a product of size $B^2$. In the central interval I count by its complementary divisor and use the different behavior of the two prime classes modulo three.

The field count uses [Carlo Pagano's work with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). This is a written argument. The [Lean proof](CentralProducts.lean) verifies the weighted fourth-power inequality and the [finite tests](CentralProductsCheck.json) verify local mean formulas and the complementary enumeration in small boxes. Neither verifies the full asymptotic.

## Result

Use [the same definitions](DualCubicCount.md#the-part-of-the-count-covered-here) of $M_h$, $M_h^\circ$, $M_h^{\rm out}$, $L_h$ and the [four-variable sum $J_h$](DualCubicCount.md#the-four-variable-term). Choose
$$
C_0=3^{1000},\qquad A=10(C_0+1),\qquad
0<\eta<1/2,\quad \tau=\eta/10000,\quad h=\tau/(10^5A).
$$
Here $A$ is fixed. Its large value comes from the elementary short-divisor bound below. Set
$$
\ell=\log B,\quad Z=\ell^A,\quad X=B^4,\quad Q=B^{2-\eta},\quad D_*=B^{5/2-\eta}.
$$
The new estimate is
$$
\boxed{\displaystyle
\left|\sum_{Q<q(T)\le D_*} J_h(T)\right|
\ll X\ell^{-1/12}.
}
\tag{1}
$$
This is the absolute value of the **signed sum**. The earlier [lattice estimate](DualCubicCount.md) gives $M_h^\circ(T)=L_h(T)+J_h(T)$ up to errors summable with a power saving. In this part of the count the product of the primes of $T$ outside $m=abc-v^3$ is at most $B^\tau$, tested for each primary tuple $(v,a,b,c)$ separately.

## Weight bounds on the primary grid

Write $\Phi$ for the scaled real weight after the auxiliary triple has been integrated out. It is nonnegative, supported in a fixed box, bounded by $O(B^{2h})$ and has variation $O(B^{2h})$ along each coordinate line. Its integral is bounded. Its integral over $|m|/B^3\le u$ is $O(u^{1/9})$ by the [real boundary estimate](RankTwoMass.md#the-real-place), with $m$ evaluated on the primary grid or in the corresponding scaled real coordinates. We always exclude $vabc m=0$ on the original grid.

For any nonnegative periodic function $F$ in the four coordinates of period $R\le B^{1/10}$, summing one coordinate at a time gives
$$
\sum_{b_0} \Phi(b_0/B) F(b_0)
\le X\,\mathbb E F\left(\int\Phi+O(B^{2h}R/B)\right).
\tag{2}
$$
Here $b_0=(v,a,b,c)$ and $\mathbb E$ denotes complete mean. Indeed each class of the grid has scaled spacing $R/B$ and the one-dimensional Riemann error is at most the spacing times total variation. This upper bound also applies after imposing $|m|/B^3\le u$ on $\Phi$ with its restricted integral. Each line meets that extra condition in a bounded number of intervals.

In the sum defining $J_h$ fix all indices $\alpha$ away from the $U$ primes. Take $F_\alpha=\mathbb E_n|f_\alpha|$ in the notation of [the four-variable calculation](DualCubicCount.md#the-four-variable-term). Its period is at most $B^{13\tau}$. We use
$$
\sum_{g\mid m}|\Delta_g|\le3^{\omega(|m|)}
\ll \sum_{\substack{r\mid m,\ r\le B^{1/100}\\r\ {\rm squarefree}}} C_0^{\omega(r)}
\tag{3}
$$
with squarefree $g$ in the first sum. This is the [short-divisor bound](CentralProductsSieve.md#a-short-divisor-bound). Every $g$ determines at most one $T$ for a given choice of the other primes. In absolute upper bounds we can therefore use (3), even if additional restrictions couple $g$ to those primes.

Apply (2) with $F_\alpha$ and each $r\mid m$ indicator in (3). The products of periods fit the stated range. For primes of $r$ outside the period the cost in the complete mean is $1/p$. At primes in the period simply drop $p\mid m$ at cost at most a factor $1+C_0$ per active prime after summing $r$. We choose the period supported only on primes carrying a nontrivial condition. The factors outside it cost at most
$$
\prod_{p\le B^{1/100}}(1+C_0/p)\ll\ell^{C_0}.
$$
The complete means of the remaining factors multiply by the Chinese remainder theorem. We give the details of the sum over $\alpha$.

* At $p\le Z$ the choices are the constant, a failure of valuation-zero success, or a positive determinant valuation $j$ with its weight. The [local bounds](DeterminantSieve.md#local-estimates-used-in-the-proof) give total mean $O(1/p)$ for the nonconstant choices. Even including the factor $1+C_0$, the product of $1+O_{C_0}(1/p)$ over $p\le Z$ is $(\log Z)^{O_{C_0}(1)}=\ell^{o(1)}$.
* At $p>Z$ the nonconstant choices away from the $U$ primes are $V_p,H_{p,j}$, $j\ge2$. Their total absolute mean is $O(p^{-2})$ by [the local calculation](LongProductsResidues.md#the-shared-prime-and-higher-determinant-powers). Requiring at least one such choice costs $O_{C_0}(1/Z)$ after summing all these products.

The bounds remain valid when we enlarge the lists of choices in the product of means, after applying (2) to the original small periods. Thus **all terms with any additional $V$ or $H$ prime** in $J_h$ cost at most $X\ell^{C_0-A+o(1)}$. The remaining signed sum runs over $g=q(T)$ with $Q<g\le D_*$, all primes above $Z$. Its coefficient now depends only on the small-prime conditions. Because $g>Q$, the restriction in the definition of $J_h$ is automatic here.

## Reducing the small periods and the real boundary

Put
$$
E_0=\exp(\ell^{1/200}),\quad E=\exp(\ell^{1/100}),\quad
U=\exp(\ell^{1/20}).
$$
For the small-prime expansion let $d_s$ be the specified positive valuation product and $u_f$ the product of the failure primes. We can discard $d_s u_f>E_0$ in absolute estimates with error smaller than $X\ell^{-N}$ for every fixed $N$. Indeed insert $(d_s u_f/E_0)^t$ with $t=1/(10^7 A)$ in the preceding complete means. From the [degree-nine valuation bound](DeterminantSieve.md#local-estimates-used-in-the-proof), grouping exponents into blocks of length 108 gives
$$
\sum_{j\ge1}p^{tj}\mathbb E(\mathbf1_{\mathrm{ord}_p(m)=j} W_p)
\ll p^{-1+216t}.
$$
The weighted failure mean is $O(p^{-1+t})$. The product including the $1+C_0$ factors costs at most $\exp(O_A(\ell^{216At}))$ since $\sum_{n\le Z} n^{-1+216t}\ll_A Z^{216t}$. This and $\ell^{C_0}$ are absorbed by $E_0^{-t}$. The same proof applies to the exact positive product over the selected valuation primes when we discard the other small-prime success conditions for an upper bound.

We may also discard $|m|< B^3/E_0$ with the same logarithmic accuracy. Use (2) and (3) and the volume bound $O(E_0^{-1/9})$. These two restrictions can be imposed separately, after splitting into any subinterval of the $g$ range.

## The two outer ranges

For $Q<g<B^2/U$ or $B^2 U<g\le D_*$ use the truncated small-prime expansion with $d_s u_f\le E_0$. Its periods divide $d_s^8 u_f^4\le E_0^8<E$. The sum of its coefficient suprema is at most $E_0^{O(1)}$. Indeed $d_s,u_f$ specify the choices, the failures have absolute value at most one and the remaining weights at most $d_s^2$. The periods have no common primes with $g$.

Cut the real weight at $|m|/B^3\ge1/E_0$. Its supremum is now $O(E_0^2)$ directly from the factor $|m/B^3|^{-2}$ and the bounded auxiliary region. Its line variation is also $O(E_0^2)$. For the latter apply the [superlevel-set argument](LongProducts.md#step-2-expand-each-extra-prime-and-remove-large-products-of-error-terms) before integrating the auxiliary triple, with the new determinant cutoff. Smooth the cut weight in the scaled primary coordinates by convolution at width $1/E$. Its sum of absolute changes over the grid is $O(X E_0^2(E^{-1}+B^{-1}))$ by the [translation estimate](LongProducts.md#step-4-the-cubic-term-cancels). With the divisor multiplier (3) the error is still negligible. In fact $\sum_{m\ne0}9^{\omega(|m|)}\ll X\ell^{O(1)}$ over the primary box by the [divisor moment estimate](CentralProductsUniform.md#a-divisor-estimate-for-a-family-of-transforms). Use Cauchy–Schwarz and bound the squared change by the absolute change times $O(E_0^2)$.

Apply [the uniform outer bounds](CentralProductsUniform.md#uniform-bounds-on-the-two-sides-of-the-central-interval) after dividing out the suprema. The total is at most
$$
X E_0^{O(1)}\left(U^{-1/2}+E^{-1/(100000A)}\right)
$$
apart from the preceding negligible errors. This is $O_N(X\ell^{-N})$ for all fixed $N$. The sum over $g$ is signed in the upper range.

## The central interval and the actual complementary divisor

Here $B^2/U\le g\le B^2 U$. For large $B$ this lies in $(Q,D_*]$. Return to the small-prime sum **before** truncating $d_s u_f$ at $E_0$. Restore the exact product of small-prime success tests. The error has a power saving. Indeed the [order-$k$ positive remainder](LongProducts.md#step-3-average-the-auxiliary-triple-for-the-remaining-terms) has total complete mean $\le B^{-\tau/A+o(1)}$. At every $m\ne0$ use $3^{\omega(|m|)}=B^{o(1)}$, the real supremum $B^{2h}$ and complete-period comparison in the primary box. This costs at most $X B^{2h-\tau/A+o(1)}$.

Now $d_s$ is exactly the part of $|m|$ supported at $p\le Z$. After the real and valuation tail bounds just proved, assume $d_s\le E_0$ and $|m|\ge B^3/E_0$. For each such $d_s$ retain the exact small-prime success conditions until this identification is made. We can then bound the coefficient from above by the nonnegative mask
$$
P_{d_s}(b_0)=\prod_{p^j\parallel d_s}
\mathbb E_n\!\left(\mathbf1_{\mathrm{ord}_p(m)=j}W_p\right),
\qquad
\sum_{d_s\le E_0}\mathbb E P_{d_s}\le(\log Z)^{O(1)}.
$$
Here $d_s$ runs over integers supported on the small primes. At all the other small primes the exact terms are indicators bounded by one. The mean bound follows by multiplying the local means and using the positive valuation estimate from above. The period divides $d_s^8$.

We next discard primary tuples for which some $p>Z$ divides $m$ twice or divides both $m$ and $v$. For $p\le B^{1/100}$ the complete probability of either event is $O(1/p^2)$ by the [local calculation](LongProductsResidues.md#the-shared-prime-and-higher-determinant-powers). Apply (2) with $P_{d_s}$, the event and the divisor expansion (3). The period fits since $d_s^8 p^2 B^{1/100}\le B^{1/10}$ eventually. The extra active prime contributes at most a further $1+C_0$ in the complete bound. Thus the error is $O(X\ell^{C_0-A+o(1)})$. For larger primes, fixing $v$ and counting nonzero multiples of $p^2$ for $m$ costs $O(B^{4-1/100+o(1)})$ tuples in total. In the other case count $p\mid v$ and $p$ dividing one of $a,b,c$ for the same bound. The real weight, the number and size of masks and the divisor bound now cost $B^{o(1)}$ by the $E_0$ cuts.

For a term that remains put
$$
d=\frac{|m|}{d_s g}.
$$
It is squarefree, with primes above $Z$, and $(v,d)=1$. Also $B/U^3\le d\le B U^3$ for all sufficiently large $B$, since $|m|\le O(B^3)$ and $E_0^2=o(U)$. At fixed $b_0,d_s$ this determines $g$ uniquely. Every prime above $Z$ dividing $m$ occurs in exactly one of $d$ and $g$. In particular among primes $Z<p\le Y$, $p\nmid d$, the local absolute weight of the term is exactly $u_p$ of [the central sieve](CentralProductsSieve.md#precise-upper-bound). For the primes above $Y$ use $2^{\omega_{>Y}(m)}$.

To apply the step-weight version of that bound we need a grid majorant for the real factor up to a small total error. Let $\Phi_0$ be the real factor cut at $|m|/B^3\ge1/E_0$. Convolve at width $B^{-1/1000}$ in the four scaled coordinates. The total absolute change on the grid is $O(X E_0^2 B^{-1/1000})$ by line variation. This is negligible with the pointwise divisor and mask bounds $B^{o(1)}$ on the retained pairs. Replace the nonnegative smoothed factor on each cell of side $B^{-1/100}$ by its supremum there. The derivative bound $O(E_0^2 B^{1/1000})$ shows the resulting weight still has bounded integral. Its support stays away from $m=0$, since $m/B^3$ is Lipschitz on the fixed scaled box and $1/E_0$ exceeds the smoothing width and the cell diameter by a growing factor.

We may now enlarge the nonnegative sum to all the sieve pairs $(b_0,d)$ separately for each $P_{d_s}$. By [the central estimate](CentralProductsSieve.md) its total is
$$
\ll X\ell^{-1/10}\sum_{d_s\le E_0}\mathbb E P_{d_s}
\ll X\ell^{-1/10+o(1)}.
$$
Combining the three ranges gives (1).

## What remains for the field count

The [exact reconstruction](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions), the [signed count through $Q$](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation), and the [lattice calculation](DualCubicCount.md#the-remaining-signed-sum) now give
$$
\boxed{\begin{aligned}
R(X)=\frac{12}{\pi^2}X
&+\sum_{Q<q(T)\le D_*} M_h^{\rm out}(T)\\
&+\sum_{q(T)>D_*} M_h(T)
+O\big(X(\log B)^{-1/12}\big).
\end{aligned}}
$$

The first remaining sum covers tuples where the extra primes outside the determinant have product above $B^\tau$. They can affect the discriminant or the ideal and middle-coefficient conditions. The second covers all the original products above $B^{5/2-\eta}$. The estimate of the combined signed remainder by $o(X)$ is still missing. By the earlier reconstruction this would give the predicted second moment of $|\mathrm{Cl}(D)[3]|$ for imaginary quadratic fields. It would leave the other moments and the general Sylow law to address.

[Uniform estimates](CentralProductsUniform.md) · [Central sieve](CentralProductsSieve.md) · [Lean proof](CentralProducts.lean) · [Reproduction program](check-central-products.py) · [Exact results](CentralProductsCheck.json)
