# Uniform bounds on the two sides of the central interval

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

This note proves the two estimates used [outside the central interval](CentralProducts.md). Put
$$
\ell=\log B,\qquad E=\exp(\ell^{1/100}),\qquad
U=\exp(\ell^{1/20}),\qquad Z=\ell^A,\qquad A\ge1\ \text{fixed}.
$$
For $b=(v,a_1,a_2,a_3)$ let $m=a_1a_2a_3-v^3$ and restrict to $v a_1a_2a_3m\ne0$. Let $f(b)$ be periodic modulo $K\le E$ and bounded by one. Let $V$ have fixed compact support in four real variables, with derivatives of order $j$ bounded by $O_j(E^j)$ including $j=0$. For squarefree $g$ coprime to $K$ with primes above $Z$, use the [centered weight](CubicSwitchAverage.md#estimate-and-scales) $\Delta_g$. Write
$$
S_g=\sum_b V(b/B) f(b)\Delta_g(b).
$$
Then
$$
\boxed{\displaystyle
\sum_{1<g\le B^2/U}|S_g|\ll B^4 U^{-1/2},\qquad
\left|\sum_{g\in I}S_g\right|\ll_A B^4 E^{-1/(100000A)}
}
\tag{1}
$$
for every interval $I\subseteq[B^2 U,\infty)$. In both sums $g$ runs over the specified squarefree products. The second estimate uses cancellation across moduli. Neither follows by substituting a varying exponent into a fixed-parameter bound.

## A divisor estimate for a family of transforms

For fixed real $C>0$ we use $\sum_{n\le X}\tau(n)^C\ll_C X(1+\log X)^{O_C(1)}$ with $\tau$ the divisor count. For integer $k\ge C$, $\tau(n)^k$ counts ordered $k$-tuples of divisors. At each prime assign each successive layer of its exponent to the subset of divisors containing that layer. This injects the tuples into ordered factorizations with $2^k$ slots. Summing all but one slot by harmonic sums gives the bound. The same estimate covers any fixed power of the number of prime-factor choices $c^{\omega(n)}$ and the number of Eisenstein integers of norm $n$, by unique factorization. We write $\ell^{O(1)}$ for a fixed power of $\ell$, allowing the exponent to change.

In a box of side $O(Y)$ with $B^{1/2}\le Y\le B^{O(1)}$, the sum of fixed powers of divisor counts of the nonzero quantities
$$
x_1,\ x_2,\ x_3,\ t,\ x_1x_2x_3,\quad t^3-cx_1x_2x_3
$$
is $O(Y^4\ell^{O(1)})$ for fixed nonzero integer $c$. Here and below omit zero arguments in divisor weights. For the last quantity use Cauchy–Schwarz over the nonzero spatial product at fixed $t$, with its factorization count on one side and the shifted divisor function on the other. Zero spatial products have only $O(Y^3)$ choices of the four entries and cost $Y^{o(1)}$ per tuple. Products of the weights follow by Hölder. In particular a proportion $P$ of the box has weighted cost at most $Y^4 P^{1/2}\ell^{O(1)}$. The same estimates apply with a pair product and two variables.

For squarefree $d$ with split primes let $D_d$ be any single oriented character of [the ordinary cubic](CubicSwitch.md#a-single-character-on-the-ordinary-cubic). We may also take $\Delta_d$. For a smooth function $J_d$ on scale $T\ge2$, normalized to have support in a box of side $O(T)$ and derivatives $O_j(T^{-j})$, uniformly in its center and in $d$, we have
$$
\sum_{R\le d<2R,\ d>1} c_0^{\omega(d)}
\left|\sum_{x\in\mathbb Z^4}J_d(x)D_d(x)\right|
\ll (R^2+R T^2)(1+\log(2RT))^{O(1)}
\quad(1\le R\le T^2).
\tag{2}
$$
Here $c_0$ is any fixed positive constant. For $\Delta_d$ use the same estimate with that weight, including zero on nonsplit moduli. It holds for the supremum over the indicated weights with fixed derivative constants and over orientations, because all bounds are uniform for each summand.

Indeed at each nonzero frequency $u=(t,x_1,x_2,x_3)$ the [finite transform bound](CubicResidueFourier.md#cancellation-for-squarefree-moduli) for the unnormalized transform is
$$
C^{\omega(d)} d \sum_{r\mid d} r\,\mathbf1_{r\mid L(u)},\qquad
L(u)=t^3+27x_1x_2x_3.
$$
The mean is zero. Bound the Poisson sum in dyadic frequency boxes of radius $H\ge1$, with coefficient $O_j(T^4 R^{-3}(1+HT/R)^{-j})$ times the divisor sum and a fixed prime-factor weight. For each nonzero $L(u)$, writing $d=rs$ and summing first over $s$ gives
$$
\sum_{d\asymp R} C_1^{\omega(d)}\sum_{r\mid d,\ r\mid L(u)}r
\ll R (1+\log(2R))^{O(1)}\tau(|L(u)|)^{O(1)} .
$$
The preceding divisor estimate, now with logarithms of $2H$, treats the whole frequency box. If $L(u)=0$, use $O(R^2(1+\log(2R))^{O(1)})$ instead. There are $O(H^2(1+\log(2H))^{O(1)})$ such frequencies. A zero spatial entry forces $t=0$, and otherwise we factor $-t^3/27$. Thus the two costs per box, up to logarithms and decay, are $T^4 H^4/R^2$ and $T^4 H^2/R$. Summing with $j$ sufficiently large proves (2), also when $R<T$ by retaining the decay from the first box.

## The lower range

Ignore the exclusion $m=0$ temporarily. For $g>1$ the weight already excludes vanishing primary coordinates. If $m=0$ with nonzero entries, fixing $v$ and factoring $v^3$ gives $B^{1+o(1)}$ tuples. Even summing their weights over $g\le B^2$ costs only $B^{3+o(1)}$. Split into classes modulo $K$ and use a smooth partition of unity on the scaled support, as in [the switching proof](CubicSwitchAverage.md#estimate-the-transformed-sum). There are $O(E^4)$ pieces of scale $T=B/(E K)$ per class. In each class invert $K$ modulo $g$ and translate, using common unit scaling of $\Delta_g$. Apply (2) and sum over dyadic $R\ll B^2/U$. The result is at most $B^4 E^{O(1)}\ell^{O(1)}/U$, which proves the first claim since $E^C=o(U^\epsilon)$ for every fixed $C,\epsilon>0$.

## The upper range with subpower cutoffs

We use the exact decomposition of [the large-modulus proof](CubicSwitchAverage.md#initial-restrictions-and-approximation), retaining its notation locally. Replace $B^\lambda$ everywhere in that proof by $E$, $B^\mu$ by $E^{100000}$ and the lower bound on $G$ by $B^2 U$. Its period $L$ is now $\le E^{28}$. The formulas through the dual identity $t^3-9sM=a'b'c'$ are exact apart from the listed truncations. Its fixed-parameter divisor and Fourier errors need the following replacements. We supply details because a pointwise $B^{o(1)}$ bound can exceed every power of $E$.

### Physical variables

At a fixed primary tuple with $m\ne0$ all choices of norm, generator and divisors in the truncated sums together have size bounded by a fixed power of $\tau(|m|)$. Thus the moment estimate applies.

* Cutting away primary coordinates below $B/E$, determinants below $B^3/E$ and smoothing the interval endpoints at width $G/E$ costs $O(B^4 E^{-1/2}\ell^{O(1)})$. For the determinant and endpoint restrictions count the possible nonzero $m$ first. Their proportions are $O(E^{-1})$ by the reciprocal sum in the endpoint strips. At fixed $v$ the extra factors including the number of factorizations of $v^3+m$ have bounded second moment up to powers of $\ell$, by Hölder and the one-dimensional divisor estimate.
* Use exponent $\gamma=1/(1000A)$ for the first Möbius cutoff. The reciprocal sum of supported divisors above $E$ is at most $E^{-\gamma+o(1)}$, since $\sum_{p\le Z}p^{-1+\gamma}\ll_A\ell^{1/1000}$ and $\omega(K)=o(\log E)$. Count possible $m$ as above. The square-divisor tail and the common-divisor tails have unweighted proportion $O(E^{-1+o(1)})$. For $d\mid v,ab$ the pair count is at most $O(B^2\tau(d)/d)$ by splitting $d$ between $a,b$. Apply the moment bound on the primary box. These errors cost at most $B^4 E^{-\gamma/2+o(1)}$.
* For the small part $u_0$ of $|ab|$, fix the first three divisor indices. The reciprocal tail above $E^{20}$, even with factor $\tau(u_0)$, is $O(E^{-9+o(1)})$. Tilt by $9/20$. Outside the fixed prime support the first nontrivial term is $O(p^{-11/10})$, and on the support the product costs $E^{o(1)}$. Split $u_0$ between $a,b$ as above. The moment estimate takes a square root of this saving before summing over at most $E^3$ indices, still giving $O(B^4 E^{-3/2+o(1)})$. For the fourth index use the common-divisor estimate already given.

In these estimates the constants implicit in $o(1)$ refer to exponents of $E$. The number of choices for the small factors and the weight normalization in (3) of that proof cost at most $E^{100}$ after averaging over the $L^4$ residues, by ordinary counting of integers up to a power of $E$.

### Fourier truncation

Use smooth cutoffs at the [bounds (4)](CubicSwitchAverage.md#apply-poisson-summation) with $B^{100\lambda}=E^{100}$. A tail bound obtained by counting every frequency in the full four-dimensional box would be too expensive here. Instead keep the support of the transform. In a shell enlarged by a factor $R=2^i$, $i\ge0$, a term outside the inner box has normalized Fourier decay $O_j((R E^{70})^{-j})$ by the derivative estimate in that proof. The number of terms including the sum over the two primary variables is at most
$$
B^4 E^{2000} R^{20}\,(1+\log(2BR))^{O(1)}.
$$
Indeed $M=NW\ll R^2 E^{200} B^4/G$, $|c'|\ll R^3 B E^{330}$ and $|t|\ll R B E^{100}$. For $t^3-a'b'c'\ne0$ use the divisor estimate in a box of side $O(R^3 B E^{400})$, since $M$ divides this difference and determines $s$. The proof of that estimate works with the logarithm of any enclosing box. For zero difference $s=0$. When $t\ne0$ factor $t^3$ and count $W$ by area, and when $t=0$ use the free pair $a',b'$ and the same area bound. This proves the displayed bound. Summing the shells with a sufficiently large **fixed** $j$ gives $O(B^4 E^{-2})$ including the common factor. All later Fourier estimates also require only fixed derivative orders.

### Dual exceptions

Use $Y=B E^{400}$ here. The cases with one of $s,t,c'$ zero in [the dual support argument](CubicSwitchAverage.md#read-the-dual-support-before-estimating-it) have a fixed power saving in $B$ except $s=t=0$. For this last case the free count is $O(B^4 E^{200}/U)$ by the area bound for $W$. Any extra multiplicities when restoring these cases come from divisors of $M$ and $a'b'$, whose sums cost powers of $\ell$ by the moment bound.

For $M<(B^4/G)E^{-100000}$ the number of possible $(W,t,s)$ in the nonzero case is $O(B^4 E^{-100000+200})$. To count the factorizations of $t^3-9sM\ne0$ use Cauchy–Schwarz. The sum of their squared counts is at most $O(Y^4\ell^{O(1)})$. Indeed expand one copy into $a',b',c'$. The second copy is bounded by a power of $\tau(|a'b'c'|)$. The multiplicity of $W,s$ is bounded by a power of $\tau(|t^3-a'b'c'|)$. Apply the moment estimate. This gives a saving greater than $E^{40000}$ relative to $B^4$ before the common factor.

For $D>E^{300000}$ the reciprocal tails at $E^{100000}$ of the supported part and the part with exponents at least two are at most $E^{-45000+o(1)}$, using the tilt $9/20$. Count possible nonzero $t^3-a'b'c'$ first and apply Cauchy–Schwarz as on the physical side. For the common-prime part and the final omitted square divisors $e>E^{100000}$ of $a'b'$ in the Möbius expansion (that is, $e^2\mid a'b'$), use the same pair and common-divisor counts. These estimates each save at least $E^{20000}$ relative to $Y^4$, sufficient even with the common factor.

### Sum the remaining frequencies by their norm

The [dual character decomposition](CubicSwitchAverage.md#return-the-character-to-the-smaller-norm) is unchanged. It has $M=dD$, $d>1$ squarefree and split, $D\le E^{300000}$, and
$$
d\ll B^2 E^{200}/U.
$$
For fixed $d,D$ there are at most $6\tau(D)2^{\omega(d)}$ choices of $W$. The small period after the last squarefree expansion is $\le E^{2000000}$ and coprime to $d$ on nonzero terms. The smooth weights in the transformed sum have the [same derivative bounds](CubicSwitchAverage.md#estimate-the-transformed-sum) with $B^{10\mu}=E^{1000000}$. Separate the small periods into individual classes and partition into boxes of common scale $T=B E^{-4000000}$. After scaling each box to unit size the derivatives are uniformly bounded. In particular $d<T^2$ for sufficiently large $B$.

For each $d$ the number of choices of $D,e$, periods, classes, boxes, normalizing weights and other small data costs $E^{O(1)}2^{\omega(d)}$ by the bounds just given. The factor $E^{O(1)}$ here has an absolute fixed exponent. Take the supremum over centers and orientations inside each modulus estimate in (2), then sum in dyadic ranges up to $B^2 E^{200}/U$ times the fixed box constant. This gives $O(B^4 E^{O(1)}\ell^{O(1)}/U)$. This use of (2) replaces the individual $T^\epsilon$ loss in the fixed-parameter proof. Summing also over $O(\ell)$ original intervals proves the second part of (1).

[Central interval](CentralProductsSieve.md) · [Combined estimate](CentralProducts.md) · [Finite transform](CubicSwitch.md)
