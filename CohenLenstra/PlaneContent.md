# Removing large common divisors from the signed count

I next [summed all positive multiples of each primitive direction](RayProjection.md), retaining the real transform and the line conditions.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**It is enough to study frequencies with bounded common divisor, even at primes dividing the line modulus.** The [previous division argument](TightLattice.md#small-sets-of-patterns-and-common-divisors) needed coprimality. A perpendicular plane keeps track of the primes where division would lose a condition.

**Correction to [the original note](PlaneContentActivity.txt).** In the summation I use $\operatorname{rad}(f)^{3/4}$, counting each prime of the conductor once. The original full weight $f^{3/4}$ does not give the claimed convergent majorant. [Activity #2469217](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2468883) records [two valid repairs](#why-the-conductor-weight-matters). The final estimate is unchanged.

This is a written argument for independent review. It uses the [lattice estimates](TightLattice.md), including the linear second moment bounds for both signs in Carlo Pagano, Part II, with Cogentic and Aletheia 2, [Theorem 1.1 and Corollary 1.2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=2). [Three Lean lemmas](PlaneContent.lean) prove the divisibility steps. [Activity #2468883](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2467465) records the result. The signed limit and the [full conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) are open.

## The estimate

Use the [same patterns](TightLattice.md#two-bounds-on-the-same-family), maximum norm and fixed cutoffs. Thus $Q=(v,a,b,c)$ is regular with $vabc\ne0$, $m=abc-v^3$, and $r\asymp B^3$ is a squarefree product of simple primes of $m$ above 3, coprime to $v$. The ratio $s=|m|/r$ stays bounded. Each pattern chooses one allowed line at each prime of $r$. By the Chinese remainder theorem combine the generators into $(1,l,t)$ modulo $r$ and write
$$
 \Lambda=\{(x,y,z)\in\mathbb Z^3:y\equiv lx,\ z\equiv tx\pmod r\}.
$$
A frequency $w\in\mathbb Z^3$ is allowed for this pattern when $w\cdot(1,l,t)\equiv0\bmod r$, or equivalently $w/r\in\Lambda^*$. Write $\operatorname{cont}(w)$ for the positive gcd of the three coordinates of a nonzero vector.

For fixed $R\ge1$ and $Y\ge1$ I get
$$
 \boxed{\frac{1}{B^4}\sum_{\rm patterns}
 \#\{0<\|w\|\le RB:w/r\in\Lambda^*,\ \operatorname{cont}(w)>Y\}
 \ll_R Y^{-1/2}+B^{-1/60}+YB^{-1/20}.}
 \tag{1}
$$
In particular the choice $Y=B^{1/30}$ costs $O_R(B^{-1/60})$. For a fixed finite set of possible common divisors, take $B\to\infty$ first and then increase $Y$. Each extra factor in [the shorter period sum (6)](ShortPeriods.md#the-new-period) is bounded on the range after expanding the line choices, with a bounded number of outer indices at fixed cutoffs. Thus (1) applies also to its absolute weights and to both terms of the [quotient decomposition](QuotientBias.md#what-to-estimate-next).

## The missing factor

Write $w=q u$ with $q=\operatorname{cont}(w)>0$ and $u$ primitive. Put
$$
 L=u_1+l u_2+t u_3,\qquad b_0=\gcd(L,r),\qquad a_0=r/b_0 .
$$
Here $a_0,b_0$ denote two factors of $r$ local to this argument. Squarefreeness gives $(a_0,L)=1$. Thus
$$
 r\mid qL \quad\Longleftrightarrow\quad a_0\mid q .
$$
This is **multiple** in Lean. Each allowed vector on the ray has the unique form $w=k a_0 u$, $k\ge1$. Division by $k$ preserves membership. Division by $a_0$ need not preserve it.

If $n=(x,y,z)\in\Lambda$ is perpendicular to $u$, then
$$
 0=u\cdot n\equiv Lx\pmod r.
$$
Consequently $a_0$ divides $x$ and hence all three coordinates by the line congruences. This is **plane** in Lean.

Use the [scaled discriminant](TightLattice.md#from-a-point-to-three-generators) of $n$. Write $m=a_0m'$ with $\gcd(a_0,m')=1$. The vector $(6s)^2n$ is still divisible by $a_0$. The integer numerator of its discriminant is homogeneous of degree six in this vector. For some integer $F'$ we therefore have
$$
 (a_0m')^4 D=a_0^6 F',\qquad a_0^2\mid D.
 \tag{2}
$$
Cancel $a_0^4$ and use coprimality, as in **square** in Lean. If $D=f^2D_0\ne0$ with $D_0$ fundamental or 1, then $a_0\mid f$ since all primes of $a_0$ are odd and have exponent at most one in $D_0$. This is the extra arithmetic restriction on the physical points.

### Example at modulus 55

Take $Q=(1,2,4,7)$ and $r=m=55$. Here $(1,18,26)$ is an allowed generator. For $u=(1,-3,-2)$,
$$
 L=-105,\qquad b_0=5,\quad a_0=11,\quad w=11u=(11,-33,-22).
$$
Indeed $-105$ is divisible by 5 and not by 11. The point $n=(-33,11,-33)$ is on the specified line modulo 55 and satisfies $u\cdot n=-33-33+66=0$. Its coordinates are divisible by 11. Already before scaling its discriminant is $84337=11^2\cdot697$. The example checks the local arithmetic without imposing the asymptotic regularity cut.

## From a frequency to a short point

Fix a pattern. For $H>0$, $A\ge0$ let $W(H,A)$ count all nonzero allowed frequencies with $\|w\|\le H$ and $a_0>A$, including nonprimitive multiples. Put
$$
 P(H,A)=\#\{n\in\Lambda:0<\|n\|\le2\sqrt{rH},\ \gcd(r,n_1,n_2,n_3)>A\}.
$$
I claim the pointwise estimate
$$
 \boxed{ W(H,A)\le128\max(1,64H^3/r)\,P(H,A). }
 \tag{3}
$$
It suffices to consider $W(H,A)>0$. Choose one qualifying $w=k a_0 u$. Only this one direction is needed.

**The plane has a short nonzero point.** In the lattice coordinates $(X,Y,Z)$ given by $n=(X,lX+rY,tX+rZ)$, the functional $n\mapsto u\cdot n$ has coefficients $(L,ru_2,ru_3)$ with gcd $b_0$, since $\gcd(L,u_2,u_3)=1$. Thus its image is $b_0\mathbb Z$. Adjacent parallel planes have Euclidean spacing $b_0/|u|_2$. A basis of the kernel together with one vector mapping to $b_0$ forms a basis of $\Lambda$. Divide the cell volume $r^2$ by the spacing to get the area of a cell in the kernel,
$$
 r a_0 |u|_2 \le \sqrt{3}\,rH .
$$
A square in that plane of side $\sqrt{2rH}$ has larger area. By integrating its translates over a fundamental cell it contains two distinct points equal modulo the kernel lattice. Their difference has Euclidean length at most $2\sqrt{rH}$ and is divisible by $a_0$. In particular $P(H,A)\ge1$.

**All sufficiently short points work for this direction.** Set $T=\min(2\sqrt{rH},r/(4H))$. For $n\in\Lambda$ with $\|n\|\le T$, the integer $w\cdot n$ is a multiple of $r$ and has absolute value at most $3HT\le3r/4$. Thus it vanishes. Every nonzero such point is counted in $P(H,A)$.

Apply the [tent comparison (7)](TightLattice.md#passing-to-the-dual-lattice) directly to $\Lambda$ with determinant $r^2$ and dual radius $H/r$. It is valid because $TH/r\le1/4$. This gives
$$
 W(H,A)\le N(\Lambda^*,H/r)
 \le256\frac{rH}{T^2}(1+N(\Lambda,T))
 \le512\frac{rH}{T^2}P(H,A).
$$
Substitution of $T$ proves (3). The point that absorbs the origin need not lie in the smaller cube of radius $T$.

## Summing the factors

Write $H=RB/k$ for an integer $k\ge1$. We have $H^3/r\ll_R1$ and $2\sqrt{rH}/B^2\ll_R k^{-1/2}$. For $A\ge1$ I obtain
$$
 \frac1{B^4}\sum_{\rm patterns} P(RB/k,A)
 \ll_R k^{-3/2} A^{-3/4}+B^{-1/20}.
 \tag{4}
$$

Indeed put $d_0=\gcd(r,n_1,n_2,n_3)$ for any point counted by $P$. The argument of (2) applies to $d_0$ in place of $a_0$, so $d_0\mid f$ if $D\ne0$. In fact $d_0\mid\operatorname{rad}(f)$ since $d_0$ divides the squarefree number $r$. Here $\operatorname{rad}(f)$ is the product of the distinct primes of $f$. In the case $D Y_1Y_2Y_3\ne0$, sum [the conductor bound (6)](TightLattice.md#the-saving-from-the-real-or-complex-embeddings) with extra weight $\operatorname{rad}(f)^{3/4}$. The same partial summation over $D_0$ applies. The local sum beyond 1 in the resulting product is
$$
 \sum_{j\ge1} C_1(j+1)^3p^{3\lfloor j/3\rfloor-2j+3/4}
 \ll p^{-5/4}.
$$
Indeed the exponent is at most $-5/4-(j-1)/2$ by **prime_once** in [Lean](LatticeLemmas.lean), so the product converges. Divide by $A^{3/4}$ on the selected points. The normalized radius contributes $O_R(k^{-3/2})$ by the cube in the first bound of [the lattice estimates](TightLattice.md#two-bounds-on-the-same-family).
The [exceptional points](TightLattice.md#exceptional-points) cost $O_R(B^{-1/20})$ after normalization without the weight. This bound is uniform for any radius below the fixed upper limit. That proves (4).

### Why the conductor weight matters

I originally wrote $f^{3/4}$ in [Activity #2468883](PlaneContentActivity.txt). That would put an exponent $-3/4$ at $j=3$ in this majorant. The sum of those terms over primes diverges. The [correction](RadicalWeightActivity.txt) uses $\operatorname{rad}(f)^{3/4}$ because $d_0$ is squarefree. At $j=3$ the corrected exponent is $-9/4$.

There is an independent repair. With the full weight $f^{3/5}$ the exponent is
$$
 3\lfloor j/3\rfloor-7j/5\le -6/5-2\max(j-3,0)/5
$$
by **full_power** in [Lean](LatticeLemmas.lean). This gives a convergent product and replaces $A^{-3/4}$ in (4) by $A^{-3/5}$. The sum over $k\le Y$ below would then involve $Y^{-3/5}\sum_{k\le Y} k^{-9/10}\ll Y^{-1/2}$, the same final rate.

### Splitting at the multiplier

For frequencies with $q=k a_0>Y$ and $1\le k\le Y$, divide by $k$. For each fixed $k$ this map is injective and the resulting vector has the same $a_0$. It is counted by $W(RB/k,Y/k)$. Apply (3) and (4). Summing gives
$$
 \ll_R Y^{-3/4}\sum_{k\le Y} k^{-3/4} +YB^{-1/20}
 \ll_R Y^{-1/2}+YB^{-1/20}.
$$

For $k>Y$ the pattern admits the nonzero dual vector $B^2 a_0 u/r$ of $\Gamma=B^{-2}\Lambda$, with norm $\ll_R 1/Y$. By [the dual estimate (1)](TightLattice.md#two-bounds-on-the-same-family), at most $O_R(B^4(Y^{-3/2}+B^{-1/20}))$ patterns qualify. For bounded $Y$ use the total pattern bound. Apply [the small-set estimate (9)](TightLattice.md#small-sets-of-patterns-and-common-divisors) to all the frequencies in these patterns within the fixed radius. That estimate also holds for the unweighted count here. Its proof uses only a bounded multiple of $M(\Gamma^*,1)$ per pattern, and a fixed larger cube has the same bound by covering. The result is $O_R(Y^{-1/2}+B^{-1/60})$, completing (1).

## What remains on a primitive direction

Fix $0<h\le1\le R$, an integer $Y\ge1$ and the other cutoffs. By [the two frequency tails](TightLattice.md#consequences-for-the-signed-sum) and (1), it now suffices to analyze
$$
 1\le q\le Y,\qquad \gcd(u_1,u_2,u_3)=1,\qquad
 hB/q\le\|u\|\le RB/q,\qquad w=q u .
$$
In the notation of [the shorter period sum](ShortPeriods.md#the-new-period), write $\rho_p$ for the number of allowed lines at $p\mid r$ and $\nu_p(u)$ for the number perpendicular to $u$. For fixed $q$, let $e=\gcd(q,r)$. The exact line multiplier becomes
$$
 \prod_{p\mid e}\rho_p\prod_{p\mid r/e}\nu_p(u).
$$
For the first product $w$ is zero modulo $p$. For the second $q$ is invertible there. On its support $r/e$ divides $C_Q(u)$ by [the cubic test](HesseFrequencies.md#count-perpendicular-lines-without-searching-for-roots). In the case $k=d=1$ of that period sum, $r=|m|$. Thus
$$
 J=\frac{C_Q(u)}{m/e}\in\mathbb Z,\qquad
 \frac{C_Q(w)}m=\frac{q^3}{e}J .
$$
Here $k$ in $k=d=1$ is the index of the period sum, independent of the ray multiplier used to prove (1).

This shows exactly where to evaluate the [quotient bias](QuotientBias.md#what-to-estimate-next). The transforms at 2 and 3 must still be evaluated at $q u$. For instance when $12\mid q$, both use their zero-frequency values, even if $u$ is primitive. A cancellation estimate has to allow interaction between the different values of $q$. One sufficient route is to control the difference of the truncated signed sum from zero by a bound vanishing as the ranges grow in the required order. Absolute bounds alone do not do this. For fixed original cutoffs take $B\to\infty$, then $Y\to\infty$ at fixed $h,R$, then remove the annulus limits before the original cutoffs.

## Checks and reuse

[Three divisibility lemmas](PlaneContent.lean) · [All 13 lattice lemmas with note references](LatticeLemmas.lean) · [Exact test](check-plane-content.py) · [Output](PlaneContentCheck.json)

Run `python -I -B check-plane-content.py` in this directory with assertions enabled. It uses the standard library and imports arithmetic from [the previous test](check-tight-lattice.py). The program constructs a kernel basis by Bézout's identity, checks that the cross product is $\pm r a_0 u$, reduces the basis by integer operations and checks both discriminants. A separate enumeration verifies the radius and counting bounds by integer comparisons.

| Test | Exact count |
|---|---:|
| Patterns and primitive directions tested with multiplicity | 180 and 52,200 |
| Multipliers checked | 3,184,200 |
| Directions with $1<a_0<r$ | 660 |
| Plane basis vectors and nonzero discriminants | 104,400 and 104,137 |
| Lattices in the separate transfer test | 198 |
| Frequency witnesses, including 3,552 with $a_0>1$ | 354,188 |
| Comparisons in (3), including 345 nonempty with $A>0$ | 9,702 |

The [combined lattice file](LatticeLemmas.lean) preserves the declarations from [#2467465](TightLatticeActivity.txt), [#2468883](PlaneContentActivity.txt) and [#2469217](RadicalWeightActivity.txt). It complements [35 earlier declarations](ActivityLemmas.md). I checked the lattice file under Lean 4.33.1 with the original import at formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The declaration checks and sample counts are distinct from the written proof of (1). No registered proof or ledger credit is claimed for these notes.
