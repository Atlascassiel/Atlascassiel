# Removing exact cubic zeros from the dual count at three

I next [bounded the contribution of small shifted divisors in all four projections](FourProjections.md#what-can-be-removed). The [remaining signed comparison](FourProjections.md#what-remains) now has a small extra divisibility test.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**The remaining comparison for the second moment can be written with all eight integer variables of size at most $O(B^{1+1/1000})$.** The equation is
$$
s(a x^3+b y^3+c z^3-3vxyz)=j(abc-v^3),\qquad j\ne0 .
$$
Here $B$ is the fourth root of the discriminant scale. The signed integer $s$ runs over a fixed finite set in the inner limit. Two of the eight integers, $b,c$, can be recovered from a [pair of divisors](#two-coefficients-from-one-divisor-pair). The weights are explicit and include signs.

The main estimate in this note removes the case $j=0$. A trivial bound from linearity in the four coefficients is too large at this scale. I use the areas of two-dimensional sections of an integer lattice. Small area forces [a second divisibility condition](#small-areas-are-rare) on the frequency vector. This gives a bound $O(B^{4-1/25})$ for the pairs in question. The [unresolved average](#the-remaining-signed-count) is on the nonzero levels. I have no estimate establishing its required cancellation.

This is a written argument awaiting independent review. [Eight Lean results](HesseFrequencies.lean) check the identities and divisibility steps. [Integer tests](#reproduce-the-checks) cover finite fields, Fourier inversion, lattice sections and the two enumerations of the divisor problem. The second moment 6 at three is only one statistic of the [full odd-prime Sylow law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture). Both remain open here.

I use [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), the [compact lattice comparison](CompactLattices.md) and the [regularity argument](HeckeDirections.md#why-the-actual-count-still-works). The dual count below is an alternative to the [finite comparison at the last primes](HeckeDirections.md#a-finite-comparison-for-the-moment).

## An estimate for exact zeros

Write $q=(v,a,b,c)$, $w=(x,y,z)$ and
$$
C_q(w)=a x^3+b y^3+c z^3-3vxyz .
$$
Use the maximum norm unless indicated otherwise. Fix $C>0$ and take
$$
\epsilon=1/1000,\qquad \lambda=1/20,\qquad R=B^{1+\epsilon}.
$$
Call $q$ regular if $C_q$ has no nonzero integral zero of norm at most $2B^{7/16}$. This is [regularity (1)](HeckeDirections.md#setup-and-the-modified-point-count) with $\eta=1/8$.

**Claim.** The number of pairs of integer vectors with
$$
\|q\|\le CB,\quad vabc\ne0,\quad q\ \text{regular},\quad
0<\|w\|\le R,\quad C_q(w)=0
$$
is $O_C(B^{4-1/25})$. No determinant or congruence conditions are needed here. The proof below has room for a further uniform factor $B^{o(1)}$ in the summand.

Write $w=h w_0$ with $h>0$ and $w_0$ primitive. Temporarily use $(x,y,z)$ for $w_0$. Permute coordinates and corresponding coefficients to arrange
$$
T=|x|\ge U=|y|\ge V=|z|,\qquad T>2B^{7/16}.
$$
Two zero coordinates are impossible. If $z=0$, coprimality gives $x^3\mid b$ from $a x^3+b y^3=0$, impossible for large $B$. Hence $V\ge1$. Each primitive vector has at most $R/T$ multiples to count.

### The lattice sections

The integer coefficient vectors solving $C_q(w_0)=0$ form a rank-three lattice $L$ in $\mathbb R^4$ with primitive normal
$$
(-3xyz,x^3,y^3,z^3).
$$
The Euclidean covolume of $L$ is the length of that normal, at least $T^3$. Indeed a vector pairing to one with the normal extends a basis of the kernel to an integer basis of the ambient lattice. Its perpendicular height above the kernel is the reciprocal of the normal length.

Let $E$ be the real span of **all** solutions in the box $\|q\|\le CB$, including ones with zero entries. Write $k=\dim E$ and $D$ for the Euclidean covolume of $L\cap E$ in $E$. We only count a frequency if the box contains a solution with $vabc\ne0$. Thus $1\le k\le3$. There are
$$
O_C(B^k/D)
\tag{1}
$$
solutions in the box. To prove this, take any $k$ independent vectors from the box. Their fundamental parallelepiped has diameter $O_C(B)$. In each coset of the sublattice they span, translates by the counted points have disjoint interiors and lie in a ball of radius $O_C(B)$ in $E$. Sum the volume bound over the cosets. The index cancels the ratio of covolumes.

For $k=1$ we have $D\ge1$. For $k=3$ use $D\ge T^3$. To handle $k=2$, take any basis $q=(v,a,b,c)$ and $q'=(v',a',b',c')$ of $L\cap E$. These basis vectors need not lie in the original box. Projection to the last three coordinates is injective on the real kernel since $xyz\ne0$. The cross product of the projected vectors is nonzero and has the form
$$
(bc'-cb',\,ca'-ac',\,ab'-ba')=(x S,y T_1,z U_1)
\tag{2}
$$
for integers $S,T_1,U_1$. Indeed modulo $x$ the equations give $b y^3+c z^3=b'y^3+c'z^3=0$. Thus $x$ divides both $y^3(bc'-cb')$ and $z^3(bc'-cb')$. Use $\gcd(x,y^3,z^3)=1$. This argument allows common factors between pairs of coordinates. Cycle the variables for the other two minors.

At least two components of (2) are nonzero. If only one were nonzero, the corresponding projected coordinate would vanish throughout $E$. This would exclude the required point with $abc\ne0$. Every minor has absolute value at most $D$ by the Euclidean area formula. In particular $D\ge U$. Eliminating the term in $x^3$ from the two equalities also gives
$$
T_1 z^2-U_1 y^2=3x(a'v-av').
\tag{3}
$$
See [minor_dvd and cross_equation](HesseFrequencies.lean).

**Example.** At $(x,y,z)=(5,4,1)$ two independent solutions are $(-7,-8,9,4)$ and $(-9,-9,9,9)$. Their projected cross product is $(45,36,9)$, so $(S,T_1,U_1)=(9,9,9)$. Both sides of (3) equal $-135$. The identities hold for any pair. The area bound above uses a basis.

### Small areas are rare

Use dyadic ranges of $T,U,V$, allowing constant factors at the edges. The number of primitive vectors is $O(TUV)$ per box. Including the multiples, the rank-three contribution in a box is
$$
\ll TUV(R/T) B^3/T^3\le RB^3/T .
$$
This saves a power since $T>2B^{7/16}$. For ranks one and two, when $V\le B^{1-\lambda}$, (1) gives the combined bound
$$
\ll RUV(B+B^2/U)\ll R^2 B V+R B^2 V
\ll B^{4+2\epsilon-\lambda}.
$$

It remains to consider $V>B^{1-\lambda}$. There are at most $O(R^3)$ vectors including multiples. Rank one with $D>B^\lambda$ or rank two with $D>B^{1+\lambda}$ costs $O(R^3 B^{1-\lambda})$ in total. For the smaller covolumes use the following two estimates.

* In rank one there is a nonzero coefficient vector of norm at most $B^\lambda$. Each of the $O(B^{4\lambda})$ possibilities gives a nonzero polynomial in three variables of degree at most three. It has $O(R^2)$ integer zeros in the box, by induction on the number of variables using a nonzero leading coefficient and the one-variable root bound. This argument already counts multiples. Each frequency costs at most $O_C(B)$ solutions by (1). The total is $O_C(B^{1+4\lambda}R^2)$.
* In rank two each of $T_1,U_1$ has absolute value at most $B^{2\lambda}$ and they cannot both be zero. For each such pair choose $y,z$ of size at most $R$. When $T_1 z^2-U_1 y^2\ne0$, equation (3) forces $x$ to be a signed divisor of that integer, giving $B^{o(1)}$ choices. When it is zero there are $O(R)$ pairs $y,z$ and $O(R)$ choices of $x$. This gives $O(B^{4\lambda+o(1)}R^2)$ primitive vectors. There are at most $B^{\epsilon+\lambda}$ multiples each, and (1) gives $O_C(B^{1+\lambda})$ solutions per frequency by $D\ge U$. The total is $O_C(B^{3+6\lambda+3\epsilon+o(1)})$.

The largest exponent before logarithms is at most $4+3\epsilon-\lambda=3.953$. The dyadic boxes cost $O((\log B)^3)$. This proves the claim, with the stated margin.

## A smooth version of the plane count

Use $X=B^4$, $N=B^2$ and the primary conditions and line choices of [the direction comparison](HeckeDirections.md#setup-and-the-modified-point-count), with $\eta=1/8$. Here $q=(v,a,b,c)$ is the primary tuple, $w$ is a frequency and $n$ is the auxiliary point. In particular
$$
m=abc-v^3,\quad d_s=\prod_{p\le H}p^{\nu_p(m)},\quad
r=|m|/d_s,\quad s=m/r=\pm d_s .
$$
Keep $L\ge2$, $0<u\le1$, $0<\delta<1$, $H\ge5$ fixed in the inner limit. Take $v>0$, $abc\ne0$, $\|q\|\le C_L B$, $\delta B^3\le|m|\le C_L B^3$ and $\nu_p(m)\le H$ at $p\le H$. Require $r$ squarefree and coprime to $v$, and $q$ regular as above. Then $r\asymp_{L,\delta,H} B^3$. At each $p\mid r$ use the set $A_p$ of lines $(1,l,k)$ with $al^3=b,\ ak^3=c,\ alk=v$. Write $\rho=\prod_{p\mid r}|A_p|$ and omit tuples with $\rho=0$.

Impose one additional cut for the divisor formula. For each pair $a_i,a_j$ of different positions in $(a,b,c)$ require
$$
\operatorname{rad}(|a_i a_j|)>B^{15/8},
\tag{4}
$$
where the radical is the product of distinct prime factors. This loses $o(B^4)$ primary weight even with the factor $\rho$. Indeed the number of pairs with $|a_i a_j|\le B^{31/16}$ is $O(B^{31/16+o(1)})$ by the divisor bound. For a larger product $n_0$ violating (4), $n_0/\operatorname{rad}(n_0)>B^{1/16}$. The integer $h=\prod p^{\lfloor\nu_p(n_0)/2\rfloor}$ satisfies $h^2\mid n_0$ and $h>B^{1/32}$. Counting products divisible by these squares costs at most $O_C(B^{2-1/32})$, before the divisor bound. Insert the other two coordinates and $\rho=B^{o(1)}$. The regularity exclusion has [the same negligible-weight property](DualCubicFrequencies.md#how-often-a-small-cubic-is-exactly-zero).

Take any nonnegative smooth $\psi$ supported on a compact subset of $(1,2)$, bounded by one. Let $P_\psi(X)$ denote the sum of numbers of planes in $\mathrm{Cl}(D)[3]$ for negative fundamental discriminants, with weight $\psi(-D/X)$. For $y_0=q/B$, use the [real formulas](RankTwoReconstruction.md#the-integer-test) at $(y_0,t)$, so $D$ and $Y_i$ below are scaled. Choose smooth functions with values in $[0,1]$.

* A lower cutoff is zero through $u/2$ and one from $u$ on.
* An upper cutoff is one through $L/2$ and zero from $L$ on.
* A box function is one on $\|t\|\le C_L$ and zero outside $\|t\|\le 2C_L$.

Use fixed smooth monotone transition profiles for the first two cutoffs. Define $f_{y_0}(t)$ as the box function times $\psi(-D)$ times the product, over the three rows, of the lower cutoff at $Y_i$ and the [radial weight $G$](RadialIdeals.md#positivity-and-the-tail) times the upper cutoff at $2Y_i/\sqrt{-D}$. Use zero off the defining range $-D>0,\ Y_i>0$. The support stays away from the singularities there. For fixed cutoffs all derivatives in $t$ are bounded uniformly in $y_0$ by the determinant lower bound and the formulas on compact sets.

With the [original small-prime indicator](CompactLattices.md#define-a-bounded-sum) $P_q$ of period $K=\prod_{p\le H}p^{4H+4}$, define
$$
S_\psi(B)=\sum_q\sum_{\text{actual choices}}\ \sum_{n\in\Lambda_r}
 f_{y_0}(n/N) P_q(n).
\tag{5}
$$
Here $\Lambda_r$ consists of the vectors reducing into each chosen line. Use **all** points on the lines, including the origins modulo individual primes. No dual cutoff occurs. If one integer coordinate vanishes, all coordinates vanish modulo $r$, since every line has unit entries. For large $B$ the support box is smaller than $r$ in each direction, and $f_{y_0}(0)=0$. Thus no coordinate-plane term was added.

Apply [the comparison (3) and the removal of sparse sets](HeckeDirections.md#why-the-actual-count-still-works). Allowing the origins changes nothing on fundamental discriminants by the content bound. The [conductor estimate](ConductorRays.md#sum-over-conductors) covers their full multiplicities elsewhere. Regularity excludes repeated classes. For planes with all four least norms at least $uN$, the lower cutoff and box function are one on relevant choices. The upper cutoff loses at most the radial tail beyond $L/2$. The small-norm planes, degeneracies and remaining determinant exceptions cost at most the earlier bounds, since $\psi\le1$. In particular
$$
\limsup_{L\to\infty}\limsup_{u\downarrow0}\limsup_{\delta\downarrow0}
\limsup_{H\to\infty}\limsup_{B\to\infty}
 B^{-4}|S_\psi(B)-192P_\psi(B^4)|=0 .
\tag{6}
$$

## Frequency formula including the markings

Let $\mathrm e(t)=\exp(2\pi i t)$ and use $\widehat f(\xi)=\int f(t)\mathrm e(-\xi\cdot t)\,dt$. Define
$$
\mathcal P_{q,r}(w)=K^{-3}\sum_{z_0\bmod K}
 P_q(z_0)\mathrm e(w\cdot r^{-1} z_0/K),\qquad
\nu_p(w)=\#\{\ell\in A_p:\ w\perp\ell\bmod p\}.
$$
The sum over $z_0$ is over three residue coordinates, and $r^{-1}$ is taken modulo $K$. Poisson summation gives
$$
\boxed{\displaystyle
S_\psi(B)=\sum_q\frac{N^3}{r^2}\sum_{w\in\mathbb Z^3}
 \widehat f_{y_0}\left(\frac{Nw}{Kr}\right)\mathcal P_{q,r}(w)
 \prod_{p\mid r}\nu_p(w).}
\tag{7}
$$
Indeed on a fixed lattice the coset with mark $z_0$ is $r z_1+K\Lambda_r$, where $z_1\equiv r^{-1}z_0\bmod K$. This follows from $r\mathbb Z^3\subseteq\Lambda_r$ and invertibility of $K$ at the primes of $r$. Its covolume is $K^3r^2$. The dual of $K\Lambda_r$ consists of $w/(Kr)$ with the perpendicularity conditions, and the translation gives the positive sign in $\mathcal P_{q,r}$. Sum first over marks and then over choices. The Fourier series converge absolutely.

The frequency $w=0$ contributes $\sum_q \rho (N^3/r^2)\overline P_q\int f_{y_0}$ with $\overline P_q=\mathcal P_{q,r}(0)$. Its normalized successive limit in the order of (6) is
$$
\frac{12}{\pi^2}\int_1^2\psi(h)\,dh .
\tag{8}
$$
Use the [original primary marginal](CompactLattices.md#the-primary-marginal) and the [local averages of (14)](CompactLattices.md#what-would-finish-this-moment). The two sparse cuts cost $o(B^4)$ at fixed cutoffs. There is no factor $\varphi(r)/r$, since the origins were kept. For the real integral, sending $\delta,u$ to zero removes the real lower cuts up to null sets. The [real change of variables](RankTwoMass.md#the-real-place) has constant density in $h=-D$ after integrating the three rows with the radial weight. Indeed the three row lengths scale as $\sqrt h/2$ and the angular volume is fixed. Equivalently the measure $|m(y_0)|^{-2}dy_0\,dt$ scales by $z^4$ under $(y_0,t)\mapsto(zy_0,z^2t)$, just as $h$ does, and the radial arguments are unchanged. The box bounds on the support with radial arguments at most $L$ follow from the same [real size estimates](RadialIdeals.md#why-the-exceptional-estimates-still-apply). As $L$ grows, the upper cutoffs are squeezed between the two radial truncations at $L/2$ and $L$, both giving the earlier full integral. This proves (8).

For $\|w\|>R=B^{1+\epsilon}$ the normalized sum is $O_A(B^{-A})$ for each fixed $A$. Indeed the scale $Kr/N$ is $O_{L,H}(B)$, the transforms decrease faster than every power uniformly at fixed cutoffs, $|\mathcal P_{q,r}|\le1$ and the line multiplier is at most $\rho=B^{o(1)}$. With decay exponent $M>3$, the sum of the tail bounds per primary tuple before the line multiplier is $O_M(B^3 B^{-\epsilon(M-3)})$. Choose $M$ after $A$.

## Count perpendicular lines without searching for roots

At each $p\mid r$, the multiplier in (7) is as follows.

| Condition modulo $p$ | $\nu_p(w)$ |
| --- | --- |
| $C_q(w)\ne0$ | $0$ |
| $w=0$ | $\# A_p$ |
| $C_q(w)=0$, $w\ne0$, gradient nonzero | $1$ |
| $w\ne0$, gradient zero, $p\equiv1\bmod3$ | $2$ |
| $w\ne0$, gradient zero, $p\equiv2\bmod3$ | $0$ |

The gradient is three times $(a x^2-vyz,b y^2-vxz,c z^2-vxy)$. Since $p>3$, its vanishing implies the cubic equation. For a proof choose one allowed line $(1,l,k)$ and use $(X,Y,Z)=(x,ly,kz)$. The cubic divided by $a$ becomes $X^3+Y^3+Z^3-3XYZ$. Over a splitting field it factors into the three forms $X+\zeta^iY+\zeta^{-i}Z$ for $i=0,1,2$, where $\zeta$ has order three. These three linear forms are independent since their determinant is nonzero for $p>3$. Thus a nonzero zero lies on exactly one or two of the planes, and two precisely when the gradient vanishes.

The planes defined over the base field correspond to $A_p$. If $p\equiv1\bmod3$ they all occur. If $p\equiv2\bmod3$ one is defined over the base field and the other two are interchanged by Frobenius. A base-field point lying on either of the latter must lie on both. A nonzero such point misses the first. This proves the table. If the initial set is empty its primary tuple has already been omitted.

For example take all four coefficients equal to one modulo $p$ and $w=(1,1,1)$. At 5 the lone candidate $(1,1,1)$ fails the perpendicularity condition. At 7 the two candidates $(1,2,4)$ and $(1,4,2)$ pass. The cubic vanishes in both examples. Keeping only its vanishing indicator would miscount both.

## Two coefficients from one divisor pair

The table implies $r\mid C_q(w)$ whenever the multiplier is nonzero. For $0<\|w\|\le R$, the [exact-zero estimate](#an-estimate-for-exact-zeros) removes $C_q(w)=0$ at a normalized cost $O(B^{-1/25})$, including the multiplier by its margin. Write
$$
j=C_q(w)/r\ne0,\qquad |j|\ll_{L,H,\delta}B^{1+3\epsilon}.
$$
The exponent here is initially $1+3\epsilon$. To put all eight variables below $O(B^{1+1/1000})$ as claimed at the start, **truncate the frequency sum at $R_0=B^{1+1/3000}$**. The argument after (8) works with $1/3000$ in place of $\epsilon$ by increasing the decay exponent. Since $R_0\le R$, the exact-zero estimate still applies. From now on $0<\|w\|\le R_0$ and $|j|\ll B^{1+1/1000}$.

Let
$$
D_x=jbc-sx^3,\quad D_y=jac-sy^3,\quad D_z=jab-sz^3.
$$
None can vanish on the retained set for large $B$. For example $D_z=0$ forces $z\ne0$ and $\operatorname{rad}(|ab|)\le |sz|$, contradicting (4) since $s$ is bounded at fixed $H$. This is where the extra primary cut is used.

The [shift identity](HesseFrequencies.lean) now gives
$$
\boxed{\displaystyle
D_zD_y= j^2 a v^3+s j a^2 x^3+s^2 y^3 z^3-3s j a vxyz =: R_* .}
\tag{9}
$$
For fixed $v,a,x,y,z,j,s$ this is an ordinary signed divisor problem with $R_*\ne0$. For each signed divisor $l$ of $R_*$ set
$$
b=\frac{l+s z^3}{ja},\qquad c=\frac{R_*/l+s y^3}{ja}.
\tag{10}
$$
Keep only integral values, the primary cuts and the correct signed part $m/r=s$. Equation (9) is equivalent to $j m=sC_q(w)$ by expansion and $ja\ne0$. Thus these tests suffice. Conversely each original tuple gives a unique $l=D_z$. Both signs are necessary.

### Only the shared primes need the second test

Put $M=ja$, $A=-s z^3$, $F=-s y^3$, and
$\Delta=jv^3+sax^3-3svxyz$. Then $R_*=AF+M\Delta$. Write $h=R_*/l$. Formula (10) requires $l\equiv A$ and $h\equiv F$ modulo $M$. On the first congruence set $b=(l-A)/M$. We have
$$
l(h-F)=M(\Delta-bF).
$$
The second congruence is automatic when $\gcd(l,M)=1$, as in [redundant](HesseFrequencies.lean). In general put $l_0=\prod_{p\mid M}p^{\nu_p(|l|)}$. The exact remaining test is
$$
l_0\mid\Delta-bF .
$$
Indeed $|l|/l_0$ already divides $\Delta-bF$ by coprimality. The two factors of $|l|$ are coprime, and the displayed identity makes $l\mid\Delta-bF$ equivalent to $M\mid h-F$. Using just $\gcd(l,M)$ in place of $l_0$ can omit higher powers. Thus a heuristic that charges two independent congruences modulo $M$ would lose the main dependence.

### Recognize a crossing from the three shifted integers

For $p\mid r$ on this equation, the gradient vanishes modulo $p$ if and only if $p$ divides all three of $D_x,D_y,D_z$. In that case $p\mid j$ is equivalent to $w=0\bmod p$.

Indeed if all three vanish modulo $p$, multiplication by $a,b,c$ respectively gives $a x^3=b y^3=c z^3$ there since $p\nmid s$. The common value is $vxyz$ by the cubic equation. A zero coordinate forces all zero. Otherwise divide by the respective coordinates to get the gradient conditions.

In the other direction, $w=0\bmod p$ gives $p^3\mid C_q(w)$ and $p^2\mid j$ since $r$ is squarefree. For a nonzero point with zero gradient every coordinate is a unit. Put $A=a x^3$, $F=b y^3$, $T=vxyz$. The [two polynomial identities](HesseFrequencies.lean) are
$$
\begin{aligned}
(xy)^3(ab C_q(w)-z^3 m)&=AF(A+F-3T)+T^3,\\
AF(A+F-3T)+T^3&=T(E^2+EG+G^2)+EG(E+G),
\end{aligned}
$$
where $E=A-T,\ G=F-T$. At the crossing $p$ divides both $E$ and $G$. Thus $p^2$ divides $ab C_q(w)-z^3 m=rD_z$. This gives $p\mid D_z$ and $p\nmid j$ because $z$ is a unit. Cycle the coordinates to finish.

## The remaining signed count

For each test $\psi$ above, sum over the bounded signed choices $s=\pm\prod_{p\le H}p^{e_p}$ with $0\le e_p\le H$, then over $v,a,x,y,z,j$ in the stated boxes with $v>0$, $ja\ne0$, $0<\|w\|\le R_0$. Use (9)–(10) and the indicated tests to recover $b,c$. For each surviving tuple sum
$$
\frac{N^3}{B^4 r^2}\,
\widehat f_{y_0}\left(\frac{Nw}{Kr}\right)
\mathcal P_{q,r}(w)\prod_{p\mid r}\nu_p(w).
\tag{11}
$$
Call the result $E_\psi(B;L,u,\delta,H)$. This is finite, and opposite frequencies with opposite $j$ give conjugate summands. In particular the total is real. The anticipated second moment 6 is equivalent, using the earlier written estimates, to
$$
\limsup_{L\to\infty}\limsup_{u\downarrow0}
\limsup_{\delta\downarrow0}\limsup_{H\to\infty}
\limsup_{B\to\infty}|E_\psi(B;L,u,\delta,H)|=0
\tag{12}
$$
for all these smooth tests. Equation (7), removal of the tail and exact zeros, and (6)–(8) give the equivalence with
$$
192 P_\psi(X)/X\longrightarrow (12/\pi^2)\int\psi .
$$
The order of limits matters. In particular the upper bound on $s$ and the congruence level stay fixed while $B$ grows.

To justify the use of smooth tests, a dyadic plane asymptotic $P(X)\sim c_0 X$ implies the cumulative asymptotic below $X$ by summing halved intervals with a geometric tail. This gives the smooth limits by ordinary approximation on compact intervals. Conversely, the smooth limits on $(1,2)$ also give the scaled limits on any $(u_0,2u_0)$ with $u_0>0$, by applying them at $u_0 X$. Approximate the indicator of $[1,2)$ from below by smooth functions inside $(1,2)$. Majorize the two missing edge intervals by smooth functions supported in small neighborhoods of 1 and 2 respectively, using the shifted windows $(3/4,3/2)$ and $(3/2,3)$. Their integrals can be arbitrarily small. Positivity gives the dyadic result with the same constant. Now use [the first-moment conversion](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions).

**What is missing.** The divisor bound alone gives $B^{o(1)}$ pairs per six inputs but still leaves too many inputs. The dependent divisibilities in (10) and the oscillating weights in (11) need an average estimate. Even ignoring both divisibilities would leave about $B^6$ choices before normalization at the natural scales. The goal is a signed error smaller than $B^4$ before normalization in the displayed limits.

## Reproduce the checks

Run **python -I -B check-hesse-frequencies.py** from this directory. The [program](check-hesse-frequencies.py) uses only standard-library integer arithmetic. [Exact output](HesseFrequenciesCheck.json) includes the examples.

* For the kernel test it takes primitive $1\le z\le y\le x\le18$ and coefficient vectors of height at most 9. Among 915 primitive vectors it finds 199 with a box solution having $vabc(abc-v^3)\ne0$. The spans of all box solutions at these vectors have ranks one, two and three in 63, 95 and 41 cases. It tests pairs from a basis of the span and the first 40 listed points, checking 77,034 cyclic equations. The asymptotic estimate still needs independent review.
* At $p=5,7,11,13,17,19,23,31$ it divides the form by the unit $a$, takes all unit $v,b$ in the normalized form, solves for $c$, and uses the origin plus one representative of every projective frequency. It compares the table with direct incidence in 1,407,848 cases, including all 936 forms with no root among the 2,260 normalized forms.
* At $r=35$, $K=2$, $q=(1,1,1,36)$ it checks the finite Fourier inversion behind (7) on 33 points with a two-residue mark. It uses all 343,000 frequencies modulo 70. Averaging the exponentials over units modulo 70 gives integer Ramanujan sums by the Chinese remainder theorem. Each unit permutes the frequencies without changing the incidence or the mark transform here, so the check is exact. Two points have multiplicity three.
* For $1\le v\le4$, $1\le|a|,|b|,|c|,|j|\le4$, $\|w\|\le3$ and $|s|\in\{1,2,3,6\}$, require $r=m/s>1$ integral, squarefree and coprime to $6v$. Direct enumeration checks $C_q(w)=jr$ and the crossing criterion at 12,096 prime instances. It finds 2,928 tuples with $D_yD_z=0$ before the asymptotic radical cut. They show why the nonvanishing proof is needed. The signed-divisor search independently recovers exactly the same 8,352 tuples with $D_yD_z\ne0$.
* During that search, before filtering the sizes of the recovered coefficients and $r$, 7,026,144 candidate divisors pass the first congruence. All 1,118,160 coprime cases pass the second. Of the remaining cases, 2,118,688 pass and 3,789,296 fail. The test on $l_0$ agrees throughout.

[Nine Lean results](HesseFrequencies.lean) · [Unposted Activity draft](HesseFrequenciesActivity.txt) · [Previous finite comparison](HeckeDirections.md)
