# Removing small shifted divisors in all four projections

I next [reduced the comparison to a single prescribed line at one prime](OneDirection.md#one-prime-per-tuple) and [bounded the second moment over all lines](OneDirection.md#the-second-moment-over-all-lines).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**In the signed sum at 3, I can restrict all eight variables and all three shifted divisors to within any fixed small power of their natural sizes.** The discarded terms have a power saving even in absolute value. This also makes the [extra divisibility test](HesseFrequencies.md#only-the-shared-primes-need-the-second-test) small, including its full prime powers. The remaining signed average is open.

This is a written estimate awaiting independent review. [Nine Lean lemmas](FourProjections.lean) verify identities and numerical inequalities used in the argument. [Finite checks](#reproduce-the-checks) include all four projections, tangent sections and two different ways the three shifted divisors can vanish. I use the earlier work based on [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The predicted second moment at 3 is only one statistic of the [odd-prime Sylow conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

## What can be removed

Use all conditions and weights of [the signed sum (11)](HesseFrequencies.md#the-remaining-signed-count). Write $B=X^{1/4}$ for the fourth root of the discriminant scale. Keep $L,u,\delta,H$ and the test function fixed while $B$ grows. We have
$$
m=abc-v^3,\qquad j m=s(a x^3+b y^3+c z^3-3vxyz),\qquad sjmabcv\ne0 .
$$
Here $s$ lies in a fixed finite set. Use the three shifts
$$
D_x=jbc-sx^3,\qquad D_y=jac-sy^3,\qquad D_z=jab-sz^3 .
$$
All are nonzero by [the primary cut (4)](HesseFrequencies.md#two-coefficients-from-one-divisor-pair). Write $\operatorname{rad}(n)$ for the product of the distinct primes dividing a positive integer $n$.

**Claim.** Fix $0<\eta\le1/100$. In (11) we may retain just the terms satisfying all of the following, at a cost $O(B^{-c_\eta})$ in the sum of the absolute values discarded, for some $c_\eta>0$.

* Each of $|a|,|b|,|c|,v,|x|,|y|,|z|,|j|$ is between $B^{1-\eta}$ and $B^{1+\eta}$.
* Each of $|D_x|,|D_y|,|D_z|$ is between $B^{3-\eta}$ and $B^{3+\eta}$.
* Each of
$$
|abcvm|,\quad |jbcxD_x|,\quad |jacyD_y|,\quad |jabzD_z|
\tag{1}
$$
has radical at least $B^{7-\eta}$ and ratio to its radical at most $B^\eta$.

In particular take $l=D_z$, $M=ja$. The extra modulus $l_0=\prod_{p\mid M}p^{\nu_p(|l|)}$ divides $|jabzD_z|/\operatorname{rad}(|jabzD_z|)$, since each prime it uses occurs once more in $M$. Thus $l_0\le B^\eta$. Both the divisor and its partner are large. All three choices of which coordinate to use are allowed, with the original weights. This bound does not make $l_0$ equal to one.

## A symmetric equation

Scale once, using
$$
A=(sa,sb,sc,j),\qquad W=(sx,sy,sz,sv).
$$
The equation becomes
$$
\prod_{i=1}^4 A_i+3\prod_{i=1}^4 W_i=\sum_{i=1}^4 A_i W_i^3 .
\tag{2}
$$
For each $i$ call the other three coefficients, together with $W_i$, the **list** at position $i$. Put
$$
P_i=\prod_{k\ne i} A_k-W_i^3 .
$$
The moduli in order are $s^2D_x,s^2D_y,s^2D_z,s^3m$. At any position use temporary letters $(a,b,c,v)$ for its list, $d=A_i$ for the omitted coefficient, and $(x,y,z)$ for the other three entries of $W$, ordered like the coefficients. Thus (2) reads
$$
P d=G(w),\qquad P=abc-v^3,\quad G(w)=a x^3+b y^3+c z^3-3vxyz .
\tag{3}
$$
All norms below are maximum norms. In the counting argument require $A_1 A_2 A_3 A_4\ne0$. Allow zeros in $W$.

Two bounds suffice. In both, all coordinates are integers of absolute value at most $T$. The notation $T^{o(1)}$ allows any arbitrarily small fixed positive power, with the constant depending on that power and on the fixed exponents. Use $0<\lambda\le10^{-4}$.

**Large modulus.** Assume that the cubic for list 4 has no nonzero integer zero of norm at most $T^{1/3}$ and that no ratio of two of $A_1,A_2,A_3$ is a rational cube. Fix a position $i$ and any set of at most $T^{4-60\lambda}$ lists there. Count solutions with such a list,
$$
|P|\ge T^{3-\lambda},\qquad
\min(g,h)\le T^\lambda,\qquad
g=\gcd(a,b,c),\quad h=\gcd(|P|,9|v|^{25}).
$$
The count is
$$
\ll T^{4-\lambda+o(1)} .
\tag{4}
$$

**Small modulus.** At a fixed position suppose
$$
0<|P|\le T^{3-\lambda},\quad
|a|,|b|\ge T^{1-\lambda/10},\quad g\le T^{\lambda/10}.
$$
The count is
$$
\ll T^{4-\lambda/1000+o(1)} .
\tag{5}
$$
In (5) we need neither the zero exclusion nor the ratio condition. The two large coefficients may be any two on the list.

The separate estimate (5) is useful. In the notation of (2) take $A=(a,b,c,d)$ and $W=(x,y,z,v)$. If $P_1=P_2=P_3=0$, [shifts and resultant](FourProjections.lean) give
$$
d(2abc+v^3)=3vxyz,\quad (xyz)^3=d^3(abc)^2,\quad
(8abc+v^3)(abc-v^3)^2=0 .
$$
A nonzero fourth modulus alone cannot rule this out. For example $A=(1,1,1,1)$ and $W=(1,1,1,-2)$ solve (2) with $P_4=9$. In the application exact vanishing is already excluded. We still have to bound small nonzero values.

## Four steps and their costs

Use $\sigma=\lambda$ in (4) and $\sigma=\lambda/1000$ in (5). Set $R=T^{-\sigma}$. Visit all four positions, starting at the specified one. At each visit decrease the bounds for $x,y,z$ by a factor $R^u$ and that for $d$ by $R^{3u}$. Use $u=5,2,2,2$ in this order. If $e_k$ is the step size already used at position $k$, zero if unvisited, and $S=\sum e_k$, the current bounds are
$$
|A_k|\le T R^{3e_k},\qquad |W_k|\le T R^{S-e_k}.
\tag{6}
$$
Before a visit, $S$ is $0,5,7$ or $9$. In (3) the bound for $v$ is $T R^S$, the product of the three widths for $w$ is $T^3 R^{2S}$ and the bound for $d$ is $T$. All widths exceed $T^{0.99}$.

In the first step keep the hypotheses of (4) or (5) on the input. At subsequent steps we count **all** solutions in the current box with all four coefficients nonzero. We will pay $T^{o(1)}R^{-2u}$ for each shortening. Thus a term terminating before that shortening has accumulated multiplier $T^{o(1)}R^{-2S}$. For the zero vectors introduced by shortening we must pay for the current step as well.

At the end every coordinate is at most $M=T R^6$. The balanced count of (2) at height $M$ is $\ll M^{4+o(1)}$. Indeed use [the auxiliary bound (2)](CubicDescent.md#the-auxiliary-count) there with $B=U=M$, $t=1$, $j=A_4$ and arbitrary fixed $\nu>0$ sufficiently small. The ranges include these values and allow all the zeros of vector coordinates and moduli. The bound there is $M^{4+2\nu+o(1)}$ for every such $\nu$. Consequently after the accumulated multiplier the end costs
$$
T^{4+o(1)} R^{24-22}=T^{4+o(1)}R^2 .
$$
It remains to show a saving of at least $R$ for each term that terminates earlier.

### A vanishing modulus at a later step

This cannot happen at the first visit. Later, $P=0$ gives $abc=v^3\ne0$, hence $T^{o(1)}$ triples for each $v$. The widest coordinate of $w$ has width $T R^{S-5}$. Fix the other two, with product of widths $T^2 R^{S+5}$. The equation $G=0$ has at most three choices for the widest since its cubic coefficient is nonzero. Allow all $d$. This costs $\ll T^{4+o(1)}R^{2S+5}$ before the accumulated multiplier.

## Three independent directions

Suppose $P\ne0$. Use a cover of $P\mid G$ by $T^{o(1)}$ full lattices in $\mathbb Z^3$. For each, take the points in the current box for $w$, with the extra real restriction below in the first step of (5). If these points span dimension three, bound their number by a constant times the volume of the region divided by the lattice index $I$. Indeed three independent points span a sublattice with fundamental parallelepiped inside three times the symmetric convex region. Pack its translates in each coset, then sum over cosets. The index of the sublattice cancels, as in [the volume argument](FrequencyNorm.md#the-box-in-each-lattice). The vector determines $d$. No shortening cost is incurred at this step.

### The index at a nonzero fourth entry

Let $v\ne0$. At $p^k\parallel |P|$ order the three coefficient valuations as $\alpha\le\beta\le\gamma$. Put $m_0=\nu_p(v)$, $i_p=\nu_p(I)$ and $e=\nu_p(3)$. In [the local cover (3)](FrequencyNorm.md#lattices-for-a-prime-power) take $t=1$, use the coefficient of valuation $\alpha$ as the leading coefficient $j$ there and put $v$ in the role of the fixed fourth entry $z$. The order can differ at each prime. That proof needs only nonzero coefficients and polynomial height. Its local lattices satisfy
$$
p^k\mid p^{2\alpha+\beta}G,\qquad
k\le i_p+2\alpha+\beta+m_0+2e .
\tag{7}
$$
The local indices are powers of $p$ and multiply over the primes. If $k>3m_0$, then $\alpha+\beta+\gamma=3m_0$ and $2\alpha+\beta\le3m_0$. It follows that
$$
V=|P|/h\mid I,\qquad
\sum_{a,b,c:\,P\ne0}1/V\ll T^{o(1)}
\quad\text{at fixed }v\ne0 .
\tag{8}
$$
Indeed $h\mid9|v|^{25}$ has $T^{o(1)}$ possibilities. Each $h$ and signed $P/h$ fixes $abc\ne0$, leaving the divisor bound and a harmonic sum.

For the first step of (4) we need an improvement when $h$ is large. Refine the cover if necessary to obtain
$$
I\gg |P|/(g h^{8/9}) .
\tag{9}
$$
Here are the details. Write $f_p=1$ at 2 and 3, zero otherwise.

* When $2\beta\le k$, we have $k\le3i_p+\beta+3\alpha+3f_p$. It suffices to consider $k>3\alpha+\beta$, in which case $m_0\ge\alpha$ since otherwise $k=3m_0$. Divide $G$ by $p^\alpha$ in (7). Fix the other two coordinates and use the variable with unit leading coefficient. By [the univariate ball argument](CubicDescent.md#a-cover-for-a-cubic-in-two-variables) the proportion of solutions is at most $3p^{-\lceil(k-3\alpha-\beta)/3\rceil}$. A local lattice of density $p^{-i_p}$ is contained in these solutions. Since $i_p$ is integral, only $p=2,3$ can lose one power from the factor 3.
* When $2\beta> k$, we have $3m_0\ge k$ since $\alpha+\beta+\gamma>k$. In an actual solution of $P\mid G$, all terms except the leading cube are divisible by $p^{\lceil k/3\rceil}$. Hence $\alpha+3\nu_p(x_{\rm lead})\ge k/3$. Intersect the local lattices with this coordinate divisibility condition. They still cover all solutions, and $k\le9i_p+3\alpha$.

Together with (7) and the alternative $k\le3m_0$ or $2\alpha+\beta\le3m_0$, [index_gain](FourProjections.lean) gives
$$
9k\le9i_p+8\min(k,25m_0+2e)+9\alpha+18e+9f_p .
$$
Multiply the bounds. The last two terms cost only an absolute constant. This proves (9).

At a later step the volume is $\ll T^3R^{2S}$. Multiplying (8) by this and the number $O(T R^S)$ of choices of $v$ costs $\ll T^{4+o(1)}R^{3S}$. For the first step of (4) split at $h=T^{40\lambda}$.

* Below or at the split, $1/I\le1/V\le T^{-3+41\lambda}$. Multiply by $O(T^3)$ and the list count to get $\ll T^{4-19\lambda+o(1)}$.
* Above it $g\le T^\lambda$, so (9) gives $1/I\ll T^{\lambda-40\lambda/9}/V$. Use (8) to get $\ll T^{4-3\lambda+o(1)}$.

### The two thin regions for a small modulus

In the first step of (5) set $r=\sqrt[3]{b/a}$ real and $t=v/(ar)$. We have $a^2bt^3=v^3$. The identity [slab](FourProjections.lean) reads
$$
a^2 b (x+ry+tz)\big((x-ry)^2+(x-tz)^2+(ry-tz)^2\big)
=2(abG-P z^3).
$$
Since $|G|=|Pd|\le T^{4-\lambda}$ and $|a|,|b|\ge T^{1-\lambda/10}$, the product after removing $a^2 b$ has absolute value $\le4 T^{3-7\lambda/10}$. Hence either
$$
|x+ry+tz|\le2 T^{1-7\lambda/30}
\quad\text{or}\quad
|x-ry|\le2 T^{1-7\lambda/30}.
$$
Intersect each slab with the box. Each intersection is symmetric and convex with volume $O(T^{3-7\lambda/30})$ by fixing $y,z$. Apply the span test in each intersection separately. For dimension three and $v\ne0$, (8) gives $\ll T^{4-7\lambda/30+o(1)}$ in total. This also explains why just using $1/|P|$ with the original volume would be insufficient. The range of values of $P$ would shrink at the same rate as the denominator.

### The diagonal case

When $v=0$ use [the diagonal cover](CubicDescent.md#the-diagonal-case) with $t=1$. For $J=\operatorname{lcm}(|a|,|b|,|c|)$ and $D(n)=\prod_{p^k\parallel n}p^{\lceil k/3\rceil}$ it gives $1/I\ll T^{o(1)}/D(J/g)$ and $\sum_{n\le T^3}1/D(n)\ll T^{o(1)}$. Each $J$ allows $T^{o(1)}$ triples. At the first visit $g\le T^\lambda$ in (4) because $h=|P|$, and $g\le T^{\lambda/10}$ in (5). Summing over $g$ and $J/g$ gives cost $\ll T^{3+\lambda+o(1)}$ even with the full box. At any later visit the first shortened coefficient is on the list, so $g\le T R^{15}$. The cost is $\ll T^{4+o(1)}R^{2S+15}$.

## A line or plane

For any cover whose points in the region span at most two dimensions, intersect the lattice with that span. Refine it by [the binary cubic cover](CubicDescent.md#a-cover-for-a-cubic-in-two-variables) on an integral basis at the **full modulus** $|P|$. Every point of each refined lattice now satisfies $P\mid G$. The number of refinements is $T^{o(1)}$. Dimension zero or an identically vanishing restriction cannot contribute to $Pd\ne0$.

On the span factor $G=C_*L_1L_2L_3$ over $\mathbb C$. As in [the shortening argument](CubicDescent.md#shortening-on-a-line-or-plane), a basis of the real span from integer points of size at most $T$ gives rational coordinates of polynomial height. Root bounds and $1\le |G|\le T|P|$ give only $T^{o(1)}$ dyadic bins for the three absolute values on solutions. Keep bins with at least one permitted input point of this refined lattice. Intersect the region with upper bounds on the three factors from the bin. The resulting symmetric convex body $K$ has $|G|\le8T|P|$ throughout.

In rank at most two, the [packing inequality (5)](CubicDescent.md#shortening-on-a-line-or-plane) bounds the point count in $K$ by $O(R^{-2u})$ times that in $(R^u/2)K$. For these shorter vectors $G/P$ is integral and $|G/P|\le TR^{3u}$. When $G\ne0$ this is the next count in (6). Otherwise retain the list and count the vector as an exception. Each shortened solution or list and zero determines the list at this visit and thus occurs with multiplicity at most $T^{o(1)}$. The extra slabs in (5) cost at most a factor of two.

## The zero vectors introduced by shortening

First record an estimate for use at any visit. Write a nonzero vector as a positive multiple of a primitive one of height $n$. At height at most $T$ in all coordinates, for $0<\tau\le1/10$ the count of lists and vectors with $G=0$, $abc\ne0$ and $n>T^\tau$ is
$$
\ll T^{4-\min(\tau,1/25)+o(1)}.
\tag{10}
$$
If exactly one coordinate is zero, say $z=0$, the primitive pair $(l,k)$ gives $a=f k^3,b=-f l^3$ with $f\ne0$. At height $n$ there are $O(n)$ pairs, $O(T/n^3)$ choices of $f$, $O(T^2)$ of $c,v$ and $O(T/n)$ multiples. This suffices. Two zero coordinates are impossible.

For three nonzero coordinates use [the coefficient lattice and its small areas](HesseFrequencies.md#the-lattice-sections) with both coordinate bounds there equal to $T$. The argument for ranks one and two only needs a point with the last three coefficients nonzero, and allows $v=0$. To spell out the exponents, order the absolute primitive entries $n\ge m_1\ge m_2$. Rank three costs $O(T^4/n)$ per dyadic box by the primitive normal of length at least $n^3$. In ranks one and two, for $m_2\le T^{19/20}$ the areas give $O(T^3 m_2)$ per box. Otherwise the large covolumes cost $O(T^{4-1/20})$. The small covolumes cost $O(T^{3+4/20})$ for rank one and $O(T^{3+6/20+o(1)})$ for rank two by [the minor identity and divisor count](HesseFrequencies.md#small-areas-are-rare). The original regularity assumption in that argument was used to force the primitive height up and to exclude a zero coordinate. Here we fixed the height range and dealt with the zero coordinate separately. This proves (10).

### All visits after the first

We may use the bounds **before** shortening for the exceptions. I claim a total $\ll T^{4+o(1)}R^{3S}$ for the lists and zeros. The origin costs $O(T^4R^{4S})$ by (6). Formula (10) at $\tau=1/10$ suffices for large primitive height since $3S\sigma\le27/10000$.

For the rest write $C_i=T R^{3e_i}$ and $U_i=T R^{S-e_i}$ for the three paired widths in the temporary ordering, with $e_1+e_2+e_3=S$. Use dyadic absolute sizes $n_i$ of the nonzero entries of a primitive zero. With the third zero, the parametrization above costs
$$
\begin{aligned}
&\ll n_1n_2(T R^S) C_3
\min(C_1/n_2^3,C_2/n_1^3)\min(U_1/n_1,U_2/n_2)\\
&\le T^4 R^{3S+2e_3}/(n_1n_2)
\end{aligned}
$$
by geometric means, up to fixed factors. Use the corresponding permutation for the other zeros.

For a primitive triple $(l,k,h_1)$ with no zero entry, the equation has primitive normal $(l^3,k^3,h_1^3,-3lkh_1)$. Eliminate the coefficient maximizing $C_i n_i^3$. The remaining three variables satisfy one surjective linear congruence modulo the absolute cube of the corresponding primitive entry, by primitivity. All widths exceed the modulus since $n\le T^{1/10}$. Cover their intervals by complete residue boxes. Thus the number of lists for this triple is
$$
\ll\frac{(T R^S)C_1 C_2 C_3}{\max_i C_i n_i^3}
\le\frac{T^3 R^{3S}}{n_1 n_2 n_3}.
\tag{11}
$$
Use $O(n_1n_2n_3)$ triples and at most $T$ multiples. This proves the claim. After paying for the shortening, $3S-2(S+2)=S-4\ge1$. This is why the initial step is larger than the other three. Equal steps would leave no saving in this estimate at the second visit.

### First visit with a small modulus

For (5) the origin costs $O(T^{4-\lambda+o(1)})$ by fixing $v,P$ and factoring $P+v^3=abc\ne0$. Use (10) at $\tau=\lambda/20$. For any smaller primitive zero solve $G=0$ for a coefficient of a nonzero cube. With the other two coefficients fixed the result is affine in $v$. Consequently $P$ becomes a polynomial in $v$ with leading term $-v^3$. The number of integers $v$ with $|P|\le T^{3-\lambda}$ is $O(T^{1-\lambda/3})$. Indeed one of the three distances to its complex roots must be at most $T^{1-\lambda/3}$. With at most $T$ multiples this costs
$$
\ll T^{3\tau} T^2 T^{1-\lambda/3} T .
$$
All three estimates save more than $11\sigma$ in the exponent, enough to pay the first shortening cost $R^{-10}$ and keep a saving $R$.

### First visit with a large modulus

For (4) the origin costs at most $T^{4-60\lambda}$ by hypothesis. Use (10) at $\tau=1/10$. For small primitive zeros, the argument of (11) with $S=0$ costs $O(T^3)$ lists and primitive vectors per box. The same bound with a zero coordinate follows from $\sum_{n\ge1} n(T/n^3)T^2\ll T^3$. We need fewer than $T$ multiples on average. In fact each relevant refined lattice excludes **all nonzero cubic zeros of norm at most $T^{1/20}$**, as proved below. Along each primitive direction its lattice points therefore have spacing greater than $T^{1/20}$ in norm if the direction is a zero. Allow $O(T^{1-1/20})$ multiples per list, primitive direction and lattice. The multiplicity of the lattices is $T^{o(1)}$. This too suffices after paying $R^{-10}$.

## Why a short zero would transfer

If starting at position 4, the exclusion in (4) already suffices. Otherwise take a refined lattice contributing an original point $w=(x,y,z)$ with $G(w)=Pd\ne0$. Suppose $u=(l,k,h_1)$ is a nonzero zero in the same lattice of norm at most $T^{1/20}$. The full congruence on the lattice gives $P\mid G(w\pm u)$. The [second difference](FourProjections.lean) equals
$$
G(w+u)+G(w-u)-2G(w)
=6\big((al^2-vkh_1)x+(bk^2-vlh_1)y+(ch_1^2-vlk)z\big).
$$
It is $O(T^2\|u\|^2)<|P|$, so it vanishes. This says exactly that $w$ is in the tangent plane at $u$.

**All entries nonzero.** Write
$$
g_0=lkh_1,\quad A=al^3,\quad B=bk^3,\quad C=ch_1^3,\quad V=vg_0,\qquad
(X,Y,Z)=(x/l,y/k,z/h_1).
$$
Then $A+B+C=3V$, $ABC-V^3=g_0^3P\ne0$ and
$(A-V)(X-Z)+(B-V)(Y-Z)=0$. Since $A-V,B-V$ cannot both vanish, write
$$
X=n+t(B-V),\qquad Y=n-t(A-V),\qquad Z=n
$$
for rational $n,t$. By [tangent](FourProjections.lean),
$$
d=g_0^3 t^2(t(A-B)-3n).
$$
In particular $t\ne0$. Adding $u$ adds one to $n$ with $t$ unchanged. Thus for $\beta=g_0t$,
$$
0\ne -3g_0\beta^2=(G(w+u)-G(w))/P\in\mathbb Z,
\qquad |3g_0\beta^2|\ll T^{1/20+\lambda} .
$$
The bound follows by expanding the difference, of size $O(T^3\|u\|)$. Write $\beta=p/q$ reduced with $q>0$. Then $q^2\mid 3g_0$ and $p^2$ divides the integer difference quotient. Consequently $q\ll T^{3/40}$ and $|p|\ll T^{1/40+\lambda/2}$.

In the other three projections omitting $a,b,c$ respectively, use the indicated orders for the remaining coefficients. Exact nonzero zeros are
$$
\begin{array}{c|c|c}
\text{coefficients}&\text{fourth entry}&\text{zero}\\ \hline
(b,c,d)&x&(-pk,ph_1,q)\\
(a,c,d)&y&(pl,-ph_1,q)\\
(a,b,d)&z&(-pl,pk,q).
\end{array}
$$
For the first, divide its value by $q^3g_0^3$ to obtain $d/g_0^3+t^3(C-B)+3t^2 X=0$ by [transfer](FourProjections.lean). For the other two use $A-C,Y$ and $B-A,Z$ in place of $C-B,X$. Each norm is $O(T^{3/40+\lambda/2})$. One projection is position 4 up to ordering, contradicting its exclusion.

**One entry zero.** Permute so $h_1=0$ and $lk\ne0$. Put $A=al^3=-bk^3$, $V=vlk$, $X=x/l$, $Y=y/k$. The tangent condition is $A(X-Y)=Vz$. By [flex](FourProjections.lean),
$$
A^2 G(w)=(V^3+A^2 c)z^3=-(lk)^3 P z^3 .
$$
Hence $b/a=(-l/k)^3$ and $d/a=(-kz/(al))^3$. At least two of $a,b,d$ are among the original $A_1,A_2,A_3$, contradicting the ratio exclusion.

This finishes the proof of the spacing assertion. Combining the terminal counts, the four packing steps and [the cost inequalities](FourProjections.lean) gives (4) and (5).

## Applying the bounds to the signed sum

Return to the original letters. First note an elementary estimate for lists $(a,b,c,v)$ of height at most $T$ with $abcP\ne0$, $P=abc-v^3$. For fixed $0<\xi<1$, there are
$$
\ll T^{4-\xi/16+o(1)}
\tag{12}
$$
lists with $v=0$ or $\operatorname{rad}(|abcvP|)<T^{7-\xi}$.

Indeed $v=0$ costs $O(T^3)$. For positive integers $n\le 2T^k$, those with radical at most $T^{k-\xi/4}$ number $O(T^{k-\xi/16})$. Either $n\le T^{k-\xi/8}$ or $n/\operatorname{rad}(n)>T^{\xi/8}$. In the second case $d=\prod p^{\lfloor \nu_p(n)/2\rfloor}>T^{\xi/16}$ and $d^2\mid n$. Sum over these squares. Apply the bound with $k=4$ to $|abcv|$ and with $k=3$ to $|P|$ at fixed $v$. Use the divisor bound on the products, including $P+v^3=abc\ne0$. On the complement a common prime of $P$ and $abcv$ must divide $v$ and one of the other three. The product of these primes divides $|abcv|/\operatorname{rad}(|abcv|)\le T^{\xi/4}$. Thus the radical of the combined product is at least $T^{7-3\xi/4}$. This proves (12).

Now set
$$
\lambda=\eta/10000,\quad \sigma_0=\lambda/1000,\quad
\epsilon=\sigma_0/100,\qquad T=B^{1+\epsilon}.
$$
By [rapid Fourier decay after (8)](HesseFrequencies.md#frequency-formula-including-the-markings) we may first cut $\|(x,y,z)\|$ at $B^{1+\epsilon/10}$ with an error smaller than any fixed negative power of $B$ in absolute sum. Since $|m|\gg B^3$, this gives $|j|\ll B^{1+3\epsilon/10}$. All eight scaled entries then fit in the box at $T$ for large $B$.

List 4 is regular as needed in (4). Its cubic is just the primary cubic multiplied by $s$, and $T^{1/3}<2B^{7/16}$. No two of $a,b,c$ have a rational cube ratio. Otherwise, for example, write $a=f l^3,b=f k^3$ with $f,l,k$ nonzero integers and $(l,k)=1$. Then $\operatorname{rad}(|ab|)\le |flk|\ll B^{2/3}|f|^{1/3}\ll B$, contrary to the [pairwise radical cut](HesseFrequencies.md#a-smooth-version-of-the-plane-count).

1. Apply (4) first to position 4 with exponent $\sigma_0$ in place of $\lambda$. Here $|P_4|=|s^3m|\gg B^3\ge T^{3-\sigma_0}$ with room to absorb constants. The factor $h$ is bounded at fixed cutoffs, since $r=|m|/|s|$ is coprime to $6sv$. Discard the bad lists of (12) with $\xi=\lambda/20$. Their count qualifies since $\lambda/320>60\sigma_0$. On the remainder the three scaled primary coefficients each have size $\gg T^{1-\lambda/20}$ and their pairwise gcds are $\ll T^{\lambda/20}$. Indeed the whole product is at most $2T^7$, and each pairwise gcd divides its ratio to its radical.
2. At each other position the list includes two of those coefficients. They supply the two size bounds and the upper bound for $g$ in (5) for large $T$. Discard $0<|P_i|\le T^{3-\lambda}$ by (5), separately for each position. The zero case never occurs on this sum.
3. At the same three positions use (4) with exponent $\lambda$ to discard bad lists of (12) for $\xi=\eta/2$. The size condition follows from $\eta/32>60\lambda$. The initial zero exclusion and the ratio exclusion still hold. No condition on the relative sizes of the three shifts is needed.

The remaining four list products times their moduli are the products in (1) times fixed powers of $s$ in absolute value. Each scaled product has radical at least $T^{7-\eta/2}$ and size at most $2T^7$. The radical drops by at most a bounded factor when the scaling is undone. Dividing by the upper bounds for the other factors yields the individual lower bounds in the claim. The upper bounds and the bounds on the ratios follow from the same margins and $T=B^{1+\epsilon}$.

Finally each normalized summand is $O(B^{-4+o(1)})$ by $r\asymp B^3$, bounded marks and transform, and at most $3^{\omega(r)}$ line choices. For fixed $s$ the map to (2) is injective. The discarded count is $\ll T^{4-\sigma_0+o(1)}$. There are boundedly many $s$ at fixed $H$. This proves the claim, for instance with $c_\eta=\sigma_0/2$.

## What remains

For each fixed $\eta$ above, it suffices to prove [the successive limit (12)](HesseFrequencies.md#the-remaining-signed-count) on the restricted terms. Keep the first congruence $l\equiv-sz^3\bmod ja$ and the exact remaining test $l_0\mid jv^3+sax^3-3svxyz+sb y^3$. The latter has modulus at most $B^\eta$ now. Neither condition controls the sign of the Fourier weight. The argument still permits order $B^4$ solutions with all the variables large. Even an asymptotic for their unweighted number would require a separate comparison with those weights. The signed cancellation, the second moment and the full law remain open.

## Reproduce the checks

Run **python -I -B check-four-projections.py**. The [integer and rational tests](check-four-projections.py) give the [recorded output](FourProjectionsCheck.json).

* Of 26,873,856 tuples in the height-four box with nonzero coefficients, 119,232 satisfy (2). All 476,928 projections satisfy (3). Among the 96 cases with the first three moduli zero, 32 have the fourth nonzero. Of 213,504 full prime-power tests, 39,456 use a factor strictly larger than the ordinary gcd.
* The script constructs 43,376 tangent examples. Of these, 42,864 have integral difference quotient. It checks all 128,592 transferred zeros, including cases with a denominator in the tangent parameter. For example $A=(-3,-3,3,9)$ and $W=(-5,-1,-3,-1)$ admit the short zero $(-3,-3,-3)$ at the fourth projection with $\beta=-1/3$. A transferred zero at the first projection is $(-3,3,3)$. This example tests the formula before imposing the zero exclusion.
* The checks also cover 7,168 cases with a zero entry of the tangent point, 103,968 signed rescalings, 27,648 instances of the real factorization and all four width updates. These finite checks do not establish the asymptotic estimates.

[Nine Lean lemmas](FourProjections.lean) · [Unposted Activity draft](FourProjectionsActivity.txt) · [Earlier signed formula](HesseFrequencies.md)
