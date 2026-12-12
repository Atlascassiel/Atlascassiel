# How often can a cubic have a short rational tangent?

I later reduced the [frequency calculation to one direction](FrequencyRank.md) beyond the range of this signed estimate. The surviving sum still needs a bound.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**I get the predicted signed main term through prime products of size $B^{5/2-\eta}$ for each fixed $0<\eta<1/2$.** This extends the [previous $B^{7/3}$ estimate](OutsideSquaresCount.md) in the same expansion, with the cuts adjusted to $\eta$. The new step is to remove a small set of coefficient tuples before counting large square divisors. Outside that set the discriminant sextic has **no** nonzero integer zeros of size $O(B^2)$.

The [three Lean results](TangentHeight.lean) check the algebra that makes this possible. The estimates and their [application to the order-three count](#application-to-the-signed-count) are written proofs and await independent review. The remaining signed sum, the second moment of 3-torsion and the [full Cohen–Lenstra conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) are open here. I use the parametrization and earlier estimates of [Carlo Pagano with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf).

## The exceptional family

Let $q_0=(v,a,b,c)$ range over integer tuples of sup norm at most $CB$, with $vabc m\ne0$, $m=abc-v^3$. Consider
$$
L(x,y,z)=ax^3+by^3+cz^3-3vxyz
$$
and the [dual sextic $F$](OutsideSquares.md#why-the-discriminant-curve-is-irreducible). A point $w$ in the dual plane represents the line $w_1x+w_2y+w_3z=0$. Write $\|\cdot\|$ for the sup norm.

Fix $0<\epsilon\le1/3$ and $C'>0$. The number of tuples for which
$$
F(w)=0,\qquad 0<\|w\|\le C'B^{7/3-\epsilon},
\qquad w\in\mathbb Z^3
$$
is at most
$$
\boxed{\displaystyle O_{C,C',\epsilon}\big(B^{4-\epsilon/120+o(1)}\big).}
\tag{1}
$$
In particular, for the auxiliary box of size $B^2$ the saving in the exponent is $1/360$ before the $o(1)$. This holds before any lattice conditions are imposed.

## An identity at the point of tangency

Every such $w$ represents a tangent to the smooth plane cubic $L=0$. Its point of contact is rational. Indeed the binary cubic on the line is nonzero by irreducibility. It has a repeated root over the algebraic closure by the [binary discriminant calculation](OutsideSquares.lean). It can have only one distinct repeated root, so that root is fixed by Galois. This includes triple contact and a root at infinity.

Take primitive integral coordinates $u=(x,y,z)$ for the contact point. Let
$$
r=(ax^2-vyz,\ by^2-vxz,\ cz^2-vxy),\qquad g=\gcd(r_1,r_2,r_3)>0.
$$
The gradient is $3r$. Hence $w$ is a nonzero integer multiple of $r/g$. In particular $\|r\|\le g\|w\|$. The factor $g$ matters.

Put $s=r_2$, $t=r_3$. The identity is
$$
\boxed{\displaystyle
a m x^6
=bc(ys+zt)^2-2vx(cz s^2+by t^2)-3v^2x^2st .
}
\tag{2}
$$
To verify it, replace $ax^3$ by $U=3vxyz-by^3-cz^3$ and expand $U(bcU-v^3x^3)$. The [formal proof](TangentHeight.lean) works over any commutative ring. There is no division by a coordinate, by 3 or by a prime of the determinant.

The right side is quadratic in $s,t$, so $g^2\mid a m x^6$. The other two identities give $g^2\mid b m y^6$ and $g^2\mid c m z^6$. Multiply by $bc,ac,ab$ respectively. As $\gcd(x^6,y^6,z^6)=1$, a Bézout combination gives
$$
\boxed{g^2\mid abc m.}
\tag{3}
$$
In Lean, the last step takes the three divisibilities and a Bézout certificate as inputs. Primitivity supplies the certificate over the integers.

For example, $q_0=(-1,-4,-4,3)$ gives $m=49$. At $u=(1,2,2)$ one has $L(u)=0$ and $r=(0,-14,14)$. Thus $w=(0,1,-1)$ is a tangent of height one even though $\|r\|=14$. Here $abc m=2352=12\cdot14^2$.

## Bounding the common divisor

Put $\delta=\epsilon/4$. Discard tuples where any of $|a|,|b|,|c|$ is below $B^{1-\delta}$, or $|m|<B^{3-\delta}$. This costs $O(B^{4-\delta+o(1)})$. For the determinant condition fix $v,m$ and count signed factorizations of $v^3+m\ne0$ into $abc$ by the divisor bound.

For $n\ne0$ write $k(n)=\prod_p p^{\lfloor\operatorname{ord}_p(n)/2\rfloor}$, the largest integer whose square divides $n$. For $(n_1,n_2,n_3,n_4)=(a,b,c,m)$ we have
$$
k(abc m)\ \mid\
\prod_i k(n_i)\prod_{i<j}\gcd(n_i,n_j).
$$
At a prime, sum the separate floors. The leftover exponent is half the number of odd valuations rounded down. Pairing the odd valuations supplies that much from the gcd factors.

If $k(abc m)>B^\delta$, one of these ten factors exceeds $T=B^{\delta/10}$. For an individual coefficient, summing over square divisors $j^2$ with $j>T$ costs $O(B^4/T)$ by $\sum_{j>T}j^{-2}\ll 1/T$. For the determinant the same sum costs $O(B^{4+o(1)}/T)$, using $|m|\ll B^3$, the nonzero multiples of $j^2$ in this interval and the factorization bound at fixed $v,m$.

A common divisor above $T$ of two of $a,b,c$ also costs $O(B^4/T)$ by summing over multiples. Finally $\gcd(a,m)=\gcd(a,v^3)$ divides $\gcd(a,v)^3$. A shared factor above $T$ here forces $\gcd(a,v)>T^{1/3}$, which costs $O(B^4/T^{1/3})$. The same argument applies to $b,c$. The total discarded count is $O(B^{4-\delta/30+o(1)})$. On the remaining tuples (3) implies $g\le B^\delta$.

## From a short tangent to a small cubic zero

Choose a largest coordinate of $u$ and permute to put it first. Write $H=|x|=\|u\|$ and $K=\|q_0\|$. Taking absolute values in (2) gives
$$
B^{4-2\delta}H^6\le |a m|H^6
\le 11 K^2 H^2\|r\|^2
\ll B^{2+2\delta}H^2\|w\|^2.
$$
Consequently $H\ll B^{-1/2+\delta}\|w\|^{1/2}\ll B^{2/3-\epsilon/4}$. The [linear count in the primary coefficients](DualCubicFrequencies.md#how-often-a-small-cubic-is-exactly-zero) bounds the total number of nonzero integral cubic zeros through height $H_0$ by
$$
O(B^3 H_0+B^2 H_0^3).
$$
With $H_0=C''B^{2/3-\epsilon/4}$ this costs $O(B^{11/3-\epsilon/4}+B^{4-3\epsilon/4})$. Adding the discarded tuples proves (1).

## Application to the signed count

Use the [expansion $\widetilde M_h$](OutsideSquaresCount.md#define-the-expansion) with the following parameters throughout the earlier argument.
$$
0<\eta<1/2,\quad \tau=\eta/10000,\quad\theta=\tau/10,\quad
A=10(3^{1000}+1),\quad h=\tau/(10^5 A),
$$
$$
X=B^4,\quad N=B^2,\quad Z=(\log B)^A,\quad
Q=B^{2-\eta},\quad D_*=B^{5/2-\eta}.
$$
In particular $P$ is the set of primes in $(Z,B^{20}]$ and $q(T)=\prod_{p\in T}p$. The expansion uses interval lengths for the three middle coefficients whenever a prime of $m$ remains untested. It recovers the exact integer counts when all those primes are tested. On the support of the cuts the latter case still requires $q(T)\ge B^{3-2h}>D_*$.

I claim that
$$
\boxed{\displaystyle
\sum_{\substack{T\subseteq P\\q(T)\le D_*}}\widetilde M_h(T)
=\frac{12X}{\pi^2}+O_{\eta}\big(X(\log B)^{-1/12}\big).
}
\tag{4}
$$
Here are the details needed to change the exponent.

1. Through $Q$ use [the original power saving](LongProducts.md#step-5-recover-the-main-term-with-a-power-saving). From $Q$ to $D_*$ the part with product of extra primes outside $m$ at most $B^\tau$ is already covered by [the lattice comparison](DualCubicCount.md) and [the signed primary estimate](CentralProducts.md#result) for this full range of $\eta$.
2. For the rest take differences at the outside primes first, as in [the previous reduction](OutsideSquaresCount.md#reduce-to-failures-outside-the-determinant). Their product divides the radical of the nonzero integer $F A_2 A_3 A_4$. Thus at a fixed tuple and auxiliary triple they have only $B^{o(1)}$ possible products. The other weights and the lattice expansion cost $B^{6h+o(1)}$ times the lattice mass normalized by $d^2/N^3$. Here $d$ is the product of the selected simple determinant primes, and the direction lattice has index $d^2 e$ with $e$ the product of its zero-subspace primes.
3. As before, charge irregular tuples and the case $e>B^{20\tau}$ by [the frequency bound (2)](DualCubicFrequencies.md#from-frequencies-to-integer-counts). This costs $O(B^{6h+o(1)}(B^{7/2}+XB^{-20\tau}))$. For **regular** tuples with $e\le B^{20\tau}$ the same bound gives normalized box mass $O(1)$ uniformly for each lattice. Now discard the tuples in (1) with $\epsilon=1/3$ and $C'$ large enough for the box and all short differences. Their total cost is $O(B^{4-1/360+6h+o(1)})$. We charged only actual failures in step 2. In particular we did not sum an exceptional tuple over every possible large prime.
4. The [small outside primes and primes dividing $vabc$](OutsideSquaresCount.md#bound-the-outside-failures) use the same periods at most $B^{16\tau}$ and translations of size $O(NB^{-50\tau})$ as before. They cost $O(B^{-\tau/2+o(1)})$ in normalized mass before the common factor.
5. For a remaining prime $p>B^\tau$ with $p\nmid mvabc$, put $P_0=D_*/d$. We need only $p\le P_0$. Use [the lift lattices](OutsideSquares.md#the-lattice-of-one-smooth-projective-zero) and [the dimension split](OutsideSquares.md#summing-the-lattices). The full-dimensional counts cost $O(B^{-\tau})$ by their indices. For the other lattices partition the plane sections at scale $R=NB^{-\theta}$. The constant terms in this partition now cost
$$
O(B^{2\theta}d^2P_0^2/N^3)=O(B^{2\theta-1-2\eta}).
$$
Every nonzero short difference $w$ has $F(w)\ne0$ by (1) and step 3. Therefore it meets only $O_\tau(1)$ prime lists when $w$ is nonzero modulo the prime. At primes dividing $w$ exactly once use the same polar derivative bound. At primes with $p^2\mid w$ use the same count by multiples on rays and $\sum_{B^\tau<p\le P_0}1/p=O_\tau(1)$. These incidences together cost
$$
O_\tau(B^{2\theta}R^3/N^3)=O_\tau(B^{-\theta}).
$$
There is no contribution from exact zeros. This is the point at which the old proof required $D_*\le B^{7/3}$.

Since $6h<\min(\theta,1/360)$, all the additional costs give a power saving after summing over tuples. This proves (4). It also proves the same outside-prime estimate per regular, nonexceptional tuple as [the previous bound (1)](OutsideSquares.md#variables-and-statement), now with the larger $D_*$.

## What still needs proof

By [finite inversion and the cost of the cuts](OutsideSquaresCount.md#the-remaining-tail), the symmetric representation count satisfies
$$
R(X)=\frac{12X}{\pi^2}
+\sum_{\substack{T\subseteq P\\q(T)> B^{5/2-\eta}}}\widetilde M_h(T)
+O_{\eta}\big(X(\log B)^{-1/12}\big).
$$
The sum must still be shown to be $o(X)$. The exponent $5/2$ now comes from the [short frequency estimate](DualCubicFrequencies.md#a-lattice-estimate-with-the-zero-subspaces-included). For $H=dB^{200\tau}/N$, its packing error contains $BH^3/d=d^2B^{-5+600\tau}$. Beyond that range a short frequency can have a nonzero cubic value divisible by $d/e$. The next problem is to estimate how often this happens as the primary tuple varies. At the full determinant the integer middle-coefficient effects also remain. Even the expected second moment alone would leave the general distribution undecided.

## Reproduce the checks

Run **python -I -B check-tangent-height.py**. The [program](check-tangent-height.py) takes all 4,016 primary tuples with entries in $\{-4,-3,-2,-1,1,2,3,4\}$ and $m\ne0$. It scans 577 primitive point directions of height at most 5 and, separately, 289 primitive line directions of height at most 4. It reconstructs the repeated root from each singular binary section, including triple roots and roots at infinity.

The searches give 5,520 point and tangent pairs from the cubic and 3,936 from the sextic. All 3,936 agree with the first search. Of the 5,520 pairs, 2,976 have a zero point coordinate and 2,160 have $g>1$. All cyclic identities, divisibilities and the height inequality passed. These finite searches test the conversions and the constants. [Exact output](TangentHeightCheck.json) · [Lean algebra](TangentHeight.lean) · [Unposted Activity draft](TangentHeightActivity.txt)
