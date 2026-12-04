# Common prime factors in the second 3-rank count

Two independent order-three classes in one imaginary quadratic field give a pair in the second 3-rank count. I prove that pairs whose two ideal norms share a sufficiently large factor of a specified kind contribute $o(X)$ on $X<|D|\le 2X$. The result holds even when both norms are near their largest possible size. It also gives a second cutoff that uses the common divisor of two generator coordinates. The leading term for the surviving pairs remains open. [Earlier norm cutoff](PairLatticeBound.md) · [Exact count and its relation to the conjecture](CubicPairDivisorCount.md)

## Which pairs can be removed?

Write $D=-d$ for a negative fundamental discriminant. Each order-three line consists of the identity and two inverse nonidentity ideal classes. Choose the primitive least-norm ideals for two distinct lines. Write their positive norms as $a,b$. Up to sign and conjugation, the generators of their cubes have positive traces $x,u$ and positive coordinates $y,z$ satisfying

$$
x^2+d y^2=4a^3,\qquad u^2+d z^2=4b^3.
$$

Put $t=\gcd(y,z)$, $m=y/t$, $n=z/t$, and $f_\pm=nx\pm mu$. Let $r$ be the product of the odd primes dividing $a,b,d$. Each odd prime power $p^e$ dividing $\gcd(a,b)$ exactly with $p\nmid d$ goes to the unique sign for which $p\mid f_\pm$. Write $s_-,s_+$ for the products assigned to the two signs, and $s=\max(s_-,s_+)$. An empty product is one. Define $U=r^2s$.

For each fixed $\delta>0$, the number of unordered pairs with $U\ge X^{1/4+\delta}$ is $o(X)$. In particular, this covers a shared odd split prime above $X^{1/4+\delta}$ or a product of shared odd ramified primes above $X^{1/8+\delta}$. At $U\ge X^{3/10}$ the explicit bound is $O_\epsilon(X^{11/12+\epsilon})$. The number of fields and the conjectured number of pairs both grow proportionally to $X$.

A more general estimate uses two quantities

$$
W_1=rs\,t^{2/3},\qquad W_2=r s^2 t^3.
$$

Let $P(X,H;L_1,L_2)$ count the pairs with $ab\le H$, $W_1\ge L_1$ and $W_2\ge L_2$. For $X\ge5$, $H,L_1,L_2\ge1$, and every $\epsilon>0$,

$$
P(X,H;L_1,L_2)\ll_\epsilon X^\epsilon
\left(\frac{H^{3/2}}{X^{1/3}L_1}+
      \frac{H^3}{X^{3/2}L_2}+X^{3/4}\right).                    \tag{1}
$$

Thus $W_1\ge X^{1/6+\delta}$ and $W_2\ge X^{1/2+\delta}$ suffice in the full norm range $ab\le 2X/3$. A large common coordinate can meet these conditions even with smaller shared norm factors.

## Why the primes go to these factors

For an odd ramified prime $p\mid a$, a primitive ideal of norm $a$ has a root of the defining quadratic polynomial modulo $a$. Completing the square gives a multiple of $a$ of the form $v^2+d$. Since $p$ divides $d$ exactly once, $p^2$ cannot divide $v^2+d$. Thus $p$ divides $a$ exactly once. In the cube norm equation the valuations of $x^2$ and $dy^2$ at $p$ have opposite parity, and their minimum is three. It follows that $p^2\mid x$ and $p$ divides $y$ exactly once. The same holds for $u,z$ at a shared ramified prime. Therefore $r\mid t$, $r^2\mid f_\pm$ and $\gcd(r,mn)=1$. [Checked integer lemmas](CommonFactorCollision.lean) · [Primitive ideal representation](SmallIdealClassEquality.md)

An odd unramified $p\mid a$ must split. An inert prime would give the rational ideal $(p)$ as a factor of the primitive ideal. At a split prime its cube still uses only one of the two prime ideals above $p$. Thus the cube generator does not belong to $(p)$. Its two rational coordinates cannot both vanish modulo $p$, and the norm equation then makes both units modulo $p$. Apply this also to $u,z$ for a shared prime. In particular $p\nmid mn$ and $p\nmid 2nx=f_-+f_+$. But

$$
f_-f_+=4(n^2a^3-m^2b^3).
$$

If $p^e$ exactly divides the common norm divisor, $p^{3e}$ divides this product and divides precisely one factor. This proves the assignment of primes to signs. The odd part of $\gcd(a,b)$ is $r s_-s_+$, and $\gcd(rs,mn)=1$.

The displayed product is nonzero. In the zero case the two oriented generators differ by a rational scalar. Comparing ideal valuations shows that this scalar is a rational cube, since every ramification index is one or two. The ideals would give the same order-three line. The finite reconstruction also shows that fixed $a,b,m,n$ and one signed factor determine both traces, the fundamental discriminant and $t$. The unique possible field has the squarefree part of $(4a^3-x^2)/m^2$ as its squarefree radicand magnitude. The primitive cube ideal determines the ideal up to the chosen conjugation. [Reconstruction and proof](CubicPairDivisorCount.md)

## The rescaling and the count

Choose the larger sign product $s$. Allow a signed $u$ so the chosen factor can be written $f=nx-mu$. Write $a=rsA'$, $b=rsB'$, $f=r^2s^3F$ and $nx+mu=rG$. The two norm equations imply

$$
FG=4(n^2 A'^3-m^2 B'^3),\quad
rs^3 F^2\equiv4n^2 A'^3\pmod m,\quad
rs^3 F^2\equiv4m^2 B'^3\pmod n.                                  \tag{2}
$$

For the two congruences, square $nx-mu$ and cancel $(rs)^3$ using $\gcd(rs,mn)=1$. Fixing $r,s,A',B',m,n,F$ recovers $G$ from its nonzero product and recovers the signed traces. The choice of sign costs at most a factor of two. In particular a count based on these variables needs no separate sum over the integer $t$. [Lean proof of the product and both congruences](CommonFactorCollision.lean)

Use dyadic upper endpoints $A,B$ for the original norms, so $AB\le4H$ in a box meeting the product cutoff. Set

$$
M=2A^{3/2}/\sqrt X,\quad N=2B^{3/2}/\sqrt X,\quad
K=2(NA^{3/2}+MB^{3/2}).
$$

Split $r,s,t$ into dyadic intervals with lower endpoints $R,S,T$. For fixed $r,s$ in a nonempty box, (2) has upper bounds $A/(rs)$, $B/(rs)$, $M/T$, $N/T$, $K/(T r^2s^3)$ for $A',B',m,n,|F|$ respectively. Nonemptiness makes each at least one.

Apply the rectangular lattice estimate (4) from the earlier proof to these five bounds. Here the first two congruences have the extra coefficient $rs^3$. To check uniformity, take an odd prime $q\mid m$. The first congruence in (2) restricts $A'$ to at most three residues, since $q\nmid n$. If $q\mid F$ the sole residue is zero. The $q\mid n$ condition works the same way for $B'$. At $q\mid F$ outside $mn$, the homogeneous condition $n^2 A'^3=m^2 B'^3$ remains unchanged. Include the origin even if there is no slope. Consequently, differences $(i,j)$ in the same local lattice still satisfy $\operatorname{rad}_o(m)\mid i$, $\operatorname{rad}_o(n)\mid j$ and $\operatorname{rad}_o(F)\mid n^2i^3-m^2j^3$, where $\operatorname{rad}_o$ takes the product of distinct odd prime factors. The determinant and shortest-vector estimates therefore apply without any dependence on $r,s$. When both $m,n$ are cubes the nonzero product in (2) still gives the signed divisor bound. [Complete rectangular lattice proof](PairLatticeBound.md) · [Heath-Brown and Pierce, §4](https://arxiv.org/pdf/1409.3177)

There are $O(RS)$ choices for $r,s$. After summing these choices the terms of the rectangular estimate are bounded, up to $O_\epsilon(X^\epsilon)$, by

$$
\frac{AB(MN)^{1/3}}{RS T^{2/3}},\qquad
\frac{MNK}{R S^2 T^3},\qquad
\frac{BM+AN}{T}.
$$

The first numerator is $O((AB)^{3/2}X^{-1/3})$, the second is $O((AB)^3X^{-3/2})$, and the third is $O(X^{3/4})$ because $a,b\le\sqrt{2X/3}$. The lower bounds for $W_1,W_2$ hold in each contributing box up to a constant. There are only logarithmically many bins per variable. This proves (1).

Since $t\ge r$, one has $W_1\ge sr^{5/3}=s^{1/6}U^{5/6}$ and $W_2\ge s^2r^4=U^2$. Substitution in (1) at $H=2X/3$ and $U\ge X^{1/4+\delta}$ gives exponents $23/24-5\delta/6$, $1-2\delta$ and $3/4$, before $\epsilon$. All are strictly below one.

## A third norm equation and a checkable example

For the minus sign, multiplying one cube generator by the conjugate of the other gives a pair of integral coordinates

$$
h=\frac{xu+dyz}{2(rs)^3},\qquad k=\frac{t f_-}{2(rs)^3},\qquad
h^2+d k^2=4\left(\frac{ab}{(rs)^2}\right)^3.                      \tag{3}
$$

Here $s=s_-$ for this sign. To check divisibility in the trace, use $m(xu+d m n t^2)=4na^3-x f_-$. Its right side is divisible by $(rs)^3$, since $r\mid x$. Also $m$ is coprime to $rs$ and $t f_-$ is divisible by $(rs)^3$. The factor two follows from the parity conditions of integral quadratic coordinates. For odd $d$ the trace and imaginary coordinate have the same parity, while for even $d$ the trace is even and $d$ is a multiple of four. The same reasoning with the other sign gives the relative product for $s_+$. Since $k\ne0$, each sign also satisfies $rs_\pm\le\sqrt{ab}(4/d)^{1/6}$. [Lean identity and trace divisibility](CommonFactorCollision.lean)

For $D=-24340$, take $(a,x,y)=(65,700,5)$ and $(b,u,z)=(85,150,10)$. Then $r=5$, $s=1$, $t=5$ and $U=25$. At $X=16384$ this exceeds $X^{3/10}$, while $ab=5525$ exceeds the former $X^{5/6}$ cutoff. Formula (3) gives $h=5288$, $k=25$ and norm $221$. For a second example, $D=-27156$ has $a=49$, $b=70$, $r=1$, $s=7$ and $t=2$. It passes both $W_1,W_2$ thresholds with margin $1/60$, although $U=7<X^{1/4}$ and $ab>X^{5/6}$. [Exact data and witnesses](CommonFactorPairCheck.json)

One can now count whole surviving planes with a power-saving error and bound what a short pair contributes to the three-generator average. [Incidence calculation and residual examples](ResidualPlanes.md)

## Checks, authorship and the open step

Nine integer theorems passed Lean 4.33.1. Their printed axiom lists contain only the site's three allowed axioms. The lattice summation is a mathematical proof in this note. A separate program evaluated all 39,525 negative fundamental discriminants with $1024<d\le131072$. PARI certified the class group of every field. Independent quadratic-form and ideal calculations found 310 fields with independent lines and 1,860 unordered pairs. Both signs of all pairs passed (2) and (3). Five pairs exceed both $U>X^{3/10}$ and the former norm cutoff. At margin $1/60$, 57 pairs meet both $W$ conditions. Of those, 26 also have $ab>X^{5/6}$ and $U\le X^{1/4}$. These finite counts test the identities and the distinct coverage of the cutoffs. [Lean source](CommonFactorCollision.lean) · [Reproduction script](check-common-factor-pairs.py) · [Complete census](CommonFactorPairCheck.json)

In the pinned Lean/Mathlib environment, run `lean CommonFactorCollision.lean`. In the same directory run `python check-common-factor-pairs.py --gp gp` with PARI/GP installed. The program prints the checked JSON.

Each unordered pair contributes eight surjections onto $C_3^2$. Each pair spans a unique two-dimensional space over $\mathbb F_3$, which contains exactly six unordered pairs of distinct lines. Removing every such space containing a discarded pair still costs $o(X)$. The missing theorem is that the remaining pairs have main term $3X/(8\pi^2)$ on $X<d\le2X$. The full Cohen–Lenstra conjecture also requires the other finite odd prime-power groups. [Registered problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Surjection-moment reduction](RankSliceMoments.md)

Syxtek (GitHub **Atlascassiel**), with Codex. The lattice method comes from D. R. Heath-Brown and Lillian B. Pierce. This argument applies it after separating ramified and split common factors and retaining the common generator coordinate. Other work on this conjecture includes perturbedmuffin’s first-moment contribution and xor2k’s reduction. [Earlier contributors and first-moment work](QuadraticExcessFirstMoment.md) · [Standalone Activity draft](CommonFactorCollisionActivity.txt)
