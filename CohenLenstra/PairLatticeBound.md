# A stronger cutoff for pairs of independent 3-classes

I proved that pairs whose least ideal norms have product at most $X^{5/6-\delta}$ contribute $o(X)$ to the second 3-rank moment, for each fixed $0<\delta<5/6$. This is over **all** imaginary quadratic fields with $X<d\le2X$, where $-d$ is the fundamental discriminant. The previous signed-divisor argument reached $X^{4/5-\delta}$. The new estimate also gives a distinct-field asymptotic for larger norm intervals in Hough's subfamily. The main term for the pairs above the new cutoff remains open. [Exact divisor count and predicted limit](CubicPairDivisorCount.md) · [Earlier short-pair bound](CriticalTorsionNorms.md)

A later rescaling also bounds independent pairs with large shared norm factors, including pairs above this product cutoff. The refined estimate retains the common divisor of the generator coordinates. [Shared-factor theorem and exact examples](CommonFactorCollision.md)

## The estimate

Let $P(X,H)$ count unordered pairs of distinct order-three lines with product of least ideal norms at most $H$, summed over the fields in the interval. A line contains two inverse nonidentity classes. For $X\ge 2$, $H\ge 1$ and every $\epsilon>0$,

$$
P(X,H)\ll_\epsilon X^\epsilon
\left(\frac{H^{3/2}}{X^{1/3}}+\frac{H^3}{X^{3/2}}\right).
\tag{1}
$$

The eight ordered independent vector pairs from each such label give the same bound up to a constant. At $H=X^{5/6-\delta}$ the two exponents on $X$ are $11/12-3\delta/2$ and $1-3\delta$ before allowing $\epsilon$. One can discard every plane containing any such pair. Each pair spans one plane and a plane has just six unordered line pairs. After this removal, the outstanding dyadic estimate for the unordered count is still $3X/(8\pi^2)$.

The proof adapts the lattice counting method of D. R. Heath-Brown and Lillian B. Pierce. Their Proposition 4.2 treats a common norm window and coprime norms in its lattice estimate. Here the two norm ranges can differ. I keep pairs of norms sharing arbitrary factors, including ramified primes, and use the uniqueness of the fundamental discriminant to remove a common factor from the two generator coordinates. The treatment of a prime with no admissible slope matters even for actual reduced ideals. Heath-Brown's earlier work already gives the exponent $9/10-\epsilon$ for a lower count of quadratic fields with class number divisible by three. [Heath-Brown and Pierce, Section 4](https://arxiv.org/pdf/1409.3177) · [Heath-Brown, *Quadratic class numbers divisible by 3*](https://doi.org/10.7169/facm/1229618751)

## From a marked pair to congruences

Fix an odd integer $k\ge3$. Choose two different inverse pairs of nonidentity classes killed by $k$. Their primitive least-norm representatives have norms $a,b\le\sqrt{2X/3}$. A choice of sign and conjugation gives unique positive traces $x,u$ and positive imaginary coordinates $y,z$ in

$$
x^2+dy^2=4a^k,\qquad u^2+dz^2=4b^k.
$$

Put $t=\gcd(y,z)$, $m=y/t$, $n=z/t$ and $f=nx-mu$. Then $\gcd(m,n)=1$ and

$$
f(nx+mu)=4(n^2a^k-m^2b^k)\ne0.
\tag{2}
$$

In the zero case the generators differ by a rational scalar after orientation. Comparing prime ideal valuations, the ramification indices one and two are coprime to $k$, so that scalar is a rational $k$th power. The original classes would be equal up to inversion. For fixed $a,b,m,n,f$, equation (2) determines both traces. The squarefree part of $4a^k-x^2$ then determines the unique possible field, including its fundamental discriminant and the scale $t$. In particular the count pays no extra factor for $t$. [Detailed reconstruction](CubicPairDivisorCount.md)

Since $m\mid y$ and $n\mid z$, the necessary congruences are

$$
f^2\equiv4n^2a^k\bmod m,\quad
f^2\equiv4m^2b^k\bmod n,\quad
4(n^2a^k-m^2b^k)\equiv0\bmod |f|.
\tag{3}
$$

Below, $\operatorname{rad}_o(t)$ is the product of the distinct odd primes dividing the nonzero integer $t$. It equals one when there are none. Dropping the restrictions at two enlarges the upper bound. [Lean proof of the three integer divisibilities](PairLatticeCongruences.lean)

## A rectangular lattice bound

Suppose $a\le A,\ b\le B,\ m\le M,\ n\le N,\ 0<|f|\le K$. Take these positive upper bounds to be at least one and at most a fixed power of $X$. The number of admissible labels is

$$
\ll_{k,\epsilon}X^\epsilon
\left(AB(MN)^{1/k}+MNK+BM+AN\right),
\tag{4}
$$

where the implicit constant may also depend on the fixed polynomial range.

If both $m,n$ are perfect $k$th powers, they have at most $(MN)^{1/k}$ choices. For each fixed $a,b,m,n$, the nonzero right side of (2) has $O_{k,\epsilon}(X^\epsilon)$ signed divisors. This accounts for the first term. We now count all other coordinate ratios.

**The local lattices.** Fix $m,n,f$, and take any odd prime $q\mid mnf$. If $q\mid m$, the possible $a\bmod q$ are the at most $k$ roots of the first congruence in (3), since $q\nmid n$. This gives affine vertical lines. If also $q\mid f$, their sole residue is $a=0\bmod q$. The same argument with $n$ gives horizontal lines. If $q\mid f$ and $q\nmid mn$, the remaining congruence is homogeneous. Nonzero solutions lie on lines $b=s a$ with $m^2s^k=n^2\bmod q$. If there are no slopes, the origin is still a solution and imposes $a=b=0\bmod q$. If there are slopes, their union already contains the origin. The argument also applies to primes dividing $k$. [Lean characterization of the homogeneous locus](PairLatticeCongruences.lean)

Combine the local choices by the Chinese remainder theorem. There are $O_{k,\epsilon}(X^\epsilon)$ affine lattices per $m,n,f$, since $k^{\omega(mnf)}\ll_{k,\epsilon}X^\epsilon$. Each underlying lattice has determinant at least $\operatorname{rad}_o(mnf)$: a line has index $q$ and an isolated origin has index $q^2$. Every difference vector $(i,j)$ in this lattice satisfies

$$
\operatorname{rad}_o(m)\mid i,\qquad
\operatorname{rad}_o(n)\mid j,\qquad
\operatorname{rad}_o(f)\mid n^2 i^k-m^2 j^k.
\tag{5}
$$

For $q\mid f$ on a homogeneous line this follows by subtracting two points on the line; the origin-only case gives both coordinates zero. At $q\mid m,f$ the vertical line has $i=0\bmod q$ and $m=0\bmod q$, which gives the last divisibility as well. This covers overlapping moduli without assuming $\gcd(a,b)=1$.

**Two divisor estimates.** Uniformly for $0<|D|\le X^C$, the number of $h\le X^C$ with $\operatorname{rad}_o(h)\mid D$ is $O_{\epsilon,C}(X^\epsilon)$. Apply the elementary bound $1_{h\le X^C}\le (X^C/h)^\sigma$ and take the product of $(1-q^{-\sigma})^{-1}$ over $q\mid 2D$. For any fixed small $\sigma,\eta>0$ this product is $O_{\sigma,\eta}(|2D|^\eta)$, by separating the finitely many primes with $(1-q^{-\sigma})^{-1}>q^\eta$. Choose $\sigma,\eta$ small enough. Also,

$$
\sum_{m\le M,\ n\le N,\ 1\le |f|\le K}
\frac{1}{\operatorname{rad}_o(mnf)}\ll_{\epsilon,C}X^\epsilon.
$$

Indeed at a product $h=mn|f|$ there are at most $2d_3(h)$ choices, where $d_3$ counts ordered factorizations into three factors. Use $d_3(h)\ll_\eta h^\eta$. The series $\sum_{h\ge1} h^{-\sigma}/\operatorname{rad}_o(h)$ converges for each fixed $\sigma>0$ by its Euler product. These arguments absorb bounded changes of $\epsilon$ throughout.

**Counting short lattice vectors.** Measure a vector by $\rho(i,j)=((i/A)^2+(j/B)^2)^{1/2}$. For an underlying lattice of determinant $D_\Lambda$, let $\lambda$ be the least positive such length. Its translate has $O(1+AB/D_\Lambda+1/\lambda)$ points in the norm rectangle. After scaling the rectangle to a unit square, rows parallel to a primitive shortest vector have spacing $D_\Lambda/(AB\lambda)$, and neighboring points in a row have spacing $\lambda$. If $\lambda$ exceeds the diameter there is at most one point. Otherwise multiplying the two row bounds gives the estimate.

Put $S=AB$ and $Q=MNK$. Summing the constant term costs $O(X^\epsilon Q)$; the determinant term costs $O(X^\epsilon S)$ by the divisor estimate. For $\lambda\ge\sqrt{Q/S}$, the last term sums to $O(X^\epsilon\sqrt{QS})$. For smaller $\lambda$ select one shortest vector per lattice. If $ij\ne0$, (5) allows only $O(X^\epsilon)$ choices of $m,n$ for each vector. Then $n^2i^k-m^2j^k\ne0$: otherwise the rational number $(m/n)^2$ is a $k$th power, forcing both coprime $m,n$ to be $k$th powers because $k$ is odd. So (5) also allows $O(X^\epsilon)$ choices for $f$. For vectors with both coordinates nonzero and $\rho\le R$, the number of vectors is $O(ABR^2)$, even when one side is below one. Summing $1/\rho$ in dyadic ranges up to $\sqrt{Q/S}$ costs $O(\sqrt{QS})$.

If $i=0,\ j\ne0$, there are at most $M$ choices for $m$, then $O(X^\epsilon)$ choices for $n,f$ since the last integer in (5) is $-m^2j^k\ne0$. Summing $1/\rho=B/|j|$ costs $O(X^\epsilon BM)$. The other axis costs $O(X^\epsilon AN)$. The selected vectors in these sums have polynomially bounded coordinates by the cutoff on $\rho$. Finally $\sqrt{QS}\le (Q+S)/2$. This proves (4).

For (1), use dyadic norm boxes with upper endpoints $A,B$. In a nonempty box take $M=2A^{3/2}/\sqrt X,\ N=2B^{3/2}/\sqrt X$ and $K=2(NA^{3/2}+MB^{3/2})$. These bounds follow directly from the two norm equations. Here $BM+AN\ll MNK$. The first term of (4) is $O((AB)^{3/2}X^{-1/3})$ and $MNK=O((AB)^3X^{-3/2})$. Boxes meeting $ab\le H$ have endpoint product at most $4H$, and there are $O(\log^2(2X))$ boxes. This proves (1).

## Consequences for distinct fields

I later proved the norm-interval count on the full family, with any fixed finite set of splitting conditions. The proof counts generators of cubes by their conductor and uses (1) here to pass from lines to fields. [Full-family count and its constant](CubicConductorLaw.md)

- For fixed $4^{-1/3}<c\le1$, the earlier exact asymptotic counts $\asymp_c X^{5/6}$ fields having a critical order-three class of norm at most $cX^{1/3}$. In almost every such field, every independent order-three class has least norm greater than $X^{4/9-\delta}$ for each fixed $\delta>0$. Equation (1) at $H=cX^{1/3+4/9-\delta}$ makes both errors $o(X^{5/6})$. This strengthens the exponent $2/5$ in the earlier separation. [Critical-field count](CriticalTorsionNorms.md)
- The same separation holds for almost every field in the **whole conductor-one family**, where the least ideal has a cube generator of raw imaginary coordinate one. To see it for $0<\delta<1/9$, first retain marked norms at most $X^{1/3+\eta}$ with $0<\eta<\min(\delta,1/9-\delta)$. The tail estimate in the conductor-one count discards $O(\sqrt X+X^{5/6-\eta/2})$ fields. Apply (1) to the retained norm and $X^{4/9-\delta}$. The retained mark itself is below the second cutoff; almost every field has exactly this one line below it. [Full conductor-one asymptotic and tail](GeneratorCoordinateDistribution.md)
- In the subfamily $-d=-4n$ with squarefree $n=2\bmod4$, fix $0<\lambda<\mu$ and $1/3<s<2/5$. The number of **distinct fields** in $X<d\le2X$ with an order-three class of least norm in $[\lambda X^s,\mu X^s]$ is asymptotic to $3(\sqrt2-1)(\mu-\lambda)X^{1/2+s}/\pi^3$. Hough's Theorem 2.1 gives this main term for marked inverse pairs. Equation (1) bounds repeated-field excess by $O_\epsilon(X^{3s-1/3+\epsilon}+X^{6s-3/2+\epsilon})$, which is smaller on the stated range. Almost every such field has no other line with least norm at most $X^t$ for fixed $t<2(1-s)/3$. This follows on applying (1) with product cutoff $\mu X^{s+t}$. [Hough's theorem](https://arxiv.org/pdf/1005.1458) · [Derivation of the constant](CriticalTorsionNorms.md)

## Exact checks

The field of discriminant $-6583$ has two lines of equal least norm 28 with reduced coordinates $m=1,n=3$ and signed divisor $f=686$. At $q=7$, a slope would satisfy $s^3=2\bmod7$; the nonzero cubes modulo seven are $1,6$. Both norms vanish modulo seven. A procedure that rejects a prime whenever slopes are absent loses this genuine pair.

The finite local test compared 2,873,184 residue pairs to the complete union of affine lines and isolated origins. It covered 824 origin-only systems and 544 systems with overlapping moduli. A separate CRT and rectangle test checked 621 parameter boxes, all 689 resulting affine lattices, all 8,888 surviving points in the boxes and every shortest-vector computation against exhaustive search. [Exact local tests](check-pair-lattices.py)

The independent quadratic-form check covered 1,614 actual unordered pairs at three over four intervals, plus 112 pairs of inverse orbits at five. Among the pairs at three, 659 had a common norm factor, 531 had a ramified prime in a norm, and 27 encountered an origin-only prime. The forms and class-group sizes came from separate algorithms. Lean checks the signed-divisor congruences, the description of the homogeneous locus over a field, and the identity for differences on one line. The lattice summation and limiting arguments are proved here in prose. [Field computations](check-odd-power-profiles.gp) · [Lean lemmas](PairLatticeCongruences.lean)

Syxtek (GitHub **Atlascassiel**). I adapted the arithmetic lattice method of Heath-Brown and Pierce and used Hough's individual-ideal equidistribution for the last field count. The root conjecture and the leading term of the surviving divisor sum remain open.
