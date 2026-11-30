# Which pairs of small ideals can contribute to the second 3-rank moment?

I proved that pairs of independent 3-torsion classes with product of least ideal norms at most $X^{4/5-\delta}$ contribute $o(X)$ over imaginary quadratic fields with $X<|D|\le 2X$, for each fixed $\delta>0$. The predicted total is asymptotic to the number of fields in that interval. Its main term must therefore come from pairs above this cutoff if the moment prediction holds. I also counted the distinct fields that have an ideal class of given odd order at the smallest possible norm scale. The full Cohen–Lenstra distribution and the contribution of the larger pairs remain open. [Exact target](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Equivalent twist estimate for the moment](QuadraticTwistEnergy.md)

## A bound for two classes in the same field

The same argument gives an exact integer divisor count for the full rank-two contribution, including all larger pairs. It also removes every plane with a pair whose norms times the reduced generator coordinates are sufficiently small. [Integer tests and precise limit](CubicPairDivisorCount.md)

Write $-d$ for a negative fundamental discriminant, $X<d\le 2X$. For an ideal class $C$, let $a(C)$ be the least norm of a nonzero integral ideal in $C$. Its inverse has the same least norm. Fix an odd integer $k\ge3$. Count ordered pairs of nonidentity classes $C,E$ killed by $k$ with $E\notin\{C,C^{-1}\}$. For $H\ge1$ the number with $a(C)a(E)\le H$, summed over these fields, is

$$
\ll_{k,\epsilon} X^{-1+\epsilon}H^{1+k/2}.
\tag{1}
$$

One can also impose $a(C)\le A$ and $a(E)\le B$ and use $H=AB$. At $k=3$ the pairs counted in (1) are precisely ordered independent nonzero vectors in the 3-torsion. With $T_d=|\mathrm{Cl}(-d)[3]|$, a field contributes $(T_d-1)(T_d-3)$ before imposing the norm cutoff. This also counts surjections from its class group to $C_3^2$. Taking $H=X^{4/5-\delta}$ in (1) bounds the excluded count by $O_\epsilon(X^{1-5\delta/2+\epsilon})$ for $0<\delta<4/5$. The assertion concerns the unbounded moment used in the proof approach. Pointwise convergence of group frequencies alone does not supply uniform integrability.

Choose primitive least-norm ideals $I,J$ representing the two classes, of norms $a,b$. Primitive means that the ideal has no rational integer factor greater than one. Each norm is at most $\sqrt{2X/3}$ by reduction of positive binary quadratic forms. Write generators of $I^k,J^k$, allowing sign and conjugation, with positive traces $x,u$ and positive imaginary coordinates $y,z$. They give

$$
x^2+dy^2=4a^k,\qquad u^2+dz^2=4b^k.
$$

A zero trace or imaginary coordinate would make the principal ideal invariant under conjugation. Unique factorization of ideals would then make the original class its own inverse, which excludes a nonidentity class of odd order. There are at most four choices of orientations for the pair of classes after normalizing the traces. The identity

$$
(zx-yu)(zx+yu)=4(z^2a^k-y^2b^k)
\tag{2}
$$

has nonzero right hand side. Indeed, in the zero case $zx=yu$, so the two generators differ by the rational factor $z/y$ after the chosen orientations. Then $J^k=(z/y)I^k$. At each rational prime its ramification index is either one or two. Since $k$ is odd, the exponent of the rational number $z/y$ at each prime is divisible by $k$. Thus $z/y=t^k$ for a positive rational $t$ and $J=(t)I$. The original classes were equal or inverse.

For fixed $a,b,y,z$, each signed divisor on the left of (2) determines both traces and then $d$. The right hand side is an integer of polynomial size in $X$, so the divisor bound gives $O_{k,\epsilon}(X^\epsilon)$ choices. An ideal with a prescribed $k$th power is unique. The two imaginary coordinates admit at most $4(ab)^{k/2}/X$ choices. Summing this over $ab\le H$ costs $O_k(H^{1+k/2}\log(2H))$. One can truncate $H$ at $2X/3$ and absorb the logarithm in $X^\epsilon$. This proves (1). The earlier prime-norm count used the factorization (2). The rational-factor argument treats arbitrary ideal norms, including the zero case of that factorization. Related moment estimates using ideal norm equations appear in Heath-Brown and Pierce. [Checked signed-divisor injection](PrimeTraceCollisions.lean) · [Critical-coordinate and ramified valuation lemmas](CriticalTorsionNorms.lean) · [Prime-norm application](PrimeNormConductors.md) · [Heath-Brown and Pierce](https://arxiv.org/abs/1409.3177)

## How many fields attain the smallest scale?

A further count allows every least ideal norm when the generator has conductor one. It gives the complete limiting distribution of that norm after scaling by $X^{1/k}$. [Full conductor-one count and coordinate bounds](GeneratorCoordinateDistribution.md)

Fix $4^{-1/k}<c\le1$. Let $F_{k,c}(X)$ count **distinct fields** in the same discriminant interval with an exact order-$k$ class of least norm at most $cX^{1/k}$. Define

$$
V_k(c)=\int_{4^{-1/k}}^c
\left(\sqrt{4u^k-1}-\sqrt{\max(4u^k-2,0)}\right)\,du .
$$

Then

$$
F_{k,c}(X)=\frac58\,V_k(c)
\prod_{\ell>2\ {\rm prime}}\left(1-\frac2{\ell^2}+\frac1{\ell^3}\right)
X^{1/2+1/k}
+O_{k,c}\!\left(\frac{X^{1/2+1/k}}{\log X}\right).
\tag{3}
$$

The integral and product are positive. If $c\le 4^{-1/k}$ there are no such classes. For any fixed $b<2/(k+2)$, all but $o(F_{k,c}(X))$ of the fields in (3) have just the marked inverse pair among nonidentity $k$-torsion classes of norm at most $\max(cX^{1/k},X^b)$. At $k=3$ this leaves a gap from the marked norm, of size $X^{1/3}$, to the least norm of an independent class in almost every marked field, for each $b<2/5$. The entire sample in (3) has density zero among all fields in the interval.

**Parameterization.** If $a^k\le X$, then $dy^2\le4a^k$ and $d>X$ force $y=1$. Up to sign and conjugation there is a positive integer $x$ such that $-d=x^2-4a^k$. Conversely, take any positive $a,x$ in the designated range giving a fundamental discriminant. An odd prime dividing both $a,x$ would give a square factor of $d$. If both were even, $-d/4=(x/2)^2-a^k$ would be $0$ or $1$ modulo four, which excludes an even fundamental discriminant. Thus $\gcd(a,x)=1$.

The algebraic integer $\alpha=(x+\sqrt{-d})/2$ has norm $a^k$. The ideals $(\alpha)$ and $(\bar\alpha)$ are coprime since a common prime would divide both the trace and the norm. Every prime dividing $a$ therefore splits, and just one prime ideal above it occurs in $(\alpha)$, with exponent $k\,v_\ell(a)$. It follows that $(\alpha)=I^k$ for a unique primitive ideal $I$ of norm $a$. Any proper divisor $j$ of $k$ satisfies $j\le k/3$. If $I^j$ were principal, its generator would have norm $a^j\le X^{1/3}<d/4$ for large $X$. Such a generator must be rational. This would force $I=\bar I$, impossible for this oriented split factorization with $a>1$. Hence the class has exact order $k$.

For large $X$, $4a^2<d$. The form of $I$ with leading coefficient $a$ and middle coefficient of absolute value at most $a$ is reduced, with last coefficient strictly larger than $a$. Its least positive value is $a$. The boundary case where the middle coefficient has absolute value $a$ would make the class self-inverse. The unique reduced form in each of these classes and the two units $\pm1$ show that a given inverse pair produces just one parameter pair $(a,x)$ with $x>0$. The discriminants $-3,-4$ lie outside all sufficiently large intervals.

**Counting parameter pairs.** Scale $a$ by $A=X^{1/k}$ and $x$ by $B=\sqrt X$. For each $a$, the bounds $X<4a^k-x^2\le 2X$ give the two square roots in $V_k(c)$. Thus the area of the parameter region is $ABV_k(c)$. When $x$ is odd, the signed discriminant is $1$ modulo four. When $x$ is even, its odd-prime squarefreeness must be supplemented by one of two conditions. They are $x=0\bmod4$, $a=1\bmod4$, or $x=2\bmod4$, $a=3\bmod4$. These two conditions each have density $1/16$. Together with $x$ odd this gives $5/8$.

For an odd prime $\ell$, the congruence $x^2=4a^k\bmod\ell^2$ has $\ell^2-\ell$ unit solutions. Indeed, since $k$ is odd, half the units $a$ are squares and each such $a$ gives two roots. When $\ell\mid a$ one needs $\ell\mid x$, giving a further $\ell^2$ solutions. This gives the factor in (3).

For an error bound, impose all square tests at primes up to $M=\eta_k\log X$. Choose a fixed positive $\eta_k$ small enough that the period $Q=16\prod_{2<\ell\le M}\ell^2$ is at most $X^{1/(2k)}$, using the Chebyshev bound on $\sum_{\ell\le M}\log\ell$. In complete $Q$-by-$Q$ squares the Chinese remainder theorem gives the exact local proportions. Each of the two curved boundaries is monotone. The squares that meet the boundary have total area $O_k(Q(A+B)+Q^2)$ and obey the same bound for their integer point count.

A remaining square factor $\ell^2$ has $M<\ell\le \sqrt{2X}$. When $\ell\nmid a$, there are at most two residues for $x\bmod\ell^2$. Their total over this tail is $O(A(B/M+\pi(\sqrt{2X})))=O(AB/\log X)$. When $\ell\mid a$, also $\ell\mid x$. There are $O(AB/M)$ such pairs summed over the tail, by counting multiples starting at one. Extending the finite product to all primes costs $O(AB/M)$. Finally (1), with both norms at most $cA$, bounds the excess from repeated fields by $O_{k,\epsilon}(X^{2/k+\epsilon})$. This proves (3). Applying (1) with cutoffs $cA$ and $X^b$ gives the asserted gap, since $1/k+(1+k/2)b-1/2<1/2+1/k$ for $b<2/(k+2)$.

## Splitting of rational primes in these fields

Pick a field uniformly from (3). At two the limiting probabilities for split, inert, ramification of discriminant valuation two, and ramification of discriminant valuation three are respectively $2/5,2/5,1/10,1/10$. For every odd prime $\ell$ they are

| Behavior at $\ell$ | Limiting probability |
| --- | --- |
| Split | $\ell^2/(2(\ell^2+\ell-1))$ |
| Inert | $\ell^2/(2(\ell^2+\ell-1))$ |
| Ramified | $(\ell-1)/(\ell^2+\ell-1)$ |

To see the signs, sum the Legendre symbol of $x^2-4a^k$ over $a,x\bmod\ell$. Each $a\ne0$ gives a sum of $-1$ over $x$, while $a=0$ gives $\ell-1$. The $-1$ identity follows by factoring $x^2-v^2=4a^k$ and counting $\ell-1$ ordered nonzero factor pairs. There are $\ell$ zeros modulo $\ell$. Consequently each nonzero sign occurs on $(\ell^2-\ell)/2$ residues modulo $\ell$ in the two variables. Among the $\ell^3$ lifts of zeros to modulus $\ell^2$, discard the $2\ell^2-\ell$ lifts where the square divides the discriminant. Division by the total surviving mass gives the table.

For all primes at most $\eta_k\log X$ the total variation distance from the product of these local laws is $O_{k,c}(1/\log X)$. Here total variation is the largest difference in probability for any event determined by these primes. The periodic-box proof above counts an arbitrary union of local residue classes with the same absolute boundary error. Discarding the large square factors and the repeated fields costs the same error independently of that event. Dividing by (3) proves the claim.

## A consequence of Hough's equidistribution theorem

For the subfamily $-d=-4n$ with squarefree positive $n=2\bmod4$, Hough proved equidistribution for **individual primitive ideals** in a range of growing heights. Together with (1) this gives an asymptotic for **distinct fields with a marked class** in a larger norm interval. Fix $0<\lambda<\mu$ and an exponent

$$
\frac1k<s<\min\left(\frac1{k-2},\,\frac3{2(k+1)}\right).
$$

The number of distinct fields from this subfamily in $X<d\le2X$ having an exact order-$k$ class with least norm in $[\lambda X^s,\mu X^s]$ is

$$
\sim \frac{3(\sqrt2-1)}{\pi^3}(\mu-\lambda)X^{1/2+s}.
\tag{4}
$$

Hough's height is $\sqrt n/a$. Set his height scale to $X^{1/2-s}$. His Theorem 2.1 applies at $k=3$, and Theorem 2.2 applies at larger odd $k$ in the stated range. At this height the ideals are reduced. For a fixed $n$, integration of the hyperbolic area $3\,dx\,dy/(\pi y^2)$ across the unit-width strip gives $3(\mu-\lambda)X^s/(\pi\sqrt n)$. To use Hough's product test functions, partition $n/X$ into finitely many intervals, bound the height window on each, and approximate the interval indicators from both sides by smooth functions. All limiting boundary sets have area zero. Then refine the partition. Squarefree $n=2\bmod4$ have density $2/\pi^2$. Integrate $n^{-1/2}$ from $X/4$ to $X/2$ and divide by two to count inverse pairs. The excess from fields with multiple marks is $O_{k,\epsilon}(X^{(k+2)s-1+\epsilon})$ by (1). This is smaller than $X^{1/2+s}$ by the upper bound on $s$. Moreover almost every field in (4) has no further nonidentity $k$-torsion class outside the marked inverse pair with least norm at most $X^t$, for each fixed $t<(3-ks)/(k+2)$, by the same argument with two different cutoffs. [Bob Hough, Theorems 2.1 and 2.2](https://arxiv.org/pdf/1005.1458)

## Exact checks and an example

At $X=30000$, the field of discriminant $-31271$ has two order-three inverse pairs in the critical range. The two equations are $4\cdot20^3-27^2=31271$ and $4\cdot24^3-155^2=31271$. Their least norms are 20 and 24. Thus counting parameter pairs can count a field twice, even at the smallest scale.

I compared the trace construction with an independent enumeration using Gauss composition of all eligible reduced forms. Ten runs, with orders $3,5,7,9,13,15$, agreed on all 1,900 marks and gave 1,886 field occurrences across the runs. In two complete rank-two checks, PARI class-group invariants agreed with the forms for all 4,861 fundamental discriminants. I verified the principal ideal powers for 100 generators in 25 fields with 3-rank at least two. All 1,200 ordered independent pairs satisfied the nonzero factorization and the coordinate bound. At these finite cutoffs 712 of the pairs had norm product at most $X^{4/5}$. The theorem on negligible contribution uses a fixed power saving below that endpoint. I also checked all 909,034 residue pairs in the specified local boxes, including primes dividing $k$. Lean checks the two integer inequalities and the ramified valuation step. The analytic estimates and the ideal argument are proved here in prose. [Reproducible PARI/GP checks](check-critical-torsion-norms.gp) · [Lean lemmas](CriticalTorsionNorms.lean)

For $k=3,c=1$, numerical integration and the Euler product through 100,000 give $0.086290785$ for the leading coefficient. The relative factor omitted from that product is at most $2/100000$. At $X=2^{18},2^{20},2^{22}$ the respective distinct-field counts were 2,824, 8,826 and 28,314. Dividing by $X^{5/6}$ gave $0.086182,0.084839,0.085727$. The height-band checks for (4) found 267 fields from 278 marks at $k=3,s=7/20$, and 134 fields from 135 marks at $k=5,s=2/9$, with $\lambda=1,\mu=2$ in both cases.

Syxtek (GitHub **Atlascassiel**). Hough supplies the individual-ideal equidistribution used in (4). I use classical reduction of quadratic forms, unique factorization of ideals, the elementary square sieve above, and the signed-divisor count to pass to distinct fields and isolate the remaining rank-two average.
