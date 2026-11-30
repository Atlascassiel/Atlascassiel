# A bounded integer test for the exact Cohen–Lenstra frequencies

I obtained an integer test for the exact Sylow-group indicator in every field. It works for every odd prime $p$ and every finite abelian $p$-group $G$. A trace enumeration recovers the required numbers of classes. A second method computes them by lifting quadratic roots and reducing binary forms. I also proved that small primitive generator coordinates can be removed from each test with an error tending to zero. The remaining question is how often the resulting bounded test returns one. [Registry's exact Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CohenLenstraHeuristics.lean) · [Coordinate bounds and the removed fields](GeneratorCoordinateDistribution.md)

## Which levels determine a target?

Write the target as $G=\bigoplus_i C_{p^{e_i}}$ and let $e=\max_i e_i$, with $e=0$ for the trivial group. For negative fundamental discriminant $-d<-4$ and odd $k\ge3$, let $M_k(d)$ count inverse pairs of nonidentity ideal classes killed by $k$. Put $T_j(d)=1+2M_{p^j}(d)$. The exact indicator is one if and only if

$$
T_j(d)=p^{\sum_i\min(j,e_i)}\qquad(1\le j\le e+1).
\tag{1}
$$

To see this, $T_j/T_{j-1}$ is $p$ to the power of the number of cyclic factors of the field's $p$-Sylow subgroup with exponent at least $p^j$, with $T_0=1$. The test at $e+1$ rules out any longer cyclic factor. For example $C_3$ and $C_9$ both have $T_1=3$. At $j=2$ their counts are 3 and 9. For the exceptional fields $d=3,4$ the class group is trivial. Each negative fundamental discriminant corresponds to a unique squarefree radicand in the registry's sample. Thus the average of (1), with those two fields included, equals the target frequency at every cutoff. The finite-group and field-profile implication was checked earlier in Lean. [Group profile theorem](TorsionProfiles.lean) · [Bounded criterion for the original frequency](ExactProfileCriterion.lean)

## An integer trace enumeration

For a dyadic interval $X<d\le2X$, take $2\le a\le\sqrt{2X/3}$ and positive $x$ with $4a^k-x^2>X$. The squarefree part of $4a^k-x^2$ determines the quadratic field. Recover its positive absolute discriminant $d$ and require $4a^k-x^2=d y^2$ with $y$ a positive integer. Keep only $d$ in the interval.

Use the integer least-ideal test given for cubes, with one change. Put $r=\gcd(a,d)$ and divide the trace and the imaginary coordinate by $r^{(k-1)/2}$. With $u=x/r^{(k-1)/2}$, $v=y/r^{(k-1)/2}$ and $\tau=d\bmod2$, require $r$ squarefree, $\gcd(r,a/r)=1$, and $h=(u-\tau v)/2$ integral with $\gcd(h,v)=\gcd(v,a)=1$. Take the absolute centered residue $i$ of $2h v^{-1}+\tau\bmod 2a$, where the inverse is taken modulo $a$ before multiplying the residue by two. Accept if $0<i<a<c$ for the integer $c=(i^2+d)/(4a)$.

The proof is ideal factorization. A primitive least-norm ideal of norm $a$ decomposes as $I=BS$ into ramified and split parts, with $N(B)=r$, $B^2=(r)$ and $N(S)=a/r$. Dividing a generator of $I^k$ by $r^{(k-1)/2}$ gives a generator $\beta=h+v\omega$ of the primitive ideal $BS^k$, where $\omega=(\tau+\sqrt{-d})/2$. Conversely its norm $r(a/r)^k$ and the coprimalities force exactly this factorization. The ideal $(a,\beta)=I$ and its reduced form are recovered by the displayed inverse. A nonidentity class killed by odd $k$ differs from its inverse. Its unique reduced form up to inverse, followed by the positive choices of $x,y$, gives one accepted trace. Thus the count at $d$ is exactly $M_k(d)$, including classes of order properly dividing $k$. [Cube test with proof at ramified primes](CubicPairDivisorCount.md) · [All-odd-order trace enumeration](check-critical-torsion-norms.gp)

For any odd prime $p$, applying the coprime-coordinate signed-divisor count to $a^p,b^p$ counts unordered distinct inverse pairs. Call that count $\mathcal D_p(X)$. Also let $E_p(X)=\sum_{X<d\le2X}2M_p(d)$ over the fundamental discriminants. Then

$$
\sum_{X<d\le2X}\#\operatorname{Sur}(\mathrm{Cl}(-d),C_p^2)
=8\mathcal D_p(X)-(p-3)E_p(X).
$$

Indeed, for $T=1+2M_p(d)$ the two terms on the right give $(T-1)(T-3)-(p-3)(T-1)=(T-1)(T-p)$. The subtraction removes dependence within a single line when $p>3$. Formula (1) directly addresses bounded point probabilities independently of any moment estimates.

## Computing all levels with a quadratic root lift

Enumerate inverse pairs of reduced forms $(a,b,c)$ by $0\le b\le a\le c$ and $4ac-b^2=d$. Include the principal pair $(1,\tau)$. A boundary form may be its own inverse. Under an odd power such a nonprincipal class of order two never reaches the principal pair.

For a label $(a,b)$ write $t=(b-\tau)/2$, $r=\gcd(a,d)$, $s=a/r$ and $P(t)=t^2+\tau t+(d+\tau^2)/4$. To apply an odd exponent $k$, compute the root $U$ of $P$ modulo $s^k$ that lifts $t\bmod s$. The derivative $2t+\tau$ is coprime to $s$ since $s$ consists of split primes prime to $d$. At a split two the derivative is odd. Newton's update $U\gets U-P(U)/P'(U)$, using a modular inverse, doubles the valid modulus exponent each time. Impose $T=t\bmod r$ and $T=U\bmod s^k$ by the Chinese remainder theorem. If $s=1$ only the first condition is needed. With $H=r s^k$ reduce the positive form

$$
\left(H,\ 2T+\tau,\ P(T)/H\right).
$$

It represents the inverse orbit of the $k$th power. The lifted simple root at each split prime specifies the original prime ideal to the required power. Retaining each original ramified prime once gives the primitive representative $BS^k$. To reduce the form, center its middle coefficient modulo twice the leading coefficient. If the last coefficient is smaller than the first, exchange them and negate the middle coefficient. Each exchange strictly decreases the positive leading coefficient. Taking the absolute value of the final middle coefficient gives the inverse orbit. [Newton and reduction identities in Lean](OddPowerRootLift.lean)

Compute this map once with $k=p$. After $j$ iterations, let $n_j$ be the number of inverse orbits that reached the principal orbit, including the principal orbit itself. Then $T_j=2n_j-1$. This procedure uses integers of size governed by $p$ at a single step and reuses the same map for all required levels. [Integer implementation and independent PARI comparison](check-odd-power-profiles.gp)

## Verification

For all 1,215 fields with $4<d\le4000$, the integer map agreed with PARI form composition on 53,348 powers at primes $3,5,7,11$. These included 12,584 powers with a ramified prime in the input norm and 22,684 with even input norm. Every kernel size through level four agreed with independently computed class-group invariant factors. For each prime I also compared the six exact shapes $1,C_p,C_p^2,C_{p^2},C_{p^2}\times C_p,C_{p^3}$ field by field. Five further fields through $d=89923$ gave 1,300 more power comparisons at primes through 17 and matching kernels through level six.

In eight trace tests the orders were $3,5,7,9,15,25,27$, including two different ranges at nine. All 805 marks agreed with independent form powers. The restrictions on norm in the larger-exponent tests are explicit in the code. For instance, at $d=3299$ the 3-primary group is $C_9\times C_3$ and (1) gives $9,27,27$. At $d=3896$ it is $C_3^2$ and the two tests give $9,9$. The class-group types and these kernel counts are exact finite results. The distribution of the indicator in (1) is open. [Trace checks](check-critical-torsion-norms.gp) · [Power and shape checks](check-odd-power-profiles.gp)

Syxtek (GitHub **Atlascassiel**). The method uses Gauss reduction, elementary lifting of simple roots, and the classification of finite abelian groups. PARI/GP supplied independent checks of forms, ideal powers, and class groups.
