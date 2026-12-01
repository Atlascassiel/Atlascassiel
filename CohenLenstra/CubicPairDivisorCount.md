# An integer divisor count for the second 3-rank moment

I reduced the remaining two-generator average at 3 to a finite sum over ordinary integer divisors. Its inputs are two ideal norms and two coprime positive integers. The code recovers the discriminant from each candidate. All acceptance tests use integer arithmetic. In the interval $30000<d\le60000$ it recovered exactly the same 462 unordered pairs of distinct order-three lines as Gauss composition. That gives 3,696 ordered independent pairs. The missing theorem is the asymptotic for this divisor sum. [Runnable implementation](check-critical-torsion-norms.gp) · [Short-ideal bounds and distinct-field asymptotic](CriticalTorsionNorms.md)

## The remaining limit

The same local ideal test works for every odd exponent. For all odd primes this also gives an exact indicator for a prescribed Sylow group and an explicit correction for dependent pairs on an order-$p$ line. [Odd-power tests and correction](OddTorsionTraceProfiles.md)

Let $\mathcal D(X)$ be the number of accepted labels in the sum below. For $X>4$ one has the exact identity

$$
8\mathcal D(X)=
\sum_{\substack{X<d\le2X\\-d\ {\rm fundamental}}}
\#\operatorname{Sur}(\mathrm{Cl}(-d),C_3^2).
\tag{1}
$$

Here $\mathrm{Cl}(-d)$ is the ideal class group of the imaginary quadratic field of discriminant $-d$. An *order-three line* consists of its two inverse order-three classes together with the identity. Given any two distinct lines, there are two ways to order them and two choices of nonidentity element on each. This explains the factor eight. The finite abelian group structure theorem identifies the resulting count with the number of surjections in (1).

There are asymptotically $3X/\pi^2$ fields in the dyadic interval. Hence the desired mean number of surjections tends to one exactly when

$$
\mathcal D(X)\sim\frac{3X}{8\pi^2}.
\tag{2}
$$

This equivalence holds for the usual cutoff $d\le X$ as well. Subtract consecutive dyadic endpoints in one direction. In the other, sum the dyadic estimates down from $X$, using the geometric series to bound the total error and retaining the finite initial range. The moment approach to the original conjecture also requires other targets. [Full statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Degree-nine field formulation](NonicSecondMoment.md)

## Computing a label

1. Take $2\le a\le b\le\sqrt{2X/3}$ and coprime $m,n\ge1$ with $m^2(X+1)\le4a^3$ and $n^2(X+1)\le4b^3$ for integer $X$. For real $X$ use $\lfloor X\rfloor+1$ in these two inequalities.
2. Form $R=4(n^2a^3-m^2b^3)$. Skip $R=0$. For each signed divisor $f$ of $R$ for which $g=R/f$ is positive, keep only positive integer traces
   $x=(g+f)/(2n)$ and $u=(g-f)/(2m)$.
3. Require $w=(4a^3-x^2)/m^2$ to be a positive integer. Write $s$ for its squarefree part. Put $d=s$ if $s=3\bmod4$, and $d=4s$ otherwise. Keep the label if $X<d\le2X$ and $w=d t^2$ for a positive integer $t$. The full imaginary coordinates are $y=tm$ and $z=tn$. Equation (3) below gives $u^2+d z^2=4b^3$.
4. Apply the integer test in the next section to $(d,a,x,y)$ and $(d,b,u,z)$. If both pass, their positive form coefficients are $i,j$. Keep only $(a,i)<(b,j)$ in lexicographic order. Each surviving label contributes one to $\mathcal D(X)$.

Indeed, the two norm equations for a pair of marks imply, after dividing out $t=\gcd(y,z)$,

$$
(nx-mu)(nx+mu)=4(n^2a^3-m^2b^3).
\tag{3}
$$

Sign and conjugation give one positive-trace, positive-coordinate generator for each inverse pair. Zero on the right would make the two generators rational multiples after this orientation. Comparing ideal valuations, using that the ramification index in a quadratic field is one or two, shows that the classes would be equal up to inversion. Conversely, once the norm pair, coprime coordinates and signed divisor are fixed, the traces are fixed. There is just one possible fundamental discriminant since the squarefree part fixes the quadratic field. This also fixes $t$. The two reduced form coefficients and the ordering in step 4 eliminate all remaining duplications. [Detailed nonzero argument](CriticalTorsionNorms.md) · [Signed-divisor injection in Lean](PrimeTraceCollisions.lean)

## An integer test for the least ideal

To process $(d,a,x,y)$, require $x^2+d y^2=4a^3$. Let $r=\gcd(a,d)$, $\tau=d\bmod 2$, and require that $r$ is squarefree, $\gcd(r,a/r)=1$, and $r\mid x,y$. Form $v=y/r$ and $h=(x/r-\tau v)/2$. Require $h$ integral and $\gcd(h,v)=\gcd(v,a)=1$. Take $j=h v^{-1}\bmod a$ and let $i$ be the absolute value of the centered residue of $2j+\tau\bmod 2a$. Accept exactly if

$$
0<i<a,\qquad c=(i^2+d)/(4a)\text{ is an integer},\qquad a<c.
$$

For the proof, put $\omega=(\tau+\sqrt{-d})/2$. A primitive ideal of norm $a$ has factorization $I=BS$, where $B$ is its ramified part of squarefree norm $r$ and $S$ contains split primes of norm product $a/r$ overall. The two parts are coprime. Since $B^2=(r)$, a generator $\alpha$ of $I^3$ has $\beta=\alpha/r$ generating $BS^3$. This is a primitive ideal. Thus $\beta=h+v\omega$ has coprime coefficients. Reducing its norm modulo $v$ gives $h^2$, so $v$ is coprime to $N\beta=r(a/r)^3$ and to $a$.

Conversely these coprimalities and the norm $r(a/r)^3$ force $(\beta)$ to contain the ramified primes of $r$ exactly once. Every prime dividing $a/r$ splits. Primitivity excludes inert primes and simultaneous conjugate split factors. All split exponents are multiples of three. Factoring the ideal thus gives $\beta$ the required shape $BS^3$ and $I=(a,\beta)=BS$. Because $v$ is invertible modulo $a$, the latter ideal is $(a,j+\omega)$. Its two inverse forms have middle coefficients congruent to $\pm(2j+\tau)$ modulo $2a$. Gauss reduction gives one representative with $0<i<a<c$ for each inverse pair of nonidentity odd-order classes. Boundary forms represent classes of order dividing two. A strictly reduced form with $a>1$ represents a nonprincipal class, which here must have order three. This proves the test at every prime, including ramified two.

## A smaller part of the sum to estimate

Using the residue restrictions on the two norms, I strengthened the product cutoff to $X^{5/6-\delta}$. [Lattice bound for the same divisor sum](PairLatticeBound.md)

For fixed $a,b,m,n$ the integer $R$ has polynomial size in $X$, so there are $O_\epsilon(X^\epsilon)$ possible signed divisors. At most $O(L(1+\log(2L))^3)$ positive quadruples have $abmn\le L$, by summing the divisor bound for four factors on average. Consequently for every fixed $\delta>0$, removing all labels with

$$
abmn\le X^{1-\delta}
$$

changes $\mathcal D(X)$ by $o(X)$. In terms of the original imaginary coordinates, $mn=yz/\gcd(y,z)^2$. Their norm bounds give $mn\le4(ab)^{3/2}/(X\gcd(y,z)^2)$. This contains the earlier removal $ab\le X^{4/5-\delta}$ and also allows larger norm products when the coordinates share a large factor.

One may remove every two-dimensional subspace having **any** pair meeting the displayed removal test. Such a subspace has four lines and six unordered line pairs. Each removed pair determines its unique plane. Thus this stronger removal discards at most six times the number of small labels. The remaining sum in (2) still needs an arithmetic estimate of its leading constant.

## Example and independent checks

At $X=30000$ take $a=20,b=24,m=n=1$. Then $R=-23296$. The divisors $f=-128$ and $g=182$ give $x=27$, $u=155$ and $d=31271$. The integer test returns $i=13$ and $j=11$. Direct Gauss composition gives two different order-three lines with these reduced forms.

| $X$ | Unordered line pairs | Ordered independent pairs | Pairs with a ramified prime in a norm | Pairs with equal least norms | Pairs with $\gcd(y,z)>1$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 | 0 | 0 | 0 | 0 | 0 |
| 4,000 | 18 | 144 | 3 | 1 | 2 |
| 12,000 | 132 | 1,056 | 37 | 1 | 19 |
| 30,000 | 462 | 3,696 | 159 | 5 | 110 |

I compared the complete lists of discriminants and both reduced form labels in all four runs. They agreed with independently enumerated forms raised to the third power. Each list size was divisible by six, as counting planes requires. The computation establishes finite identities. Equation (2) is open. [PARI/GP code, including both enumerations](check-critical-torsion-norms.gp)

Syxtek (GitHub **Atlascassiel**). The proof uses Gauss reduction and unique ideal factorization. The earlier prime-norm trace argument supplied the signed-divisor identity. I removed the common coordinate factor and worked out the integer tests and the remaining cutoff for the two-generator count. [Earlier trace argument](PrimeNormConductors.md)
