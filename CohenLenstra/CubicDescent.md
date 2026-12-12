# Three projections reach every fixed cutoff below the determinant scale

I subsequently [separated the exact middle-coefficient correction into Fourier modes on a common grid](MiddlePhases.md#what-would-finish-the-moment).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I obtain the signed order-three main term through $B^{3-\varepsilon}$ for each fixed $0<\varepsilon\le1/100$.** For example, take $B^{2.99}$ at $\varepsilon=1/100$. The estimate has a fixed power gap from $B^3$. It does not justify sending $\varepsilon$ to zero with $B$.

The argument cycles through three choices of a coefficient. At each step we solve for that coefficient and count points on lattices. If the relevant points span a plane or a line, we can shorten the vectors and still get an integer for the missing coefficient. Three steps return to the original shape of box at a smaller scale. The cost of these steps cancels against the change of scale. This replaces the count of normal vectors in [the previous estimate](PairedQuotients.md).

This is a written argument using [Carlo Pagano's parametrization and estimates with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). [Five Lean results](CubicDescent.lean) check the projection, scaling, a divisibility lemma and two iteration inequalities. The geometric and analytic estimates await independent review. The [remaining signed sum](#application-and-remaining-sum) still separates this from a second moment calculation, which itself would only address part of the [full Sylow law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

## The auxiliary count

Fix $B$ large, $0<\nu\le1/100$, and put
$$
1\le U\le B,\qquad T=B^{1+\nu}/U,\qquad J=U^2B^{\nu-1},
\qquad TJ=B^{2\nu}U .
$$
Use a fixed constant $C_0\ge1$ on all box bounds. Assume $C_0 J\ge1$, as otherwise the count below is empty. Count signed integer solutions of
$$
j(abc-v^3)=t(aX^3+bY^3+cz^3-3vXYz),\qquad jtabc\ne0,
\tag{1}
$$
with $|j|\le C_0J$, $|t|\le C_0T$. In this part $X$ denotes a frequency coordinate. We allow zeros among $v,X,Y,z$ and allow $abc=v^3$. These conventions matter after shortening.

For $0<\rho\le1$ write
$$
A=B\rho^3,\quad H=U\rho^2,\qquad
\mathcal C(\rho)=B^{2\nu}A^2 U^2 .
$$
Let $F(\rho)$ count (1) with $|a|,|b|,|c|,|v|\le C_0 A$ and $|X|,|Y|,|z|\le C_0 H$. I claim
$$
\boxed{F(1)\ll B^{2+2\nu+o(1)}U^2.}
\tag{2}
$$
We need only scales with $C_0 A\ge1$, so $A\gg1$. At such scales $H$ can be less than one. Write $H_+=1+H$. All parameters have polynomial height. Factors $B^{o(1)}$ below are uniform in the boxes and include divisor bounds, logarithms and fixed constants.

### One step

Fix $t,j,a,b,z$. Equation (1) becomes
$$
P c=G(v,X,Y),\qquad
P=jab-tz^3,\qquad G=jv^3+ta X^3+tbY^3-3tvXYz .
\tag{3}
$$
Take a ratio $0<R<1$. In this step reduce the current bounds for $v,X,Y$ by $R$ and the current bound for $c$ by $R^3$. Keep the other bounds fixed. Write $N$ for the number in any such initial box contained in the $\rho$ box and $N'$ for the number in the shortened box. All boxes are centered at zero before imposing the nonzero restrictions. The estimate we need is
$$
\boxed{N\ll B^{o(1)}\left(\mathcal C(\rho)+
 R^{-2}\big(N'+\mathcal C(\rho)\big)\right).}
\tag{4}
$$
It holds also for either other choice of the eliminated coefficient, permuting the pairs $(a,X),(b,Y),(c,z)$.

The number of fixed lists $t,j,a,b,z$ is
$\ll TJA^2 H_+\ll\mathcal C(\rho)$. When $P=0$, $z\ne0$ and $jab=tz^3$. For fixed $t,z$ this leaves $B^{o(1)}$ triples. For each $X,Y$ the cubic $G=0$ leaves at most three $v$. Allow all $c$. Since $H\gg1$ in this case, this costs
$$
\ll B^{o(1)} T H^3 A \ll B^{o(1)}\mathcal C(\rho).
$$
Assume $P\ne0$ in the lattice arguments. The coefficient $c$ is now determined.

## A cover for a cubic in two variables

Here is an elementary local argument, including primes 2 and 3. A residue ball means a class $r\bmod q^i$ where $q$ is prime and $i\ge0$. For any integer polynomial $f$ of degree at most three, the integers satisfying $q^e\mid f(u)$ can be covered by at most three balls on which **every coefficient** of $f(r+q^i W)$ is divisible by $q^e$.

If all coefficients vanish modulo $q^e$, use the entire line. Otherwise divide out the common power of $q$ and reduce $e$ accordingly. For a polynomial now nonzero modulo $q$, the sharper bound is its degree after reduction. Prove this by induction on the remaining exponent. For a root $r\bmod q$ of multiplicity $m$, the coefficient of $W^m$ in $f(r+W)$ is a unit modulo $q$. Hence the smallest coefficient valuation $b$ of $f(r+qW)$ satisfies $1\le b\le m$. If $b\ge e$, keep the whole residue ball. Otherwise divide by $q^b$ and recurse at exponent $e-b$. The reduced degree is at most $b$, since all terms of degree above $b$ had valuation above $b$. That root therefore contributes at most $m$ balls. The sum of the multiplicities is at most the reduced degree. This also handles constants.

For a homogeneous binary cubic $f_3(x,y)$, use $f(u)=f_3(u,1)$ where $y$ is a unit. Every ball gives a full sublattice $x\equiv r y\bmod q^i$ on which $q^e\mid f_3(x,y)$, **including when $y$ is a nonunit**. Indeed homogenize the coefficientwise identity to evaluate at $x=r y+q^i W$. The [Lean lemma projective_ball](CubicDescent.lean) gives the quotient. Use the other chart with $x$ a unit as well. For $q\mid x,y$ divide both coordinates by $q$ and reduce $e$ by three. At $e\le0$ take the whole lattice. This gives at most $1+6\lceil e/3\rceil$ lattices, including the scaled ones. Intersecting over the prime powers of a nonzero polynomial-size modulus costs $B^{o(1)}$ choices by the divisor bound. In one variable take a dummy second variable and intersect with its zero axis.

**A failed shortcut.** For $f_3=x(x-y)(x-2y)$ every value $f_3(u,1)$ is even, yet $f_3(1,0)=1$. At modulus 128, dividing both coordinates twice by 2 leaves a test modulo 2. The value-only shortcut then admits $(4,0)$, whose value is 64. This is why the ball construction uses coefficients.

## Lattices spanning three dimensions

First take $z\ne0$. Use [the prime-power lattice cover](FrequencyAverage.md#the-normal-congruences) for (3). Only its index assertion is needed here. In detail, the [prime-power construction](FrequencyNorm.md#lattices-for-a-prime-power) gives $P\mid9\gcd(a,b)j^2tz[\mathbb Z^3:\Omega]$. Its proof uses only the nonvanishing of the parameters and the polynomial size of $P$. Replace the gcd by $a$, multiply by $jb$, and use $jab\equiv tz^3\bmod P$. This gives the multiplier $9j^2t^2z^4$, which divides the one below. For each list it covers $P\mid G$ by $B^{o(1)}$ full lattices of index divisible by $V=|P|/h_0$, where
$$
h_0=\gcd(P,9j^4t^6z^{13}).
$$
For a lattice whose points in the current box span three dimensions, the count is $\ll A H^2/V$ by [the box volume estimate](FrequencyNorm.md#the-box-in-each-lattice). Here $H\gg1$.

At fixed $t,z$, $h_0\mid9t^{10}z^{25}$ by multiplying its second gcd argument by $(ab)^4$ and reducing $jab$ to $tz^3$ modulo $h_0$. For each signed value $P/h_0$, the product $jab$ is then fixed and nonzero. The divisor bound and harmonic sum over $V$ give
$$
\sum_{j,a,b:\,P\ne0} V^{-1}\ll B^{o(1)}.
$$
The contribution is $\ll B^{o(1)}T H^3 A\ll B^{o(1)}\mathcal C(\rho)$.

### The diagonal case

If $z=0$ we still need a cover, as the iteration can introduce a zero coordinate. Now $P=jab$ and $G=jv^3+taX^3+tbY^3$. Take
$$
L=\operatorname{lcm}(|j|,|a|,|b|),\qquad g=\gcd(j,ta,tb).
$$
Then $g\mid L$. At each $q^e\parallel L$ some coefficient vanishes modulo $q^e$. Delete that term and use the binary cubic cover for the other two variables, leaving the deleted coordinate free. Intersect these lattices over $q^e$. This is a cover of the necessary congruence $L\mid G$, which is enough for the volume bound. In the smaller dimensions below we will impose $P\mid G$ in full.

Define $D(n)=\prod_{q^k\parallel n}q^{\lceil k/3\rceil}$ and let $\omega(n)$ count the distinct prime divisors. Every resulting lattice has reciprocal index at most
$$
3^{\omega(L)}/D(L/g).
$$
Indeed at $q^e$ put $b_0=\nu_q(g)\le e$. When $b_0<e$, after division by $q^{b_0}$ one remaining coefficient is a unit. Fix the other variable. The univariate cubic with unit leading coefficient has solutions in at most three balls modulo $q^{e-b_0}$. Each such ball has radius parameter $i\ge\lceil(e-b_0)/3\rceil$, by the coefficient of $W^3$ after substitution. This bounds the proportion of solutions. When $b_0=e$ use the trivial bound. Multiply the proportions by the Chinese remainder theorem. A lattice contained in this periodic set has density at most that proportion.

Each $L$ leaves at most $B^{o(1)}$ triples $j,a,b$ by divisors. Sum over $g\le C_0J$ and $L/g$ up to polynomial height. For any fixed $\delta>0$,
$$
\sum_{n\ge1}\frac{1}{n^\delta D(n)}<\infty,
$$
since the nonconstant part of each Euler factor is $O_\delta(q^{-1-\delta})$, grouping exponents by threes. Thus $\sum_{n\le B^{O(1)}}1/D(n)\ll B^{o(1)}$. This proves that the sum of reciprocal indices at fixed $t$ is $\ll JB^{o(1)}$. The total in three dimensions is at most
$$
\ll B^{o(1)}T J A H^2\ll B^{o(1)}\mathcal C(\rho),
$$
using $H^2/(A U)=\rho U/B\le1$.

## Shortening on a line or plane

For a covering lattice whose points in the box span dimension $r\le2$, intersect the lattice with that span. If $r=0$ there is no solution of (3) with $P c\ne0$. Otherwise write $G$ on a basis of the intersection. The resulting form is an integral homogeneous cubic in at most two variables. Apply the binary cover with the **whole modulus** $|P|$. Each of the resulting $B^{o(1)}$ lattices $\Omega'$ satisfies $P\mid G$ on all its points, and they cover every original solution. This refinement is needed because the first cover alone can permit denominators at primes of the coefficients.

We must respect the size of $c$ even if $|P|$ is small. Write $C_c$ for the current bound on $|c|$. On the span, the cubic factors over $\mathbb C$ as
$$
G(w)=C_* L_1(w)L_2(w)L_3(w),\qquad w=(v,X,Y),
$$
with linear forms $L_i$. If the restriction vanishes identically there are no solutions here. To see that the factors can be chosen with polynomial height bounds, use independent integer points of the original box spanning the space. Project onto $r$ coordinates with nonzero minor. The remaining coordinates are linear functions with rational coefficients of polynomial height by Cramer's rule. The resulting nonzero cubic has rational coefficients of polynomial height. In two variables factor the dehomogenization by its complex roots, retaining any factors of the homogenizing variable. The leading coefficient and its reciprocal have polynomial size and the usual polynomial root bound applies. In one variable the assertion is immediate.

For a solution, $1\le|G(w)|\le |P|C_c$. Every $|L_i(w)|$ is bounded above by a power of $B$, hence also below by an inverse power. Group their absolute values into dyadic bins with upper ends $d_1,d_2,d_3$. In each occupied bin,
$$
|C_*|d_1d_2d_3\le 8 |P|C_c.
$$
Intersect the original box in the span with $|L_i(w)|\le d_i$ for all $i$, obtaining a centrally symmetric convex body $K$. This works also for complex linear forms, by the triangle inequality. Every point of $\Omega'\cap (R/2)K$ satisfies
$$
|G(w)|\le R^3 |P|C_c,\qquad P\mid G(w).
$$
The three vector coordinates satisfy even the smaller ratio $R/2$. When $G(w)\ne0$ the new integer $c=G(w)/P$ therefore gives a point counted by $N'$.

For a rank $r$ lattice in its span,
$$
\#(\Omega'\cap K)\le (1+4/R)^r\#(\Omega'\cap (R/2)K).
\tag{5}
$$
Take a maximal subset with pairwise differences outside $(R/2)K$. Translates of $(R/4)K$ by this subset have disjoint interiors and lie in $(1+R/4)K$, giving the factor by volumes. Every point differs from a selected one by a lattice point in $(R/2)K$. This proves (5). Since $r\le2$, the loss is $O(R^{-2})$.

We sum over the $B^{o(1)}$ lattices and bins per fixed list. Each shortened solution determines that list, so it is counted at most $B^{o(1)}$ times. The same holds for a shortened vector with $G=0$ if we retain the list. Thus it remains to bound the latter count, **including the origin**, by $B^{o(1)}\mathcal C(\rho)$.

## The zero cubic after shortening

Return to the whole $\rho$ box as an upper bound. We count $t,j,a,b,z,v,X,Y$ with $G=0$. The origin in $(v,X,Y)$ already costs at most the number of fixed lists. For the rest $H\gg1$ since at least one of $X,Y$ must be nonzero.

**If $v=0$**, both $X,Y$ are nonzero and $aX^3=-bY^3$. Write $(X,Y)=d(r,s)$ with coprime $r,s$. Then $(a,b)=f(s^3,-r^3)$ for an integer $f$. At $\max(|r|,|s|)=n$ there are $O(n)$ primitive pairs and $O((A/n^3)(H/n))$ choices for $f,d$. Summing gives $O(AH)$ before choosing $t,j,z$. The cost is $O(TJ A H^2)$.

**If $X=0$ and $v\ne0$**, write $(|v|,|Y|)=d(r,s)$ with $r,s$ positive and coprime. Now $s^3\mid j$ and
$$
r\ll s(AT/|j|)^{1/3},\qquad d\ll H/s .
$$
The number of $s$ per $j$ is $B^{o(1)}$. Each choice and signs determine $b$ from $jv^3=-tbY^3$. Choose $a,z$ freely and sum $|j|^{-1/3}$ up to $C_0J$. The cost is
$$
\ll B^{o(1)}A H^2 TJ(AT/J)^{1/3}
= B^{o(1)}\mathcal C(\rho)\rho^2 .
$$
The same bound applies when $Y=0$ by symmetry.

**If $vXY\ne0$**, divide $(v,X,Y)$ by its positive gcd $d$ and denote the resulting primitive triple by $(v_1,X_1,Y_1)$. Interchange $X,Y$ with their coefficients if needed to make $n=|Y_1|\ge |X_1|$. We have $n\ll H/d$ and $|v_1|\ll A/d$. Set
$$
g=\gcd(t,v_1^3),\qquad
g_1=\gcd(n^3,3v_1X_1Y_1),\qquad g_2=\gcd(g_1,X_1^3).
$$
Here $t/g\mid j$. Write $j=(t/g)j_1$. Then
$$
a X_1^3+b Y_1^3-3zv_1X_1Y_1+j_1v_1^3/g=0.
$$
By primitivity $\gcd(g_2,v_1)=1$, so $g_2\mid j_1$. There are $O(Jg/(|t|g_2))$ choices because $j_1$ is nonzero. For each, the equation modulo $g_1$ puts $a$ in at most one residue class modulo $g_1/g_2$. Then the equation modulo $n^3$ puts $z$ in at most one class modulo $n^3/g_1$, and $b$ is determined. The upper bound is
$$
\ll \frac{Jg}{|t|g_2}(1+A g_2/g_1)(1+H g_1/n^3).
$$
Sum over $t$ using $\sum_{0<|t|\le C_0T}\gcd(t,v_1^3)/|t|\ll B^{o(1)}$, by grouping divisors of $v_1^3$. As $n\le g_1$ the cost per primitive triple and multiple is
$$
\ll B^{o(1)}J(1+A/n+H g_1/n^3+AH/n^3).
$$
For fixed $d,n$ the sum of $g_1$ over nonzero $v_1,X_1$ in range is $\ll B^{o(1)}(A/d)n^2$. Indeed
$g_1=n\gcd(n^2,3v_1X_1)$, and for each $l\mid n^2$ the number of pairs with $l\mid v_1X_1$ is $\ll B^{o(1)}(A/d)n/l$. Distribute the prime powers of $l$ between the nonzero entries and sum their multiples.

Consequently for each $d,n$ the cost is
$$
\ll B^{o(1)}J\frac{A}{d}\left(n+A+\frac Hn+\frac{AH}{n^2}\right).
$$
Summing $n\ll H/d$ and then $d$ gives $\ll B^{o(1)}J(AH^2+A^2H)$, which is $\ll B^{o(1)}\mathcal C(\rho)$ since $H\le B$ and $H^2/A\le B$. This completes the zero count and proves (4).

## A complete round

Apply (4) to $c$, then $b$, then $a$, with the corresponding permutation of (3). The table gives cumulative ratios of the bounds relative to their starting values.

| After reducing | $a$ | $b$ | $c$ | $v$ | $X$ | $Y$ | $z$ |
|---|---|---|---|---|---|---|---|
| $c$ | $1$ | $1$ | $R^3$ | $R$ | $R$ | $R$ | $1$ |
| $b$ | $1$ | $R^3$ | $R^3$ | $R^2$ | $R^2$ | $R$ | $R$ |
| $a$ | $R^3$ | $R^3$ | $R^3$ | $R^3$ | $R^2$ | $R^2$ | $R^2$ |

The last row is exactly the box for $F(R\rho)$. These are bounds on coordinates. No multiplication of individual integer solutions by a real number is required. Reusing $\mathcal C(\rho)$ for each subbox in this round, (4) gives
$$
F(\rho)\le D_*' R^{-6} \big(\mathcal C(\rho)+ F(R\rho)\big),
\qquad 1\le D_*'=B^{o(1)}.
$$
Indeed each of the three steps has a factor at most $B^{o(1)}R^{-2}$ in front of either contribution. The [Lean inequality one_round](CubicDescent.lean) checks the composition.

Normalize by $\mathcal C(\rho)$, which satisfies $\mathcal C(R\rho)=R^6\mathcal C(\rho)$. For $f_i=F(R^i)/\mathcal C(R^i)$ we have
$$
f_i\le D_*' R^{-6}+D_*'f_{i+1}.
$$
Choose any fixed $\sigma>0$ and set $R=B^{-\sigma}$. At the first $n$ with $C_0 B R^{3n}<1$, $f_n=0$ because $abc\ne0$. There are $O_\sigma(1)$ rounds, including the final step into the empty box. The [Lean inequality telescope](CubicDescent.lean) gives
$$
f_0\le n(D_*')^{n+1}R^{-6}\ll_\sigma B^{6\sigma+o(1)} .
$$
For each prescribed positive power loss, take $6\sigma$ smaller than half that loss and then take $B$ sufficiently large. This proves (2).

## Short frequencies

Return to the [full-line problem](FrequencyAverage.md#the-frequency-estimate). Let $q_0=(v,a,b,c)$ have height at most $CB$, with $m=abc-v^3$ and $vabc m\ne0$. For each squarefree divisor $d$ of $|m|$ coprime to 6 choose an allowed line at every prime of $d$ to define $\Lambda_0$, and put $\Gamma_0=d\Lambda_0^*$. Set
$$
0<\varepsilon\le1/100,\qquad \beta=\nu=\varepsilon/100,\qquad
N=B^2,\qquad D_*=B^{3-\varepsilon}.
$$
Then
$$
\boxed{\displaystyle
\sum_{q_0}\sum_{d\le D_*,\,\Lambda_0}
\#\{u\in\Gamma_0:0<\|u\|_\infty\le2dB^\beta/N\}
\ll B^{4-\varepsilon/2+o(1)}.}
\tag{6}
$$
Here $N$ now denotes the auxiliary length. For $D\le d<2D$ with $D\le D_*$ use $U=DB^\beta/N\le B^{1-\varepsilon+\beta}$. The [frequency congruence](DualCubicFrequencies.md#the-arithmetic-of-the-frequencies) gives $d\mid L(u)$, where $L(u)=aX^3+bY^3+cz^3-3vXYz$ and $u=(X,Y,z)$ has height at most $4U$.

For $L(u)=0$ the [exact-zero bound](SmallNormal.md#exact-cubic-zeros-in-the-enlarged-box) costs $B^{o(1)}(B^3U+B^2U^2+BU^3)$, which is sufficient. For $L(u)\ne0$, take $t=m/d$ and $j=L(u)/d$. These are nonzero, with $|t|\ll T$ and $|j|\ll J$, and satisfy (1). For large $B$ these ranges are empty when $U<1$. For the rest (2) costs
$$
\ll B^{2+2\beta+o(1)}U^2\le B^{4-2\varepsilon+4\beta+o(1)}.
$$
Even using $\sigma=\beta$ in the iteration with its explicit cost gives $4-2\varepsilon+10\beta$ in place of the last exponent. There are at most $B^{o(1)}$ choices of $d$ and lines per tuple. This proves (6).

## Application and remaining sum

Write $X=B^4$ from here on. With $k_0=\lfloor B^{\beta/2}\rfloor$ apply the [coset and ray comparison](FrequencyAverage.md#adding-zero-subspaces) to (6). The weighted frequency count with zero subspaces is $O(XB^{-\beta/2+o(1)})$ for the cutoff $dB^{\beta/2}/N$. The [local support check](FrequencyAverageCount.md#which-zero-subspaces-occur) supplies an available line at each required prime.

Use the [signed expansion](FrequencyAverageCount.md#statement) with $A=10(3^{1000}+1)$, $Z=(\log B)^A$, $\eta=\beta$, $\tau=\beta/10000$, $h=\tau/(10^5A)$, $Q=B^{2-\eta}$ and $D_*=B^{3-\varepsilon}$. Here $A$ is the fixed sieve parameter. The saving $\beta/2=5000\tau$ is the one used in [the real and local comparison](FrequencyAverageCount.md#the-comparison-to-real-and-local-means). In [the signed-sum argument](FrequencyAverageCount.md#the-signed-sum), the lower and central ranges are unchanged. The bound above the central range holds for every upper endpoint. The two checks that depend on the new endpoint are
$$
D_*<B^{3-2h},\qquad
B^{2\theta}D_*^2/N^3=B^{2\theta-2\varepsilon},\quad\theta=\tau/10.
$$
The first keeps full determinant support outside the partial sum. The second saves more than $6h$ in the low-dimensional lattice partition. Thus for $\mathcal P$ the primes in $(Z,B^{20}]$, $q(T)=\prod_{p\in T}p$ and the [mixed differences](OutsideSquaresCount.md#define-the-expansion) that use real lengths until the determinant is fully tested, I get
$$
\boxed{\displaystyle
\sum_{\substack{T\subseteq\mathcal P\\q(T)\le B^{3-\varepsilon}}}
\widetilde M_h(T)=\frac{12X}{\pi^2}
 +O_\varepsilon\big(X(\log B)^{-1/12}\big).}
$$
Consequently the [symmetric field count](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions) satisfies
$$
R(X)=\frac{12X}{\pi^2}+
\sum_{\substack{T\subseteq\mathcal P\\q(T)>B^{3-\varepsilon}}}
\widetilde M_h(T)+O_\varepsilon\big(X(\log B)^{-1/12}\big)
$$
by [finite inversion](DeterminantSieve.lean) and the [cost of the cuts](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation).

**The gap is still the signed sum on the right.** At the determinant scale $d\asymp B^3$, the natural frequency radius $d/B^2$ is of order $B$. Even with the extra margins removed, (2) then gives $B^{4+o(1)}$, which permits a contribution the size of the proposed main term. In addition the middle coefficients have exact integer boundaries at full determinant support. The next problem is to get cancellation in those differences or compare their total directly with the continuous model. A small fixed exponent gap gives no such estimate.

## Reproduce the tests

Run **python -I -B check-cubic-descent.py**. The [program](check-cubic-descent.py) compares recursive residue balls with independently enumerated maximal coefficientwise balls and checks all 871,144 residue pairs across 56 prime-power examples. It retains the failed shortcut at 2 as a regression. It also tests 180 diagonal forms, 219 bins for split cubics, and 1,382,976 projections with 76,448 solutions. These include 16,512 with determinant zero and 11,680 with $z=0$. The rational exponent test uses $\sigma=\nu=\varepsilon/100$ at the four corners of the rectangle $0\le\varepsilon\le1/100$, $0\le-\log_B\rho\le1/3$. Fixed box constants are absorbed by the estimates. The tests do not establish the asymptotic inequalities.

[Five Lean results](CubicDescent.lean) · [Exact output](CubicDescentCheck.json) · [Unposted Activity draft](CubicDescentActivity.txt)
