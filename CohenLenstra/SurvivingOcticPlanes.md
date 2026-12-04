# An infinite family inside the surviving rank-two count

Varying the additional parameter now gives more than any fixed multiple of $X^{1/4}$ fields with all six norm products above the short-pair cutoff. The shared-factor tests for that larger set remain open. [Four moving least norms](MovingPlaneSections.md)

Every sufficiently large squarefree field in the sector below has a plane that survives all six pair tests from the rank-two estimate. A plane here is a subgroup isomorphic to $C_3 \times C_3$ in an imaginary quadratic ideal class group. It contains four subgroups of order three, called lines. Each pair test compares two of those lines. The number of distinct fields produced in $X<|D|\le 2X$ is asymptotic to $c_J X^{1/4}$, with $c_J>0$. Each field supplies at least one surviving plane, or 48 ordered bases. [Definition of the six tests and their role in the moment](ResidualPlanes.md)

In an explicit fraction $\kappa=0.2715164187\ldots$ of these fields, every pair of least norms has greatest common divisor one and every pair of raw cube coordinates has greatest common divisor one. The test refers to the four lines supplied by the parameters. A field can have additional lines. This fraction also holds in every fixed open subinterval of the sector. Its denominator counts distinct fields represented in that subinterval. The predicted count over **all** fields is $G_2(X)\sim X/(16\pi^2)$. Its leading term and the full Cohen–Lenstra conjecture remain open. [Exact fraction and local counts](SurvivingOcticCheck.json) · [Original problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## Which fields and lines are counted?

Take positive integers $s,t$ with $s$ odd, $t$ even and $s/t$ in $J=(543/1000,545/1000)$. Put

$$
G(s,t)=5(25s^4+130s^2t^2+729t^4)(25s^4-2430s^2t^2+729t^4),
\qquad D=-4G(s,t).
$$

Throughout the sector $G>0$. The parity restriction gives $G\equiv1\bmod4$. Hence $D$ is a negative fundamental discriminant exactly when $G$ is squarefree. In that case $\gcd(s,t)=1$, since a prime dividing both parameters would have its eighth power dividing $G$.

Set $U=5s^2+27t^2$, $N=5s^2-27t^2$ and $V=10st$. Write $(A,B,C,E)$ for the cubic $AX^3+3BX^2Y+3CXY^2+EY^3$. Use four integral cubics.

| Line | $(A,B,C,E)$ | First column of the new basis |
|---|---|---|
| 1 | $(-7V,-U,3V,5U)$ | $(-2,1)$ |
| 2 | $(2V,-N,6V,5N)$ | $(-4,1)$ |
| 3 | $(2st,-5s^2+9t^2,-90st,25s^2-3645t^2)$ | $(1,0)$ |
| 4 | $(5t^2-25s^2,30st,5s^2-81t^2,-54st)$ | $(1,0)$ |

The second column is $(-1,0)$ for the first two cubics and $(0,1)$ for the last two. Each basis has determinant one. The Hessian in our normalization is $Q(x,y)=ax^2+bxy+cy^2$ with $(a,b,c)=(B^2-AC,BC-AE,C^2-BE)$. All four have discriminant $b^2-4ac=D$. For a fundamental $D$, these are primitive forms. For the associated ideal $I=(a,(-b+\sqrt D)/2)$, the element $\alpha=aB+A(-b+\sqrt D)/2$ satisfies $I^3=(\alpha)$. Thus the class of $I$ has order dividing three. The absolute value of $A$ in the chosen least-norm basis is the raw cube coordinate. [Elementary proof of the ideal identity](CentralCubicPair.md) · [Bhargava and Varma on integral cubics and ideal classes](https://arxiv.org/abs/1401.5875)

The last two cubics give integral representatives of the product and quotient lines. Their traces $2aB-Ab$ and their leading coefficients are exactly $Z_\pm,Y_\pm$ in the earlier multiplication identities. There $\beta_+^3=\alpha_1\alpha_2\Gamma_+$ and $\beta_-^3=\alpha_1\bar\alpha_2\Gamma_-$, with $\Gamma_\pm=(Z_\pm+Y_\pm\sqrt D)/2$. Taking ideals and using uniqueness of prime-ideal factorization shows that the four classes give the lines of one plane whenever the first two give different nonprincipal lines. Their independence for sufficiently large parameters follows below. [Product identities](CentralCubicPair.lean) · [Traces and basis changes](SurvivingOcticPlanes.lean)

The table lists the least norm $h_i$ and signed coordinate $Y_i$ in a compact form. In a column of degree $m$, the tuple $(c_0,\ldots,c_m)$ means $\sum_{i=0}^{m}c_i s^it^{m-i}$. The coordinate used for a gcd is $|Y_i|$.

| Line | $h_i$ of degree four | $Y_i$ of degree two |
|---|---|---|
| 1 | $(6561,-17280,11730,-3200,225)$ | $(-189,380,-35)$ |
| 2 | $(15309,-17280,-21270,3200,525)$ | $(1161,-2000,-215)$ |
| 3 | $(81,0,90,0,25)$ | $(0,2,0)$ |
| 4 | $(405,0,-1150,0,125)$ | $(5,0,-25)$ |

For each line, $h_i$ and $G-h_i^2$ are strictly positive throughout the closed interval of slopes. To check this, substitute $s=543u+545v$, $t=1000(u+v)$. All coefficients of the resulting homogeneous polynomials are positive. The coordinate signs in table order are $+,+,+,-$, by the same check. After the change of basis, the leading Hessian coefficient is $h_i$. The identity

$$
4h_i Q(x,y)=(2h_i x+by)^2+|D|y^2
$$

shows that $Q(x,y)>h_i$ if $y\ne0$, since $|D|=4G>4h_i^2$. On the first axis only $(\pm1,0)$ attain $h_i$. The proper form–ideal correspondence identifies this minimum with the least norm in the class. Compactness now gives $h_i\asymp |D|^{1/2}$ and $|Y_i|\asymp |D|^{1/4}$ for each of the four rows. The implied constants are uniform on $J$. [Lean proof of the minimum and sector inequalities](SurvivingOcticPlanes.lean)

## Why all six pairs survive

For two binary forms $f,g$, their homogeneous resultant $R$ is the determinant of the Sylvester matrix. A nonzero $R$ gives integer polynomial combinations of $f,g$ equal to $R s^{m+n-1}$ and $R t^{m+n-1}$, where $m,n$ are their degrees. This follows by multiplying the Sylvester matrix by its adjugate. If $\gcd(s,t)=1$, a common divisor of $f(s,t),g(s,t)$ therefore divides $|R|$. This controls its full prime powers. [Lean divisibility lemma](SurvivingOcticPlanes.lean)

All six norm resultants and all six coordinate resultants are nonzero. Their combined prime support is

$$
2,\ 3,\ 5,\ 7,\ 11,\ 29,\ 43,\ 71,\ 109,\ 149,\ 157,\ 173,\ 1279,\ 2161,\ 112481 .
$$

The determinants use the homogeneous degrees, including the root of $2st$ at infinity. PARI independently checks all twelve after the determinant-one change $(s,t)=(x,x+1)$, where each transformed polynomial has full degree. [Determinant and PARI calculations](check-surviving-octic-planes.py)

Consequently each norm gcd and each coordinate gcd is bounded by a fixed constant. The four $h_i$ grow, so they exceed one and become pairwise distinct. A class and its inverse have the same minimum. Thus the first two classes have order three and generate a plane. For any pair in the plane, write $r$ for its shared ramified factor, $w$ for the larger of its two shared split factors and $v$ for the gcd of its raw coordinates. The product $rw$ divides the norm gcd. All three of $r,w,v$ are uniformly bounded. Each norm product $h_i h_j$ is bounded below by a positive constant times $X$. For sufficiently large $X$ all six pairs therefore satisfy $h_i h_j>X^{49/60}$, $r^2w<X^{4/15}$ and $rwv^{2/3}<X^{11/60}$. These inequalities imply survival. [Exact cutoffs](ResidualPlanes.md)

## Counting fields and computing the fraction

For an odd prime $p$, let $\rho(p^2)$ count the affine residue vectors modulo $p^2$ with $G=0\bmod p^2$. The constant for **all** squarefree fields in the sector is

$$
c_J=\frac{2^{1/4}-1}{8}
\int_J [4G(z,1)]^{-1/4}\,dz
\prod_{p>2}\left(1-\frac{\rho(p^2)}{p^4}\right).
$$

The octic is separable. Its two displayed quartics have disjoint roots, and every irreducible factor has degree at most four. There is no fixed odd square divisor. At $(1,0)$ the value is $5^5$, and at $(0,1)$ its 5-adic valuation is one. Xiao’s binary squarefree-value theorem applies. For fixed small primes, elementary lattice counting gives the area times the local densities, including any fixed congruence conditions. For large primes, bound the discarded points by the corresponding square-divisor tail in a box enclosing the sector. The theorem makes its upper density tend to zero as the small-prime cutoff grows. At the good primes the excluded density is $O(p^{-2})$, so the product is positive. The Jacobian of $(z,t)\mapsto(zt,t)$ is $t$. Integrating between $X<4G\le2X$ gives the displayed real factor, including $1/4$ for parity. [Xiao, Theorem 1.1](https://arxiv.org/html/1505.05587)

Repeated parameterizations cost $o(X^{1/4})$ even before imposing the gcd conditions. The four real roots of the octic have cross-ratio $4/5$ in the ordering detailed in the earlier proof. Their projective symmetries act by $z,-z,27/(5z),-27/(5z)$. Only the identity returns a slope of $J$ to $J$. A rational line of the equal-value surface $G(s,t)=G(s',t')$ containing a point of nonzero common value is the graph of a linear automorphism. The sector and positive primitive parameters therefore leave only the diagonal on those lines. The surface is smooth since the binary form is separable. Off the lines the projective height is $H\ll X^{1/8}$ and the point count is $O_\epsilon(H^{3/\sqrt8+\epsilon}+H^{1+\epsilon})$. This is $o(X^{1/4})$ for sufficiently small $\epsilon$. Primitive parameter pairs give a unique representative with both second coordinates positive. Hence the parameter asymptotic gives the same leading constant for distinct fields. [Line and height argument](CentralCubicPair.md) · [Stewart and Xiao, equation (2.5)](https://arxiv.org/html/1605.03427)

To require both sets of four values to be pairwise coprime, examine just the 15 primes listed above. At two, all four norms are odd and only $Y_3$ is even. For an odd prime on the list, take each projective direction $z\in\mathbf P^1(\mathbf F_p)$ and count its lifts modulo $p^2$ on which $G$ is nonzero modulo $p^2$. Denote this count by $L_p(z)$. It is $p$ when $G(z)$ is a unit and $p-1$ at a simple zero. At a singular zero it is zero or $p$ according as the value at one lift vanishes modulo $p^2$ or does not. Use the opposite affine chart at infinity. Nonprimitive vectors give $G=0\bmod p^2$. Each projective lift has $p(p-1)$ primitive affine representatives, so this factor cancels from the conditional fraction.

Call a direction good if at most one norm and at most one coordinate vanish there modulo $p$. Multiplying the finite factors $\sum_{z\ {\rm good}}L_p(z)/\sum_zL_p(z)$ gives exactly

$$
\kappa =
\frac{561395650695200237720112617276092216575}
     {2067630581424848841214084235283553845248}.
$$

For example, the allowed and good lift counts are 9 and 6 at three, 25 and 20 at five, and 56 and 35 at seven. The program also enumerates every affine vector modulo $p^2$ at $p=3,5,7,11$ to check the projective method. The Chinese remainder theorem combines the finite conditions. The large-prime square-divisor tail and the equal-value bound still apply. Thus the distinct-field count with both coprimality conditions is asymptotic to $\kappa c_J X^{1/4}$. Replacing $J$ by any fixed open subinterval changes only the integral. [All local numerators and denominators](SurvivingOcticCheck.json)

There is also a continuous variation inside this restricted set. The signed ratio $Y_1/Y_2$ increases strictly with $z=s/t$ and takes every real value between $468019/773831$ and $61633/57117$ when $z$ ranges over $J$ as a real variable. The exact cross-difference factors as $(v-u)(151700uv-81270(u+v)+63180)$ for $u<v$ in $J$ and has positive sign. Consequently every open subinterval of the ratio image occurs in infinitely many of the fields with both coprimality conditions. Its relative frequency is the integral of $[4G(z,1)]^{-1/4}$ over its inverse image divided by the integral over $J$. Repeated fields have zero limiting weight, so a choice of representative for them gives the same frequency. [Lean monotonicity proof](SurvivingOcticPlanes.lean)

## A field one can check

For $s=37,t=68$, the fundamental discriminant is $D=-82730047734758100820$.

| Line | Least ideal norm | Absolute raw cube coordinate |
|---|---:|---:|
| 1 | 2,901,460,721 | 34,229 |
| 2 | 3,653,723,869 | 42,129 |
| 3 | 2,348,468,521 | 5,032 |
| 4 | 1,613,933,005 | 11,105 |

All six norm gcds and all six coordinate gcds equal one. In the exhaustive run through $t=2400$, 1,437 parameter pairs satisfied the parity and sector restrictions. Exactly 663 produced fundamental discriminants, all distinct. PARI reduced the four forms, checked their cubes, verified the eight nonidentity classes and composed the product and quotient lines in every field. All 663 planes survived the six published pair tests. Exactly 179 of the fields met both coprimality conditions. [Saved field census](SurvivingOcticCheck.json)

Run PARI/GP and Python with the command below. The script uses only Python's standard library and the GP executable. The companion file compiles with Lean 4.33.1 and the pinned Mathlib. Its 14 declarations check the algebra, the minimum criterion, the sector, the resultant divisibility and the varying ratio. The squarefree count and the equal-value bound are written deductions from the cited theorems. [Lean source and axiom reports](SurvivingOcticPlanes.lean) · [Standalone Activity draft](SurvivingPlaneActivity.txt)

~~~sh
python check-surviving-octic-planes.py --gp gp
~~~

Syxtek (GitHub **Atlascassiel**), with Codex. The ideal correspondence uses the work of Manjul Bhargava and Ila Varma. Stanley Yao Xiao supplied the squarefree sieve, and the repeated-value estimate is due to C. L. Stewart and Xiao using the determinant method. Earlier contributors to the registered problem include perturbedmuffin and xor2k. Siyun Lee, Yoonjin Lee and Jinjoo Yoo prove a stronger $X^{2/3}$ lower bound for the different count of unrestricted imaginary quadratic fields of 3-rank at least two with $|D|\le X$. Here the restrictions concern all four lines of a marked plane and all six of their pairs. [Lee, Lee and Yoo](https://pure.ewha.ac.kr/en/publications/infinite-families-of-class-groups-of-quadratic-fields-with-3-rank/) · [Problem contributions](QuadraticExcessFirstMoment.md)
