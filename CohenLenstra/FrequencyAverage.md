# Averaging the congruence lattices up to $B^{13/5-\varepsilon}$

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**I get a power saving for short frequencies through $d\le B^{13/5-\varepsilon}$.** This gives [the signed order-three main term through that cutoff](FrequencyAverageCount.md) for the mixed differences with real lengths at incomplete determinant support. The new ingredients are three quadratic congruences for plane normals, an average over an arithmetic progression and a comparison for sublattices.

This is a written argument using the parametrization of [Carlo Pagano with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). [Lean](FrequencyAverage.lean) checks five algebraic identities. The analytic estimates await independent review. Neither the full second moment nor the [general Sylow distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) follows from the truncated sum.

## The frequency estimate

Fix $0<\varepsilon\le1/20$ and $\beta=\varepsilon/100$. Take $q_0=(v,a,b,c)$ of integer height at most $CB$ with $vabc m\ne0$, where $m=abc-v^3$. Put $N=B^2$ and
$$
L(x,y,z)=ax^3+by^3+cz^3-3vxyz .
$$
Use the [direction lattices](DualCubicFrequencies.md#the-arithmetic-of-the-frequencies) at squarefree $d\mid |m|$ coprime to 6. First impose an allowed line at **every** prime of $d$. Call the resulting lattice $\Lambda_0$ and write $\Gamma_0=d\Lambda_0^*$. Then
$$
u\in\Gamma_0\ \Longrightarrow\ d\mid L(u).
$$
The count with these full lines satisfies
$$
\boxed{\displaystyle
\sum_{q_0}\sum_{d\le B^{13/5-\varepsilon},\,\Lambda_0}
\#\{u\in\Gamma_0:0<\|u\|_\infty\le 2dB^\beta/N\}
\ll B^{4-2\varepsilon+o(1)}.}
\tag{1}
$$
The estimate with zero subspaces is [given below](#adding-zero-subspaces). The choice of $d$ and of the lines for each $q_0$ costs only $B^{o(1)}$, by the divisor bound. We can count frequencies satisfying the cubic divisibility alone and retain that factor.

## A change of variables

Work on $D\le d<2D$. Set
$$
U=DB^\beta/N,\qquad T=B^3/D=B^{1+\beta}/U,\qquad
J=BU^3/D=U^2 B^{\beta-1}.
$$
In particular $TJ=B^{2\beta}U$ and $U\le B^{3/5-\varepsilon+\beta}$. The frequencies have height at most $4U$. Those with $L(u)=0$ cost $O(B^3U+B^2U^3)$ before the multiplicity factor by [the linear count](DualCubicFrequencies.md#how-often-a-small-cubic-is-exactly-zero). Empty ranges with $4U<1$ need no estimate.

For the other frequencies permute the coordinates with their coefficients to ensure $z\ne0$. Put $t=m/d$ and $j=L(u)/d$, nonzero signed integers with $|t|\ll T$ and $|j|\ll J$. We need only ranges with $T,J\gg1$. Then
$$
tL(u)=jm,\qquad
P=jab-tz^3,\qquad
Pc=G(v,x,y)=jv^3+ta x^3+tb y^3-3tvxyz.
\tag{2}
$$
When $P=0$, fix $x,y,z,t,j$. The equation $jab=tz^3$ leaves $B^{o(1)}$ pairs $a,b$. The cubic $G=0$ leaves at most three choices of $v$, and there are $O(B)$ choices of $c$. This costs $B^{1+2\beta+o(1)}U^4$.

For $P\ne0$ fix $a,b,t,j,z$ and use $P\mid G$. Each triple $(v,x,y)$ determines at most one $c$. For an admissible triple $G\ne0$. The box radii are $CB,4U,4U$. Define
$$
R_0=9j^4t^6 z^{13},\qquad
\omega=\frac{\gcd(P,R_0)}{|P|}.
$$
The crucial property is that **$R_0$ does not depend on $a,b$**. Its size need only be polynomial in $B$.

## The normal congruences

I claim the solutions are covered by $B^{o(1)}$ full lattices $\Omega$ such that
$$
P\mid R_0[\mathbb Z^3:\Omega],\qquad
P\mid R_0 G(h)\quad(h\in\Omega).
\tag{3}
$$
For **any** $h,h'\in\Omega$ put $(n_0,n_1,n_2)=h\times h'$. The following stronger statement holds.
$$
\begin{aligned}
P&\mid R_0(tz n_0^2-j n_1n_2),\\
P&\mid R_0(z n_1^2-a n_0n_2),\\
P&\mid R_0(z n_2^2-b n_0n_1).
\end{aligned}
\tag{4}
$$

Use the [prime-power lattice construction](FrequencyNorm.md#lattices-for-a-prime-power) at $p^k\parallel P$, keeping the coefficient $a$ in the first position without interchanging $a,b$. In that argument replace $\nu_p(g)$ by $s=\nu_p(a)$ throughout. This is allowed because the valuation lower bound only uses $a$ in the norm identity. In a splitting field take $\alpha^3=j^2ta$, $\gamma=jtz/\alpha$ and a primitive cube root $\zeta$. Put
$$
(d_0,d_1,d_2)=(j,\alpha,\gamma),\qquad C_*=d_0d_1d_2=j^2tz.
$$
Here the subscripts on $d_i$ are local labels, unrelated to the modulus $d$. The three forms on $h=(v,x,y)$ are
$$
F_i(h)=jv+\zeta^i\alpha x+\zeta^{-i}\gamma y,\qquad i=0,1,2.
$$
Their valuations are constrained by lower bounds $\theta_i$ with
$$
\sum_i\theta_i\ge k-s,\qquad \theta_i\ge -s/3.
$$
Indeed each bound is the minimum coefficient valuation plus a nonnegative increment in the construction. The minimum is at least $-s/3$ by $\gamma^3=jt^2z^3/a$. The same proof gives $P\mid aj^2G(h)$ and $P\mid9aj^2tz[\mathbb Z^3:\Omega]$ for each intersection of the local lattices.

For the normal calculation write
$$
(X,Y,Z)=(d_1d_2 n_0,\ d_0d_2 n_1,\ d_0d_1 n_2),\qquad
E_i=X+\zeta^iY+\zeta^{-i}Z.
$$
Take the two-by-two minors of the matrix with columns $(F_i(h))_i,(F_i(h'))_i$. For rows 1 and 2 the minor is $-(1+2\zeta)E_0$ by the [first Lean identity](FrequencyAverage.lean). Cycling the rows gives the other two forms up to ordering. Indeed cycling is the same as scaling the last two coordinates by $\zeta,\zeta^{-1}$, which scales the last two cross-product coordinates by their inverses.

The product of any two distinct minors has valuation at least $\sum_i\theta_i+\min_i\theta_i\ge k-2s$. As $(1+2\zeta)^2=-3$, this puts $\nu(3E_iE_l)\ge k-2s$ for distinct indices. By direct multiplication,
$$
E_0E_1+E_0E_2+E_1E_2=3(X^2-YZ).
$$
A cyclic permutation of $X,Y,Z$ only multiplies each $E_i$ by a unit. Hence $9a^2(X^2-YZ)$ and the other two cyclic expressions all have valuation at least $k$.

Undo the scaling. For the first coordinate,
$$
d_0^2(X^2-YZ)=C_*(C_*n_0^2-d_0^3 n_1 n_2),
$$
and similarly in the other coordinates. Multiplication by $a^2d_i^2$ is integral locally. Now
$$
(d_0^3,d_1^3,d_2^3)=j^2(j,ta,tb)-(0,0,jtP/a).
$$
Inserting this formula with the factor $9a^4 C_*$ clears the possible denominator in the last error term. Thus the multiplier $9a^4 j^4 t z$ suffices for the three expressions $tz n_i^2-A_i n_l n_m$ with $(A_0,A_1,A_2)=(j,ta,tb)$ and the two other indices $l,m$. One more factor $t$ suffices for the three expressions in (4), including the first one. The same multiplier $9a^4 j^4 t^2 z$ suffices for (3).

Finally multiply by $(jb)^4$ and use $jab\equiv tz^3\bmod P$. The multiplier becomes $R_0$ modulo $P$ by the [last Lean identity](FrequencyAverage.lean). This proves (3) and (4), including at all primes of the coefficients.

## Count the points in one lattice

Let $M$ be the number of lattice points in the box including zero. Count admissible nonzero points according to the dimension spanned by all these points.

**Three dimensions.** The volume comparison gives $M\ll BU^2\omega$ by (3).

**One dimension.** On a line containing a point with $G\ne0$ the generator in $\Omega$ has $|G|\ge1/\omega$. The upper bound in the box is $O(B^{2+\beta}U^2)$ by (2). Homogeneity bounds the admissible count by $O((B^{2+\beta}U^2\omega)^{1/3})$. Dimension zero and lines on which $G$ vanishes contribute nothing.

**Two dimensions.** Take a basis of the intersection of $\Omega$ with the plane spanned by the points. Use its cross product $n$, retaining its full content. The [area comparison in the scaled box](FrequencyNorm.md#the-box-in-each-lattice) gives
$$
|n_0|\ll U^2/M,\qquad |n_1|,|n_2|\ll BU/M.
$$
At least one quadratic in (4) is nonzero. A zero coordinate in $n$ together with simultaneous vanishing would force all three coordinates zero. With every coordinate nonzero, multiplying the three equalities would give $tz^3=jab$, contrary to $P\ne0$.

The first quadratic has size $O(B^{1+\beta}U^4/M^2)$ by $T,J$, and the others have size $O(B^2U^3/M^2)$. Since $B^\beta U\le B$, the latter bound suffices for all three. A nonzero value has absolute value at least $1/\omega$. We get
$$
\boxed{M\ll B U^{3/2}\omega^{1/2}.}
\tag{5}
$$

## Average the modulus

Fix $t,j,z$ and put $W=tz^3$. Group pairs $a,b$ by $w=ab$ and $l=\gcd(P,R_0)$. The multiplicity of $w$ is $B^{o(1)}$. There are $B^{o(1)}$ choices of $l\mid |R_0|$. On each such list the nonzero integers $P/l=(jw-W)/l$ are distinct as $w$ varies and have polynomial height. Therefore
$$
\sum_{a,b}\omega\ll B^{o(1)},\qquad
\sum_{a,b}\omega^{1/3}\ll B^{4/3+o(1)}.
\tag{6}
$$
The first bound is the harmonic sum. The second follows by Hölder over $O(B^2)$ pairs. All these sums omit $P=0$.

For (5) we need the spacing. At fixed $l$ the integers $P/l$ lie in one class modulo $|j|/\gcd(j,l)$, by subtracting two equations. Also $\gcd(j,l)\mid W$. Ordering the positive and negative values separately by absolute value gives
$$
\sum_{a,b}\omega^{1/2}
\ll B^{o(1)}\left(1+B\sqrt{\frac{\gcd(j,W)}{|j|}}\right).
$$
Indeed a list of $O(B^2)$ positive integers spaced by $q$ has reciprocal square-root sum $O(1+B/\sqrt q)$. Since $|j|\ll J\ll B$, the second term absorbs the first. Finally
$$
\sum_{0<|j|\ll J}\sqrt{\frac{\gcd(j,W)}{|j|}}\ll J^{1/2}B^{o(1)}.
$$
Group by $g=\gcd(j,W)$ and sum $|j/g|^{-1/2}$ over multiples of $g$. Only divisors of the fixed nonzero $W$ occur.

## Exponents and conclusion

The full-dimensional cost by (6) is at most $B^{1+2\beta+o(1)}U^4$, the same as for $P=0$. The one-dimensional cost is $B^{2+7\beta/3+o(1)}U^{8/3}$. In both, the choices of $z,t,j$ cost $O(UTJ)$. The two-dimensional cost uses the improved square-root sum and is at most
$$
B^{2+o(1)}U^{3/2}\cdot U T J^{1/2}
=B^{5/2+3\beta/2+o(1)}U^{5/2}
\le B^{4-5\varepsilon/2+4\beta+o(1)}.
$$
Since $\beta=\varepsilon/100$, this saves more than $2\varepsilon$ in the exponent. Substitution of $U\le B^{3/5-\varepsilon+\beta}$ gives at least this saving also in the other bounds, including the exact zeros. Summing the dyadic intervals and restoring the divisor multiplicities proves (1).

## Adding zero subspaces

At primes with available lines we may impose the zero subspace instead, with product $e$ of these primes. Let $\Gamma=d\Lambda^*$ be the resulting frequency lattice. Then $\Gamma_0\subseteq\Gamma$ has index $e$ by the Chinese remainder theorem. Write $V_\Gamma(H)$ for the number of nonzero vectors of sup norm at most $H$.

For any positive integer $k$,
$$
k V_\Gamma(H)\le V_\Gamma(kH)
\le e\big(1+V_{\Gamma_0}(2kH)\big).
$$
The first inequality follows by counting multiples separately on each ray. On a ray with first vector of norm $w$ it says $k\lfloor H/w\rfloor\le\lfloor kH/w\rfloor$. For the second, subtract a representative of each occupied coset from all its points. Use
$$
k=\lfloor B^{\beta/2}\rfloor,\qquad H=d B^{\beta/2}/N.
$$
By (1) and the divisor bound on all choices per tuple,
$$
\boxed{\displaystyle
\sum_{q_0,d,\Lambda}\frac{V_\Gamma(H)}e\ll B^{4-\beta/2+o(1)}.
}
\tag{7}
$$
Here a prime with a prescribed zero subspace must have at least one available line. [The application](FrequencyAverageCount.md) verifies this requirement for each lattice it uses.

## Reproduce the checks

Run **python -I -B check-frequency-average.py**. The [program](check-frequency-average.py) verifies the three quadratic congruences on 17,333,316 unordered pairs within the selected split lattices modulo 7, 13 and 49, counting pairs in each lattice separately. It also tests 75,604 consecutive gaps in the progression argument, all eight subspace choices in a three-prime example and the affine exponents at the endpoints of $[0,1/20]$. At $\varepsilon=0$ the plane exponent is exactly 4. This is why the result keeps a positive margin.

The [finite tests](FrequencyAverageCheck.json) cover only these examples. The [earlier prime-power tests](FrequencyNormCheck.json) also check the lattice cover at some nonsplit and ramified primes. The proof of the analytic bounds is separate from both sets of tests and the [Lean identities](FrequencyAverage.lean). [Activity draft, unposted](FrequencyAverageActivity.txt)
