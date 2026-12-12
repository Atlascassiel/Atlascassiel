# Shorter local periods and a cubic condition at prime squares

I next [extended the restriction to odd prime cubes and isolated the remaining points at higher powers](CubeLifts.md#what-changes-in-the-signed-sum).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For the comparison at 3, I get a common Fourier scale proportional to the full determinant and can require a cubic congruence at every odd prime dividing that determinant exactly once or twice.** The square case includes points with all three coordinates divisible by the prime. The extra cancellation there takes place among lifts of a residue. Perpendicularity to a single point would miss it.

At 3 itself, when the determinant has exactly one factor of 3, the local test accepts either **36 or 48 of the 729 points modulo 9**. I give its complete transform, including the signs. The explicit formulas also cover primitive points at every higher valuation when $3\nmid v$. Together with the earlier unit determinant case these account for [55/64 of the local integral](#how-much-of-the-local-integral-this-covers). This fraction measures local weight. It gives no estimate of the proportion of the global error removed.

[Seventeen Lean declarations](TernaryMark.lean) verify algebra, divisibility inequalities and a finite table. The local arguments and their use in the signed sum are written proofs for independent review. I still need cancellation in [the signed average](ParityTails.md#why-the-signs-still-matter). The second moment 6 at 3 and the [full odd-prime conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open. I use the parametrization of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf).

## Inputs and local rule

Keep $q=(v,a,b,c)$ fixed, let $n=(x,y,z)$, and use the [seven-integer formulas](RankTwoReconstruction.md#the-integer-test). Write
$$
\begin{aligned}
m&=abc-v^3\ne0,\qquad P=xyz,\qquad A_x=ayz-vx^2,\quad Y_x=A_x/m,\\
S&=bcx^3+acy^3+abz^3,\quad T=cx^3y^3+bx^3z^3+ay^3z^3,\\
g&=S-3v^2P,\qquad F=g^2-4m(T-3vP^2),\qquad D=F/m^4 .
\end{aligned}
$$
Use cyclic permutations for the other rows. Write $q_x=a,q_y=b,q_z=c$. The letter $D$ denotes the signed discriminant, and $P$ denotes a product here.

For a prime $p$, integral means that the denominator after cancellation is prime to $p$. Write $\nu_p$ for the exponent of $p$ in a rational number, with value $+\infty$ at zero, and $e=\nu_p(m)$. Let $P_{q,p}$ be the zero or one [local core indicator](DeterminantSieve.md#local-estimates-used-in-the-proof).

* Require the $Y_i$ and $D$ integral. At odd $p$ require $p^2\nmid D$. At 2 require $D\equiv1\bmod4$ or $D\equiv8,12\bmod16$.
* When $p\mid Y_i$, require $p\mid q_i$ exactly when $p\mid D$. If both hold, require $\nu_p(Y_i)=1$.

Use the same divisibility predicates at zero numerators as in the periodic test. The real cutoffs are separate. A primitive point at $p$ has at least one coordinate prime to $p$.

## The period in the auxiliary point

Write $\ell_p=1$ for $p=3$ and $\ell_p=2$ for every other prime. I get
$$
\boxed{\displaystyle P_{q,p}(n+p^{e+\ell_p}h)=P_{q,p}(n)
\qquad(h\in\mathbb Z^3).}
\tag{1}
$$
This reduces the precision in $n$ at fixed $q$. It does not reduce the precision in the coefficients by the same argument.

### An integral square

Starting at an accepted point, define
$$
G=g/m,\qquad u=(vG-2P)/m,\qquad
w_i=(q_iG-2n_i^3)/m,\qquad B_x=(bcx^2-v^2yz)/m.
$$
In this proof $w_i$ are the three traces. I use $w$ for a frequency only after the period proof. The [trace formulas](RankTwoMass.md#put-the-middle-coefficients-into-the-count) and [norm identities](RankTwoReconstruction.md#reconstruct-the-generators) give
$$
u^2=v^2D+4Y_xY_yY_z,\qquad w_i^2=q_i^2D+4Y_i^3 .
$$
These are polynomial identities after clearing denominators. Hence $u,w_i$ are integral even when $p\mid v$.

Two more polynomial identities give
$$
\begin{aligned}
G&=bcw_x+acw_y+abw_z-3v^2u,\\
2B_x^2&=x(cw_y+bw_z)+2v^2Y_yY_z .
\end{aligned}
\tag{2}
$$
See [recover and slope_square](TernaryMark.lean). For the second, multiply by $m^2$ and substitute the traces. The terms in $v^3 x(cy^3+bz^3)$ cancel, leaving twice the square of $bcx^2-v^2yz$.

Put $k=\min_i\{\nu_p(v),\nu_p(q_i)\}$. Then $\nu_p(G)\ge2k$, $\nu_p(m)\ge3k$ and $2n_i^3=q_iG-mw_i$ gives $\nu_p(n_i)\ge k$. At 2 use $3\nu_2(n_i)+1\ge3k$ and integrality of valuations. Now (2) gives $\nu_p(B_i)\ge k$, again even at 2. In particular the denominator of $B_i$ is harmless at an accepted point.

### Varying one coordinate

Change $x$ to $x+mt$ with $\nu_p(t)\ge\ell_p$. This includes a change by any integer multiple of $p^{e+\ell_p}$. Each $\Delta Y_i$ is divisible by $p^{2k+\ell_p}$, from
$$
\Delta Y_x=-2vxt-vmt^2,\quad \Delta Y_y=bzt,\quad\Delta Y_z=cyt.
$$
Expansion of the trace gives
$$
\Delta w_i=q_i(3B_xt+3bcxt^2+bcm t^3)
 -2\mathbf1_{i=x}(3x^2t+3mxt^2+m^2t^3).
\tag{3}
$$
See [trace_change](TernaryMark.lean). Each term is divisible by $p^{2k+2}$. At 3 the extra factor of 3 in the linear term matters.

If some $q_i$ has valuation $k$, use that row in
$$
q_i^2\Delta D=\Delta(w_i^2)-4\Delta(Y_i^3).
$$
For odd primes this gives $\Delta D\equiv0\bmod p^2$, using $3Y_i^2\Delta Y_i$ in the linear part at 3. At 2 it gives $\Delta D\equiv0\bmod4$. When $D$ is even, $w_i$ is even by its norm identity. Then both terms on the right vanish modulo $2^{2k+4}$ and the discriminant is fixed modulo 16.

The other possibility is $\nu_p(v)=k$ with all three coefficient valuations larger. Divide all four primary coordinates and all three point coordinates by $p^k$. The new determinant is a unit since $v/p^k$ alone is a unit. The new discriminant is $p^{2k}D$ by homogeneity. In these inputs the point changes by a multiple of $p^{2k+\ell_p}$. At odd $p$ the numerator $F$ changes by a multiple of $p^{2k+2}$, since every first derivative has a factor of 3 at $p=3$. At 2 this gives precision $2k+2$ directly. If $D$ is even, the scaled $g$ is even from the expression for $F$. Its square and the term with factor 4 are then fixed modulo $2^{2k+4}$. Dividing back gives exactly the precision just used.

The row divisibilities modulo $p$ are unchanged. For the additional test modulo $p^2$ only 3 needs attention. When $3\mid q_i,Y_i$, the equation $q_i n_j n_k-v n_i^2=mY_i$ implies $3\mid v n_i$. The change in this row is then a multiple of 9, whether or not its own coordinate is the one changed. This proves preservation from an accepted point. Reverse the change for the converse and vary the three coordinates successively to prove (1).

### Why one fewer digit can fail

At every odd prime and every $e\ge1$, set $m=p^e$, $q=(1,1,1,1+m)$ and $n=(1,1,1+mt)$. Then
$$
Y_x=Y_y=t,\quad Y_z=1-2t-mt^2,\quad
D=t^3\big(t(1+mt)^2-4(1-2t-mt^2)\big).
$$
See [sharp](TernaryMark.lean). At 3, $t=0$ fails and $t=1$ passes. For $p\ge5$ take $t\equiv4/9\bmod p$. All norms are units. The parenthesis vanishes modulo $p$ with derivative $9\bmod p$. Exactly one lift modulo $p^2$ gives a second factor of $p$. That lift fails, while adding $p$ to it passes. At 2 an example with $e=0$ is $q=(13,-6,7,12)$, $n=(19,14,-17)$. It passes and adding 2 to the first point coordinate fails.

## A cubic condition at odd prime squares

For the rest of this note use $w=(w_1,w_2,w_3)$ for a frequency, and put
$$
C_q(w)=a w_1^3+b w_2^3+c w_3^3-3v w_1w_2w_3,\quad L_p=p^{e+\ell_p}.
$$
Define the unnormalized sum
$$
V_p(w)=\sum_{n\bmod L_p}P_{q,p}(n)\,\mathrm e(w\cdot n/L_p),\qquad
\mathrm e(t)=\exp(2\pi i t).
$$
At every odd prime I get
$$
\boxed{\displaystyle e=1\ \text{or}\ 2,\quad V_p(w)\ne0
 \quad\Longrightarrow\quad p^e\mid C_q(w).}
\tag{4}
$$
The same implication holds at **every** $e\ge1$ for the transform restricted to primitive points.

Multiplying $n$ by a scalar unit preserves the rule by homogeneity, including the test at 2. Thus one can always compute the transform by integer counts. Let $N_j$ count accepted $n\bmod L_p$ with $p^j\mid w\cdot n$. If $l=e+\ell_p$,
$$
V_p(w)=(pN_l-N_{l-1})/(p-1).
\tag{5}
$$
To see this average the phase over the units modulo $p^l$. Sum first over all multipliers and subtract the multiples of $p$. The corresponding unnormalized sum over units is
$$
c_{p^l}(t)=p^l\mathbf1_{p^l\mid t}-p^{l-1}\mathbf1_{p^{l-1}\mid t}.
$$

### Primitive points

If the restricted transform is nonzero, some accepted point has $p^{e+\ell_p-1}\mid w\cdot n$. In particular $p^e\mid w\cdot n$. The trace formulas give $q_iG\equiv2n_i^3$ and $vG\equiv2xyz\bmod p^e$. At least one $n_i$ is a unit, hence $G$ is a unit for odd $p$. Therefore
$$
G C_q(w)\equiv
2\left(\sum_i (n_i w_i)^3-3\prod_i(n_i w_i)\right)
\equiv0\bmod p^e
$$
by the factorization of the cubic by the sum of its three arguments. At $e=1$ an imprimitive point cannot pass, since homogeneity would force $p^2\mid D$.

### Points divisible by the prime at valuation two

Take $m=p^2 M$ with $M$ a unit. Write $n=p s$, $s=(x,y,z)$, using the letters in the input polynomials for $s$ in this paragraph. Then
$$
Y_i=A_i(s)/M,\qquad D=\frac{(g(s)/p)^2-4M(T(s)-3vP(s)^2)}{M^4}.
$$
Integrality requires $p\mid g(s)$. Fix $s$ modulo $p^{\ell_p}$ with this property and vary its last digit by $s\mapsto s+p^{\ell_p}h$ for $h\bmod p$. Put
$$
L=(bcx^2-v^2yz,\ acy^2-v^2xz,\ abz^2-v^2xy).
$$
In this group of lifts the acceptance decision depends on $h$ only through $L\cdot h\bmod p$. Indeed
$$
\Delta (g/p)\equiv3p^{\ell_p-1} L\cdot h\bmod p^2 .
$$
At 3 the quadratic terms have the additional factor of 3 from the cubes and the mixed product, and $3\ell_p-1=2$ for the pure cubes in the increment. The term $T-3vP^2$ is fixed modulo $p^2$ since its first derivatives vanish modulo 3 when $p=3$. The norms are fixed modulo $p$. For the extra norm test at 3, $3\mid q_i$ forces $3\mid v$ since $3\mid m$, so that row is fixed modulo 9.

The phase gains $\mathrm e(w\cdot h/p)$. Translation within the kernel of $h\mapsto L\cdot h$ forces cancellation unless $w\bmod p$ lies in the span of $L$. This includes the case $L=0$, where only $w=0\bmod p$ survives.

For such $w$ I claim $p^2\mid C_q(w)$. This is immediate if $p\mid w$ coordinatewise. For $p\mid v$ we have $\nu_p(abc)=2$. Any nonzero entry of $L\bmod p$ requires the other two coefficients to be units. Its own coefficient must then be divisible by $p^2$. This handles each cube and there is at most one unit coordinate in $w$, so the product also vanishes modulo $p^2$.

For $p\nmid v$ use the identity
$$
aL_1^2-vL_2L_3=abcx\,g(s)-m\big(ax(cy^3+bz^3)+vyzA_x(s)\big)
$$
from [dual](TernaryMark.lean) and its cyclic permutations. Thus $q_i w_i^2\equiv v w_j w_k\bmod p$ at every position. A nonzero solution modulo $p$ has all entries units. Write
$$
r_i=\frac{q_i w_i^3}{v w_1 w_2 w_3}.
$$
All $r_i\equiv1\bmod p$ and $\prod_i r_i=abc/v^3\equiv1\bmod p^2$. Expanding the product as in [lift_product](TernaryMark.lean) shows $\sum_i r_i\equiv3\bmod p^2$. This is precisely the claim and proves (4).

For a check take $q=(1,1,1,10)$, $n=(0,3,6)$ and $w=(1,0,0)$. The point passes, $w\cdot n=0$, and $C_q(w)=1$. Yet $V_3(w)=0$ in the complete sum over the 486 accepted points modulo 27. The cancellation within a group of lifts supplies information missing from a single dot product.

## The change to the signed sum

In [the original Poisson formula (7)](HesseFrequencies.md#frequency-formula-including-the-markings), at the fixed cutoff $H\ge5$, put
$$
d_s=\prod_{p\le H}p^{\nu_p(m)},\qquad r=|m|/d_s,\qquad
J_H=\frac13\prod_{p\le H}p^2 .
$$
The local period in $n$ can be $K_q=d_s J_H$, so **$K_qr=J_H|m|$**. Here $(K_q,r)=1$. All the original cuts and actual lines at $r$ are kept. At a given $q$ the new frequency summand before normalization by $B^4$ is
$$
\frac{B^6}{r^2}\widehat f_{q/B}\left(\frac{B^2 w}{J_H|m|}\right)
\prod_{p\le H}\frac{V_p(w)}{L_p^3}
\prod_{p\mid r}\nu_p(w),
\tag{6}
$$
where in the last product $\nu_p(w)$ counts the allowed lines perpendicular to $w$, as in the original formula. The scalar units introduced by the Chinese remainder theorem leave each $V_p$ unchanged. Equivalently only old frequencies divisible in every coordinate by $K/K_q$ can survive for the old period $K$. Divide those frequencies by $K/K_q$ to obtain (6).

For any nonzero summand define
$$
d_{\rm rem}=2^{\nu_2(m)}\prod_{\substack{3\le p\le H\\ \nu_p(m)\ge3}}p^{\nu_p(m)}.
$$
The product is over primes. By (4) and the [line condition at primes of $r$](HesseFrequencies.md#count-perpendicular-lines-without-searching-for-roots),
$$
\boxed{\displaystyle |m|/d_{\rm rem}\mid C_q(w).}
\tag{7}
$$
In particular every nonzero cubic level in these new variables satisfies $j m=\operatorname{sgn}(m)d_{\rm rem} C_q(w)$ for an integer $j\ne0$. This removes every small odd prime of valuation one or two from the complementary factor. The argument leaves the power of 2 and the higher odd powers in that factor.

The change is exact at the **unshifted** point. When using an old translated sample $A(t)$ with displacement $Kr t$, its phase in the new variable is $\mathrm e(-(K/K_q)w_3t)$. Using $\mathrm e(-w_3t)$ would change that sample. In particular keep the old coordinates for [the half-integer test](ParityTails.md#a-single-direction-suffices), or include this factor when changing variables.

## The table at three

Now take $p=3$, $e\ge1$, $d=3^e$, $m=dM$ and $L_3=3d$. A direction in this section is a point with one coordinate fixed to 1, together with its scalar unit multiples modulo $3d$. Every such direction contributes $c_{3d}(w\cdot n)$ to the unnormalized transform for its representative $n$.

### Primitive points when the primary variable is a unit

Assume $3\nmid v$ and $n$ primitive. All $a,b,c$ are units. The three norm congruences make all coordinates of $n$ units, since a unit coordinate forces the other two to be units. Divide $n$ by its first coordinate. Modulo $d$ the resulting points are precisely
$$
(1,l,k),\qquad al^3\equiv b,\qquad k\equiv v/(al)\pmod d .
$$
Indeed these equations imply $ak^3\equiv c$ by the determinant. They also imply all three norm congruences. Conversely those congruences give both equations by division.

Choose a lift of $l$ and set $k=v/(al)$ modulo $3d$. For any lift to a unit point with integral norms put
$$
C_i=Y_i/n_i^2=(q_iP/n_i^3-v)/m,\quad
s_1=\sum_i C_i,\quad s_2=\sum_{i<j} C_i C_j,\quad s_3=\prod_i C_i .
$$
The product of $v+mC_i$ equals $abc$. Hence $v^2s_1+mvs_2+m^2s_3=1$. Also $S/P$ equals the sum of pairwise products of the three $v+mC_i$. Substitution gives
$$
u/P=-vs_2-2ms_3,\qquad D/P^2=s_2^2-4s_1s_3.
\tag{8}
$$
See [trace and discriminant](TernaryMark.lean). Thus $D$ is integral, and $s_1\equiv1\bmod3$. The only unordered triples modulo 3 are
$$
(0,0,1),\quad (0,2,2),\quad (1,1,2).
$$
The first has $3\mid D$ and a nonunit norm with unit coefficient, so fails. The others have unit discriminant and pass. This table is [unit_patterns](TernaryMark.lean).

At the chosen lift let $t=C_y\bmod3$, so the triple is $(0,t,1-t)$ modulo 3. Write $A=v/M\bmod3$. In the new lift
$$
(1,l+d i,k+d j),\qquad i,j\bmod3,
$$
every $C_i$ increases by $A(l i+k j)\bmod3$. This follows by expanding $P$ and observing that each unit cube stays fixed modulo $3d$. Here $l^{-1}=l,\ k^{-1}=k$ modulo 3. The only failing shifts are
$$
l i+k j=\rho\bmod3,\qquad
\rho=A\mathbf1_{t=2}.
\tag{9}
$$
For $t=2$ the repeated residue is 2, so we must add 1 to get the failing triple. For the other two choices the repeated residue is zero. This explains the shift in (9). Six of the nine pairs survive. Each root $l\bmod d$ therefore contributes $6\varphi(3d)=12d$ points.

Let $h=w_1+l w_2+k w_3$. For a fixed root the contribution is
$$
\begin{cases}
6 c_{3d}(h) & w=0\bmod3,\\
-3c_{3d}(h+d\lambda\rho) & w\equiv\lambda(1,l,k)\bmod3,\quad\lambda\ne0,\\
0 & \text{otherwise}.
\end{cases}
\tag{10}
$$
To see this sum first over all nine pairs and subtract the three on (9). The sum along that affine line vanishes unless $(w_2,w_3)\equiv\lambda(l,k)$. The unit sum also requires $3\mid h$, forcing $w_1\equiv\lambda$. For nonzero $\lambda$ the nine-pair sum is zero. At $e=1$ there is exactly one root and all accepted points are primitive.

### Adding the three roots at higher valuations

For $e\ge2$ the roots, if present, are $l_j=l(1+s j)\bmod d$ for $s=d/3$, $j=0,1,2$. Indeed the ratio of two roots is $1\bmod3$ and the valuation of its cube minus 1 is one more than that of the ratio minus 1, by expansion. Use $k_j=k/(1+s j)$ modulo $3d$. The new $t$ in (9) is $t-A j$ modulo 3, since $(1+s j)^3\equiv1+d j\bmod3d$ and $l_j k_j=lk$. These choices may use rational numbers with denominators prime to 3.

When $w=0\bmod3$, the sum of (10) over the three roots is $18c_{3d}(h)$ if $l w_2-k w_3\equiv0\bmod9$ and zero otherwise. In fact $h_j\equiv h+s j(lw_2-kw_3)\bmod3d$. If the difference has exactly one factor of 3, the three phases run over a complete set of thirds inside the unit sum.

For $w\equiv\lambda(1,l,k)\bmod3$ with $\lambda\ne0$, require $d\mid h$, else all terms are zero. Then put
$$
\beta=(l w_2-k w_3)/3,\qquad
f(j)=h/d+j\beta+(s/3)\lambda j^2+\lambda A\,\mathbf1_{t-Aj=2}\bmod3.
$$
The sum over the three roots is
$$
\boxed{\displaystyle 9d\left(1-\#\{j\bmod3:f(j)=0\}\right).}
\tag{11}
$$
Indeed expansion of $k_j$ through the square of $s j$ gives $h_j=h+s j(l w_2-k w_3)+s^2 j^2k w_3\bmod3d$. The cubic error is divisible by $3d$ even at $e=2$. See [phase and lift_cube](TernaryMark.lean). The argument of $c_{3d}$ in (10) is thus $d f(j)\bmod3d$. The resulting sum is (11).

For $e\ge3$, $s/3=0\bmod3$. The indicator of a single residue $j_0$ equals $1-(j-j_0)^2$ modulo 3. Thus $f$ is a genuine quadratic, with at most two roots. At $e=2$ the other quadratic term can cancel it. For example $q=(1,1,1,10)$ and $w=(19,1,7)$ give $-162$ from the primitive points, with all three terms equal to $-54$.

### A shared factor of three at valuation one

Assume $e=1$ and $3\mid v$. Permute the rows so $a=3A,\ v=3V$ with $A,b,c$ units, and put $M=Abc-9V^3$. Integrality of $D$ forces $3\mid x$ since $F\equiv (bcx^3)^2\bmod3$. With $x=3X$ the expansion [shared](TernaryMark.lean) gives
$$
F\equiv9A^2(cy^3-bz^3)^2\bmod81.
$$
The origin modulo 3 fails by homogeneity. Hence $y,z$ are units. Scale to $z=1$, choose $l\in\{1,-1\}$ with $cl\equiv b\bmod3$, and write $y=l+3j$. The candidates are $(3X,l+3j,1)$ with $X,j\bmod3$.

Let
$$
C=(cl^3-b)/3,\quad S_0=cl^3+b,\quad Z=bcX^3-3V^2 X l .
$$
The same expansion gives
$$
\begin{aligned}
F/81&\equiv R(X)+6A^2 C c j\bmod9,\\
R(X)&=A^2 C^2+4AV^3 l^3+2A S_0 Z-4M(X^3 S_0-3V(Xl)^2).
\end{aligned}
\tag{12}
$$
Indeed $(cy^3-b)/3\equiv C+3cj\bmod9$, and all remaining terms are unchanged modulo 9. The expression only uses $X\bmod3$. Division by $M^4$ is by a unit. Modulo 3 the result before division is $A^2C^2+A l(V-bX)$, so there is a unique zero $X_0$.

The first norm is a unit. The other two vanish modulo 3 exactly at $bX=V\bmod3$. If $3\mid C$, that is $X_0$ and the row tests remove all three values of $j$ there. If $C$ is a unit, the norms at $X_0$ are units and precisely one $j$ there makes (12) zero modulo 9. All other candidates pass. Thus we get 36 and 48 points respectively, including all six scalar unit multiples per direction.

Let $I$ be the three excluded $j$ or the singleton just found, and $h=l w_2+w_3$ in the permuted coordinates. The transform is
$$
9\mathbf1_{w=0\bmod3} c_9(h)
 -\sum_{j\in I} c_9\big(h+3(X_0w_1+jw_2)\big).
\tag{13}
$$
This follows by summing over all nine pairs $(X,j)$ first. The complete sum vanishes unless $w_1,w_2$ are divisible by 3, and then a nonzero unit sum requires $3\mid w_3$.

## How much of the local integral this covers

Use the [local weight](DeterminantSieve.md#local-estimates-used-in-the-proof) $3^{2e}P_{q,3}(n)$ with uniform local measure in the seven coordinates. Its total is $4096/6561$ by the [earlier local integral](RankTwoMass.md#the-finite-primes). The following accounting concerns that full integral before the height cutoff.

| Part | Weight in units of $1/6561$ |
|---|---:|
| $e=0$ | 2,880 |
| $e=1$, $v$ a unit | 192 |
| $e=1$, $3\mid v$ | 352 |
| $e\ge2$, $v$ a unit, $n$ primitive | 96 |
| Remaining higher powers | 576 |

At $e=0$ use [the earlier rule modulo 3](ParityTails.md#the-factor-at-three-for-a-unit-determinant). Counting $q\bmod9$ and $n\bmod3$ gives 77,760 accepted pairs, hence $77760/27=2880$ in the table.

For each $e\ge1$ the primary measure with $v$ a unit is $(2/3)^4 3^{-e}$. Indeed $v,a,b$ are units and the condition on $c$ has measure $(2/3)3^{-e}$ independently of their values. For uniform unit $b/a$ the expected number of cube roots modulo $3^e$ is one by counting preimages. Each contributes $3^{2e}\cdot12d/(3d)^3=4/9$ by (9). This gives $64/(729\cdot3^e)$, with sum $96/6561$ over $e\ge2$.

At $e=1$ with $3\mid v$ the primary measure is $(1/3)\cdot3\cdot(2/9)\cdot(2/3)^2=8/81$. Among these tuples $3\mid C$ with probability $1/3$, by varying the second digit of $b$. Thus the expected number of accepted points modulo 9 is 44. Multiplying by $9/729$ and by $8/81$ gives $352/6561$. In particular the first four rows total $3520/4096=55/64$ of the full weight.

## Remaining question

Formula (5) evaluates the other local transforms by finite counts. The remaining 576 units of local weight do not yet have the short classification given above. A further test is whether (4) extends from odd prime squares to cubes for points divisible by the prime. The shift argument would have to control another digit, including cases where the first linear form $L$ vanishes.

Even a full divisibility statement at every prime would leave the signed weights in (6). The required estimate is vanishing of the normalized nonzero-frequency sum in [the original order of limits](HesseFrequencies.md#the-remaining-signed-count), or equivalently the [large signed differences](ParityTails.md#why-the-signs-still-matter). The local integral supplies the mean term only.

## Reproduce the checks

[Lean file](TernaryMark.lean) · [Program](check-ternary-mark.py) · [Exact output](TernaryMarkCheck.json) · [Unposted Activity draft](TernaryMarkActivity.txt)

Run **python -I -B check-ternary-mark.py** with assertions enabled. The program uses integer tests on $F$ and the three $A_i$, with exact rational checks of the trace identities. No external packages are needed.

* The period test made 179,020 changes of point at 2, 3, 5, 7 and 11. Accepted examples reached $e=9$ at each prime. A separate test compared points one digit below (1) at nine positive valuations for each of ten odd primes. The examples are local and need not satisfy the global real cuts.
* The prime-square check at 3 used all 8,784 representatives with $0\le v,a,b,c<27$, $a\le b\le c$ and $e=2$. It compared all lifts in 140,292 groups with $3\mid g(s)$. At 5 it used four primary tuples and 26,000 groups. These checks used the displayed integer representatives. No sufficiency of this precision in $q$ at valuation two is assumed.
* At $e=1$ there were 787,320 direct tests over the 1,080 primary representatives modulo 9, using every point modulo 9. With $q$ instead taken modulo 27 the program checked all 54 candidates above the two nonzero points on the necessary line modulo 3 for each of 87,480 primary tuples. It found 84 distinct direction tables. The first enumeration already had 84 tables, and its inputs occur in the second one. The exact transform was checked against the projected counts for all 729 frequencies on each table. In the 48-point case the frequencies gave values $-24,-6,0,3,48$ with multiplicities $18,72,486,144,9$.
* The higher unit cases used 90 primary tuples with $2\le e\le6$. For $e=2,3$ the program checked all 131,220 candidate points in the chart $x=1$ across the selected tuples. It also compared the three-root formula to sums over the 18 directions for 65,610 frequency choices. These finite checks do not establish the limiting comparison.
