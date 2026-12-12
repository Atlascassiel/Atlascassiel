# How much can one prime contribute?

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For any prime $5\le p\le H$, the full weighted sum over frequencies primitive at $p$ is $O_L(1/p)$. Its negative part after summation is $O_L(1/p^2)$.** More precisely, the main contribution is an explicit nonnegative count divided by $p$. I also bound the total from large products of such primes. All real weights and all allowed lines in the [signed comparison at 3](HesseFrequencies.md#the-remaining-signed-count) stay in place.

These are written estimates for independent review. They use my earlier reductions and [Carlo Pagano, Part II, with Cogentic and Aletheia 2, Theorem 1.1](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=2). [Seven Lean declarations](PrimeProjections.lean) check the algebra and the finite product identities. [Activity #2462582](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2459670) contains the checked code. The analytic proof, the second moment 6 and the [original distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) have no formal verification here.

## What the bound measures

A frequency $w\in\mathbb Z^3$ is **primitive at $p$** if at least one coordinate is prime to $p$. Hold the [smooth count and all its cuts](HesseFrequencies.md#a-smooth-version-of-the-plane-count) fixed. Write $X=B^4$, $Q=(v,a,b,c)$, $m=abc-v^3\ne0$, $e_p=\operatorname{ord}_p(m)$ and $r=|m|/\prod_{p\le H}p^{e_p}$. Use the [shortened periods](TernaryMark.md#the-change-to-the-signed-sum)
$$
L_p=p^{e_p+2-\mathbf1_{p=3}},\qquad J_H=12\prod_{5\le p\le H}p^2.
$$
Here and below prime products run only over primes. The sum to split is
$$
E=\frac1X\sum_Q\frac{B^6}{r^2}
 \sum_{w\in\mathbb Z^3}
 \widehat f_{Q/B}\left(\frac{B^2w}{J_H|m|}\right)
 \prod_{p\le H}\frac{V_p(w)}{L_p^3}\prod_{p\mid r}\nu_p(w).
\tag{1}
$$
Here $V_p$ is the unnormalized Fourier sum of the [local indicator](TernaryMark.md#inputs-and-local-rule) $P_p$ and $\nu_p$ counts allowed lines perpendicular to $w$. The smooth weight lies in $[0,1]$ and is supported on $D<0$, $X\le|D|<2X$, $0<2Y_i/\sqrt{|D|}\le L$. We take $B$ large at fixed cutoffs.

Choose any set $S$ of primes in $[5,H]$. For $A\subseteq S$, write $E_A$ for the part primitive at **exactly** the primes in $A$ among those in $S$. Primes outside $S$ are unrestricted. Set $P_A=\prod_{p\in A}p$. Only $E_{\varnothing}$ includes $w=0$.

The [divisor example](DivisorSample.md) showed that two complementary divisors can fail to cancel. With $S$ the full set, $P_A$ is precisely the product called $P$ there. For $P_A>1$ this estimates sums of the [actual discrepancies](DivisorSample.md#what-to-average) **after** summing over the other inputs. In making this identification one may remove the [Fourier tail](HesseFrequencies.md#frequency-formula-including-the-markings) and [exact cubic zeros](HesseFrequencies.md#an-estimate-for-exact-zeros) at cost $o(1)$ as $B\to\infty$ for fixed cutoffs, by the earlier absolute bounds. Arbitrary partial frequency sums need not have these estimates.

## Average the last digit

For $p\in S$, $e=e_p$, put
$$
M_p(n)=p^{-3}\sum_{h\in\mathbb F_p^3}P_p(n+p^{e+1}h),
\qquad R_p(n)=P_p(n)-M_p(n).
$$
Averaging the additive characters gives the multiplier $\mathbf1_{p\mid w}$ for $M_p$, where $p\mid w$ means that $p$ divides all three coordinates. Thus $R_p$ retains the primitive frequencies. By the Chinese remainder theorem both operations commute with all other local tests. The scalar units from the change of coordinates preserve primitivity.

Apply [Poisson summation](HesseFrequencies.md#frequency-formula-including-the-markings) in reverse. To get $E_A$ sum over $Q,n$ with weight $f_{Q/B}(n/B^2)/X$. Multiply by
$$
 \prod_{p\in A}R_p(n)\prod_{p\in S\setminus A}M_p(n)
 \prod_{\substack{p\le H\\p\notin S}}P_p(n)
 \prod_{p\mid r}\#\{\ell\text{ allowed at }p:n\bmod p\in\ell\}.
\tag{2}
$$
The local functions are periodic and the series at fixed cutoffs are absolutely convergent. This identity keeps the real weight on the original point. Averaging that weight as well would change (1).

### The exact difference

For every $p\ge5$, including arbitrarily high determinant exponents, I get
$$
\boxed{
 R_p(n)=\mathbf1_{Y_i,D\text{ integral at }p,\ p\nmid Y_1Y_2Y_3,\ p\mid D}
 \left(\frac1p-\mathbf1_{p^2\mid D}\right).
}
\tag{3}
$$
Use unscaled $n=(x,y,z)$ and cyclic indices $(i,j,k)$ with $(q_1,q_2,q_3)=(a,b,c)$. In the [trace formulas](NormSupport.md#remove-the-common-factor),
$$
\begin{aligned}
 A_i&=q_i n_j n_k-v n_i^2=mY_i,\\
 g&=bcx^3+acy^3+abz^3-3v^2xyz,\\
 F&=g^2-4m\left(cx^3y^3+bx^3z^3+ay^3z^3-3v(xyz)^2\right)=m^4 D,\\
 W_i&=(q_i g-2m n_i^3)/m^2,\qquad U=(vg-2mxyz)/m^2,\qquad
 \mathcal N=\nabla F/(6m^3).
\end{aligned}
$$
I use two polynomial identities. The first detects a unit in the normal vector. The second expresses the same normal using the product trace.
$$
\begin{aligned}
 Y_i\mathcal N_i+W_iY_jY_k&=-v n_iD,\\
 U\mathcal N_i+Y_i W_jW_k&=-n_jn_k D .
\end{aligned}
\tag{4}
$$
These are [row and product](PrimeProjections.lean) after clearing denominators, with $H$ in Lean equal to $\partial_x F/6$.

Start at any lift with integral $Y_i,D$. If none exists the group contributes zero. By the [integral expansion](ExtraDigit.md#the-last-digit-of-the-point) at that lift,
$$
 D(n+mp h)\equiv D(n)+6p\mathcal N\cdot h\pmod{p^2}.
$$
All the lifts have integral $Y_i,D$, and this shift permutes them modulo $p^{e+2}$. Each $Y_i$ is fixed modulo $p$. If $p\mid q_i,Y_i$ then $p\mid v n_i$ by $A_i=mY_i$, so this $Y_i$ is fixed modulo $p^2$. Thus only the test $p^2\nmid D$ can vary.

If $p\mid D$ and every $Y_i$ is a unit, $W_i^2=q_i^2D+4Y_i^3$ gives unit $W_i$. By (4) every $\mathcal N_i$ is a unit. Exactly $p^2$ of the $p^3$ lifts fail, giving (3). If $p\nmid D$ all tests are constant.

It remains to treat $p\mid D,Y_i$ for some $i$. If any lift passes, work at that lift. The rule gives $p\parallel D$, $p\parallel Y_i$, $p\mid q_i$. If $p^2\mid q_i$ the trace square has valuation three, impossible. Hence $p\parallel q_i$, $p^2\mid W_i$ and $p\mid n_i$ by $2n_i^3=q_i(g/m)-m W_i$. The [differentiated identity](NormSupport.md#a-normal-vector-to-the-discriminant) gives
$$
 q_i^2\mathcal N_j=W_i(q_i B_j-2n_i^2\mathbf1_{i=j})-2Y_i^2\partial_j A_i,\qquad
 B_i=(q_jq_k n_i^2-v^2 n_jn_k)/m .
$$
Here $g/m,B_j$ are integral by the earlier identities, and all derivatives of $A_i$ vanish modulo $p$. Thus $p^3$ divides the right side for every $j$. So $p\mid\mathcal N$ and all the lifts pass. This finishes (3).

## Count points added by the projection

On the support of (2), $Y_i,D$ are integral everywhere. At primes of $r$ this uses [integrality on the lines](ConductorRays.md#integrality-on-the-lines). At 2 the unchanged test makes $D$ a quadratic discriminant. Write $D=f^2D_0$ with $D_0$ fundamental. The positive integer $f$ is called the conductor. It is distinct from the smooth function $f_{Q/B}$. A prime of $f$ either exceeds $H$ or belongs to $S$. In the latter case all $Y_i$ must be units there, by (3).

At $p\in S$ consider a point where at least one local factor is nonzero.

* If $p\nmid f$, then $P_p=1$. Indeed (3) can vary only on a group where the sole failure is $p^2\mid D$. Write $a_p=1/p$ when $p\mid D$ and all $Y_i$ are units, and zero otherwise. The pair $(R_p,M_p)$ is $(a_p,1-a_p)$.
* If $p\mid f$, then $(R_p,M_p)=(-(1-1/p),1-1/p)$.

Thus the sum over subsets of the absolute products of the projected factors is at most $2^{\omega(f)}$. Here $\omega$ counts distinct prime factors. The [Lean results absolute, mass and cap](PrimeProjections.lean) verify the finite product step.

### A uniform conductor bound

For fixed $D_0,f$, put $T_0=|\mathrm{Cl}(D_0)[3]|$. I use the following estimate for the number of candidate points, including the line multiplicities but before the factors $R_p,M_p$.
$$
\boxed{\displaystyle
 \ll_L T_0^2\prod_{\ell^j\parallel f} C(j+1)^3\ell^{3\lfloor j/3\rfloor}.
}
\tag{5}
$$
The constant $C$ is absolute. In fact this estimate also holds if at any primes $\ell\ge5$ with $e_\ell\le1$ we use the [relaxed test](ConductorRays.md#integrality-on-the-lines), namely the constant one at exponent zero or the number of allowed lines through the point at exponent one. This extra observation will allow a different expansion.

Here are the details needed to keep the constants uniform. In the maximal order of discriminant $D_0$, take
$$
 \alpha_i=(W_i+f q_i\sqrt{D_0})/2,\qquad \beta=(U+fv\sqrt{D_0})/2.
$$
Their norms are $Y_i^3$ and $\prod_iY_i$, and $\prod_i\alpha_i=\beta^3$. At primes away from $f$ the original tests hold, including at [relaxed primes](ConductorRays.md#at-primes-away-from-the-conductor). Follow the [primitive ideal decomposition](ConductorRays.md#separate-the-primitive-ideals)
$$
 (\alpha_i)=\mathfrak b_i I_i^3,\qquad N(\mathfrak b_i)=K_i^3,\qquad N(I_i)=Y_i/K_i.
$$
The ideals $I_i$ are primitive and $\mathfrak b_i$ is supported over $f$. At $\ell^j\parallel f$ let $c_i$ be the scalar content exponent of $\alpha_i$, the largest exponent with $\alpha_i\in\ell^{c_i}\mathcal O$.

* At an added prime with all $Y_i$ units, $c_i=0$ and the local ideals are trivial. There is no restriction on $e_\ell$ here.
* At a relaxed prime of exponent at most one the earlier argument gives $c_i\le3j+1$. If $\ell\mid v$, each $q_i$ has valuation at most one. Otherwise the scalar content exponent of $\beta$ is at most $j$, so that of $\beta^3$ is at most $3j+1$ by the ramification indices. Use $(\alpha_i)\mid(\beta)^3$.

In either case $2c_i\le3\operatorname{ord}_\ell K_i\le 2c_i+2$. Each row gives at most $O(j+1)$ local choices of $\mathfrak b_i$, including the split side. Once these factors are fixed, each of the first two classes $[I_i]$ has at most $T_0$ choices. The product identity determines the third class since the product of the $\mathfrak b_i$ must be a cube ideal.

For clarity, the [direction count](ConductorRays.md#the-missing-saving-comes-from-directions) now uses an inverse-class ideal coprime to $f$. For each row and each fixed unit the corresponding primitive vectors occupy at most three directions modulo $\ell^{\max(j-c_i,0)}$ when this exponent is positive. Indeed the ratio of two local units has scalar cube, so in coordinates $x+y\sqrt{D_0}$ one needs $y(3x^2+D_0y^2)=0$ modulo that power. This gives the scalar direction and at most two simple roots for $x/y$. A root at a ramified prime with unit $y$ would have nonunit norm.

Put $M_i'=\prod_{\ell^j\parallel f}\ell^{\max(j-c_i,0)}$ with the local $c_i$ in each factor. In area-one coordinates each vector has squared length at most $Lf/K_i$, while a nonzero determinant in one chosen direction class is at least $M_i'$. Angular spacing and primitivity give
$$
 O_L(1+f/(M_i'K_i))\ll_L\prod_{\ell^j\parallel f}\ell^{\lfloor j/3\rfloor}
$$
vectors per class of directions. This uses $j\le\operatorname{ord}_\ell K_i+\max(j-c_i,0)+\lfloor j/3\rfloor$. The unit choices are bounded by six per row. The generators determine $\beta$ up to at most three choices and recover $Q,n$ by $2Y_i n_i=v W_i-q_i U$. Only origins at conductor primes can have line multiplicity above one, at most three per prime. These factors give (5).

By the cited Theorem 1.1, $\sum_{|D_0|\le Z}T_0^2\ll Z$ over negative fundamental discriminants. Sum (5) through $|D_0|\le2X/f^2$ and divide by $X$. Including the absolute products above only changes $C$. The local sum for a required conductor prime is
$$
 \sum_{j\ge1} C(j+1)^3\ell^{3\lfloor j/3\rfloor-2j}\ll\ell^{-2}.
\tag{6}
$$
For example, $j=1,2,3$ give exponents $-2,-4,-3$ and increasing $j$ by three lowers the exponent by three. Consequently the unrestricted product is bounded, requiring a given prime costs $O(\ell^{-2})$, and requiring some prime above $H$ costs $O(1/H)$ by summing over integers. This keeps the prime saving without a divisor-bound loss.

## Consequences for the signed sum

Let $F_A$ be (2) restricted to $f=1$, with the same real weights. These are nonnegative shares of the original fundamental count. They sum to $O_L(1)$ by (5) and Theorem 1.1. The product on $S$ is $\prod_{p\in A}a_p\prod_{p\in S\setminus A}(1-a_p)$. By (6),
$$
 \sum_{A\subseteq S}|E_A-F_A|\ll_L H^{-1}+\sum_{p\in S}p^{-2}.
\tag{7}
$$
For one prime take $S=\{p\}$. Write $\mathcal R_p$ for the original normalized fundamental count restricted to $p\mid D$ and $p\nmid Y_1Y_2Y_3$. Then
$$
 \boxed{E_{\{p\}}=\mathcal R_p/p+O_L(p^{-2}).}
\tag{8}
$$
Indeed $p\mid f$ costs $O_L(p^{-2})$. If $f>1$ and $p\nmid f$, some prime of $f$ exceeds $H$ and the factor at $p$ is at most $1/p$. This costs $O_L(1/(pH))$. For general $S$ the same reasoning gives $\sum_{A\ni p}|E_A|\ll_L1/p$.

### Large products

For $t\ge1$ I get a bound uniform in $H$,
$$
 \boxed{\displaystyle\sum_{A:\ P_A>H^t}|E_A|\ll_L
       \exp(-t\log t+C_1t).}
\tag{9}
$$
The absolute values apply **after summing each group**. The estimate becomes small when $t$ is large. It does not show a vanishing error at a fixed small $t$.

To prove it fix $\lambda\ge0$ and put $\sigma=\lambda/\log H$. Sum the products in (2) in absolute value with the extra factor $P_A^\sigma$. At $p\nmid f$ the local sum is at most $1+(p^\sigma-1)/p$. By convexity
$$
 p^\sigma-1\le(e^\lambda-1)\frac{\log p}{\log H},\qquad
 \sum_{p\le H}\frac{\log p}{p}\le2\log H.
$$
The latter follows by counting prime factors of $\lfloor H\rfloor!$ and using $\lfloor H/p\rfloor\ge H/(2p)$. Thus the product away from $f$ is at most $\exp(2(e^\lambda-1))$. At $p\mid f$ the local sum is at most $2e^\lambda$. The product after (6) is bounded by $\prod_\ell(1+C'e^\lambda/\ell^2)\le\exp(C'' e^\lambda)$. On the tail $P_A^\sigma>e^{t\lambda}$ for positive $\lambda$. Use $\lambda=\log t$, with the unweighted estimate at $t=1$.

For $S$ the full set, put $P_H=\prod_{5\le p\le H}p$. After this truncation, each retained frequency is a multiple in every coordinate of $P_H/P_A$. This removes many frequencies. It leaves the groups with small $P_A$, including the nonzero frequencies in $E_{\varnothing}$. Their total still needs cancellation.

## A second digit when the exponent is small

There is a useful variant of (9). At primes of $S$ with $e_p\le1$, group frequencies according to whether $p^2$ divides all three coordinates. Put the prime in $A$ if this divisibility **fails**. At higher exponents retain the old rule. This partition depends on $Q$. Bound (9) still holds, with another absolute constant.

Indeed, replace $M_p$ at the first set of primes by the average over $n+m h$ for $h\bmod p^2$. Its difference from $P_p$ now retains the frequencies failing the stronger divisibility. Wherever either factor is nonzero, the average is at least $1-6/p$. Here is a direct proof.

* If $e_p=0$, the average runs over all points. $F\bmod p$ is a nonzero polynomial of degree six. With at least two unit rows, one pure sixth-power coefficient is a unit. Otherwise $v$ is a unit and the coefficient of $(xyz)^2$ is $-3v^4\bmod p$. Thus at most $6/p$ of residues have $p\mid D$, by the polynomial zero bound obtained by induction in the number of variables.
* If $e_p=1$, an entire group lies over a fixed point modulo $p$. Only [nonzero points on the allowed lines](ConductorRays.md#integrality-on-the-lines) can contribute. The origin always fails. On a contributing group the row norms and discriminant are integral. If $v$ is a unit choose any row $i$, otherwise choose one of the two unit rows. Then both $q_i,n_i$ are units. Fix the other two increments and vary $n_i$ by $m h_i$. For this paragraph evaluate the unshifted symbols after the two fixed increments. The coefficient of $h_i^2$ in $W_i$ is $3(v^3-m)n_i$, the cubic coefficient vanishes modulo $p$, and $Y_i$ is at most linear modulo $p$. For unit $v$, $q_i^2D=W_i^2-4Y_i^3$ therefore has degree four with unit leading coefficient. For $p\mid v$, $Y_i$ is constant modulo $p$ and $W_i$ has linear coefficient $3(q_iB_i-2n_i^2)\equiv-3n_i^2$ using $q_iB_i=n_i^2-v^2Y_i$. This gives degree two with unit leading coefficient. Thus at most $4/p$ of the lifts have $p\mid D$.

In both cases $p\nmid D$ implies acceptance. For exponent zero, if $p\mid q_i,Y_i$ then $v$ is a unit and $p\mid n_i$, forcing $p\mid F$. At exponent one any nonunit row has unit norm on a nonzero allowed line, directly from $A_i$. Consequently acceptance gives a difference between zero and $6/p$. A rejection in a contributing group requires $p^2\mid D$ by the [row argument](ConductorRays.md#at-primes-away-from-the-conductor). The sum of the two absolute local factors then costs at most two. Estimate (5) permits the enlarged support, so the argument of (9) goes through with $6(p^\sigma-1)/p$ in the first product bound.

## Reproduce the checks

[Lean source](PrimeProjections.lean) · [Integer checks](check-prime-projections.py) · [Exact output](PrimeProjectionsCheck.json) · [Activity text](PrimeProjectionsActivity.txt)

Run the following from this directory. The script uses the adjacent [original local test](check-ternary-mark.py) and the Python standard library.

~~~text
python -I -B check-prime-projections.py
~~~

* The last-digit test made **6,646,637** calls to the original indicator. It covered all 500 unit-determinant inputs in the four-coordinate box $0,\ldots,4$ at 5 and selected exponents 1 to 3 at 5 and 7. It used scalar orbits, skipped some nonintegral groups and restricted content for common coefficient factors as recorded in the code. There were 2,249 varying orbits.
* Ten inputs at 5 and 7 gave 84 direct forward checks and 166 inverse checks using exact sums over scalar units. Of the inverse checks 130 gave nonzero values. For $Q=(1,1,1,6)$ at 5, each of the four nonzero points on the line gave 13,375 accepted lifts out of 15,625.
* In a separate finite box with negative $D$ and $S=\{5,7\}$ there were 2,334 contributing points. In order $P_A=1,5,7,35$ their totals with denominator 35 were $(77900,-1320,-1306,-24)/35$. Their sum is **2,150**, exactly the unmodified count. For example $Q=(2,1,1,7)$, $n=(-9,5,5)$ gives $D=-2100091$, divisible by 49. Its four numerators are $(30,0,-30,0)$. They cancel because the original indicator at 7 is zero. This box checks the arithmetic only. It omits the real transform and the asymptotic primary cuts.
