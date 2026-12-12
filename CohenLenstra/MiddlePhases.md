# Exact middle coefficients on a common grid

I subsequently [replaced the three integer interval decisions by a weight on all primitive ideals](RadialIdeals.md), leaving one signed remainder with that changed weight.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I reduce the three exact integer boundary tests to one common modulus $V$ coprime to $abc$.** On the retained support $V\ge B^{3/4}$. The average over the grid can be replaced by the real interval lengths with a power saving in the total count. I give an exact correction for the nonconstant modes. Two explicit sums using only frequencies smaller than $B^{1/16}$ bound this correction up to a power-saving error.

The calculation handles shared primes, including ramification at 2. [Six Lean results](MiddlePhases.lean) check the row identities and the translated congruence. The counting and Fourier arguments are written proofs awaiting independent review. In particular the [remaining sums](#what-would-finish-the-moment) still need cancellation. This is partial work on a moment at 3 within the [odd-prime Sylow problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

I use [Carlo Pagano's parametrization and estimates with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), the [integer reconstruction](RankTwoReconstruction.md), [local weights](RankTwoMass.md) and the [three-projection estimate](CubicDescent.md). I write $e(x)=\exp(2\pi i x)$.

## Reconstruct one row without assuming coprimality

Use the seven integers $v>0$, $(q_2,q_3,q_4)=(a,b,c)$ and $(n_2,n_3,n_4)=(x,y,z)$. Let $m=abc-v^3\ne0$ and use the [integer test](RankTwoReconstruction.md#the-integer-test) up through its local conditions. Thus $D<0$ is fundamental, the norms $Y_i$ are positive integers, and $u,w_i$ are integral. For one row drop the index. The relations we need are
$$
u^2-Dv^2=4Y_2Y_3Y_4,\qquad v w=2Y n+u q,\qquad
\ell^2\equiv D\bmod 4Y,\qquad q\ell\equiv w\bmod 2Y.
$$
Here $\ell$ is the unique residue modulo $2Y$ before testing the real inequalities. The local conditions give $r=\gcd(Y,|q|)$ squarefree, $r\mid D$ and $\gcd(Y/r,|D|)=1$. In particular $y'=Y/r$ is coprime to $q$.

Put
$$
b_*=\begin{cases}
r(D\bmod 2)&2\nmid r,\\
r((D/4)\bmod 2)&2\mid r .
\end{cases}
$$
Then $\ell\equiv b_*\bmod 2r$ and $u\equiv v b_*\bmod 2r$. Indeed at each odd prime of $r$ both $\ell$ and $u$ vanish modulo that prime by the norm equations. When $r$ is odd compare squares modulo 4 to obtain the parities. When $r$ is even, $D$ is divisible by four, both $\ell,u$ are even and
$$
(\ell/2)^2\equiv D/4\bmod2,\qquad
(u/2)^2\equiv v^2D/4\bmod2.
$$
For the second equality $Y_2Y_3Y_4$ is even. This proves both assertions at 2.

The following formula uses only input data. Write $A=(v b_*-u)/(2r)$, and take any Bézout coefficients $\lambda q+\mu y'=1$. Define
$$
h\equiv\lambda n+\mu A\pmod v .
\tag{1}
$$
Then
$$
\boxed{\frac{\ell}{2Y}\equiv\frac{u}{2Yv}+\frac h v\pmod1,\qquad
qh\equiv n\pmod v.}
\tag{2}
$$
In fact for $\ell=b_*+2rL$ and $w=q\ell+2Yk$, substitution gives
$$
q(A+vL)=y'(n-vk).
$$
The integer $h_*=\lambda(n-vk)+\mu(A+vL)$ satisfies $y'h_*=A+vL$ and $qh_*=n-vk$. Hence $v\ell=u+2Yh_*$ and $h_*\equiv h\bmod v$. This proves (2) even when $\gcd(q,v)>1$. The [first four Lean results](MiddlePhases.lean) prove these equalities, with $d=2r$ in the file.

## Split the modulus

Use the same split for every row,
$$
W=\prod_{p\mid abc}p^{\nu_p(v)},\qquad V=v/W,\qquad \gcd(V,Wabc)=1.
$$
Take the representative $b_i'\in[0,W)$ of $h_i\bmod W$ from (1). For each row set
$$
\alpha_i=\frac{u+2Y_i b_i'}{2Y_i v},\qquad
s_i\equiv (q_i W)^{-1}(n_i-q_i b_i')\pmod V .
$$
All inverses here exist. A modulus of one means a single residue. Equation (2) gives
$$
\boxed{\theta_i=\frac{\ell_i}{2Y_i}\equiv\alpha_i+\frac{s_i}{V}\pmod1.}
\tag{3}
$$
Indeed $h_i=b_i'+Ws_i\bmod v$. The [fifth Lean result](MiddlePhases.lean) verifies this congruence given an inverse. There is a reciprocal formula as well. Let $M_i=(n_i-q_i b_i')/W\in\mathbb Z$. With $k_i=(w_i-q_i\ell_i)/(2Y_i)$ the exact lift in (2) gives $M_i\equiv V k_i\bmod |q_i|$. Therefore
$$
\theta_i\equiv \frac{w_i}{2Y_iq_i}-\frac{\overline V M_i}{q_i}\pmod1 ,
$$
where $V\overline V\equiv1\bmod |q_i|$ and the displayed denominator keeps the sign of $q_i$.

**Example.** For the [field with $D=-45131$](RankTwoReconstruction.md#worked-example) we have $(v,a,b,c,x,y,z)=(6,5,1,7,47,-51,-3)$, $u=-780$, $V=6$, $W=1$. The grid indices are $(1,3,3)$. In the first row $Y=69$, so $(-780+2\cdot69)/6=-107$. Its centered residue modulo 138 is 31. The three recovered middle coefficients are $31,-43,-37$.

## The retained candidates

Use $X=B^4$ and the fixed parameters of [the signed estimate](CubicDescent.md#application-and-remaining-sum), including the small cut exponent denoted there by $h$. Below $\xi$ denotes this exponent, distinct from the row digits in (1). For the fully tested count, impose two extra cuts.
$$
v\ge B^{7/8},\qquad W\le B^{1/8}.
\tag{4}
$$
In particular $V\ge B^{3/4}$. The primary box has height $O(B)$. The first excluded set has size $O(B^{4-1/8})$. For $W=w$ write $\operatorname{rad}(w)$ for the product of its distinct prime factors. We have $w\mid v$ and $\operatorname{rad}(w)\mid abc$. Distribute each prime of the radical among the three nonzero entries. This bounds the second excluded set by
$$
\ll B^4\sum_{w>B^{1/8}}\frac{3^{\omega(w)}}{w\operatorname{rad}(w)}
\ll B^{4-1/16},
$$
since the sum with $w$ replaced by $\sqrt w$ in the denominator converges by its Euler product. Here $\omega$ counts distinct prime factors.

By the [sparse-set transfer for genuine planes](DeterminantSieve.md#how-many-genuine-representations-do-the-size-cuts-remove), these cuts discard $O(B^{4-c_0})$ genuine representations for some $c_0>0$. For example use $\kappa=1/4096$ there. The costs are $B^{3.999}$, $B^{4-3\kappa/98+o(1)}$ and $B^{4+\kappa/2-1/(16\cdot49)+o(1)}$. We use this argument **before** replacing the integer boundaries by averages.

Let $\mathcal C$ consist of the remaining seven-tuples satisfying all the [arithmetic core tests](LongProductsResidues.md#separate-the-local-weight), $X\le-D<2X$, $3Y_i^2<-D$, the nonvanishing conditions, the original determinant and norm cuts and (4). In detail the original cuts here are
$$
|m|\ge B^{3-\xi},\quad Y_i\ge B^{2-\xi},\quad
[m]_Z\prod_{p>Z}p^{\max(\nu_p(m)-1,0)}\le B^\xi.
$$
The factor $[m]_Z$ keeps every power at primes through $Z$. The real condition $3Y_i^2<-D$ just says the allowed interval is nonempty. Use the fixed boxes of sizes $O(B)$ and $O(B^2)$ for the primary and auxiliary entries as in [the real region](RankTwoMass.md#put-the-middle-coefficients-into-the-count). At this stage we have not tested $\theta_i$ against the intervals.

### A bound before the interval tests

We need
$$
\#\mathcal C\ll B^{4+6\xi+o(1)}.
\tag{5}
$$
Take $d=\prod_{p>Z,\ p\parallel m}p$. The omitted part $|m|/d$ is at most $B^{2\xi}$, since $e\le2(e-1)$ for $e\ge2$. Thus $B^{3-3\xi}\le d\ll B^3$. At each of its primes the auxiliary triple lies on an [allowed line](DualCubicFrequencies.md#the-arithmetic-of-the-frequencies). It cannot vanish modulo such a prime, as the sextic numerator would be divisible by $p^6$, making $p^2\mid D$. Write $\Lambda$ for the resulting lattice of index $d^2$ and $\Gamma=d\Lambda^*$. There are $B^{o(1)}$ choices per primary tuple.

Put $N=B^2$. Majorizing the auxiliary box by a fixed multiple of a Gaussian and applying Poisson summation as in [the earlier box estimate](DualCubicFrequencies.md#from-frequencies-to-integer-counts) gives
$$
\#\{\mathbf n\in\Lambda:\|\mathbf n\|_\infty\ll N\}
\ll \frac{N^3}{d^2}
\left(1+\#\{\mathbf u\in\Gamma:0<\|\mathbf u\|_\infty\le d/N\}\right).
$$
Indeed the Gaussian weights in a shell of radius $j d/N$ decrease exponentially in $j^2$, while the lattice counts in that box grow at most by $(1+2j)^3$ relative to the box of radius $d/N$, by [the packing argument](CubicDescent.md#shortening-on-a-line-or-plane).

Here $N^3/d^2\le B^{6\xi}$. For the nonzero frequencies apply [the auxiliary estimate (2)](CubicDescent.md#the-auxiliary-count). The cubic value $L(\mathbf u)$ is divisible by $d$ by the full-line congruence. For $L\ne0$ use dyadic $D_0\le d<2D_0$ and take
$$
U=\min(B,D_0/N).
$$
For large $B$ this lies in $[1,B]$. We have $|m/d|\ll B/U$ and $|L/d|\ll U^2/B$ with fixed constants, even in the last interval. Now (2) there gives a total $\ll_\nu B^{4+2\nu+o(1)}$ for every fixed $\nu>0$, hence $\ll B^{4+o(1)}$. The [exact zeros](SmallNormal.md#exact-cubic-zeros-in-the-enlarged-box) cost the same by taking height $O(B)$. This proves (5).

## The exact correction

For each tuple of $\mathcal C$ define
$$
a_i^*=\frac{\sqrt{\max(0,4Y_i^2+D)}}{2Y_i},
\qquad I_i=\{t\in\mathbb R/\mathbb Z:a_i^*<\|t\|<1/2\},
\qquad L_i=1-2a_i^*,
$$
where $\|t\|$ is distance to the nearest integer. Equation (3) converts the real test precisely to $\alpha_i+s_i/V\in I_i$. The omission of the midpoint and the strict lower bound enforce all the strict inequalities, including when $a_i^*=0$.

Let
$$
L_{\rm core}=\sum_{\mathcal C}\prod_i L_i,\qquad
c_i(k)=\frac1V\sum_{j=0}^{V-1}\mathbf1_{I_i}(\alpha_i+j/V)e(-kj/V).
$$
Use one full set of residues for each component of $\mathbf k$. The nonconstant correction is
$$
\mathcal E=\sum_{\mathcal C}
 \sum_{\mathbf k\in(\mathbb Z/V)^3\setminus\{0\}}
 \left(\prod_i c_i(k_i)\right) e(\mathbf k\cdot\mathbf s/V).
\tag{6}
$$
Finite Fourier inversion gives the exact count on the retained tuples if we add $\sum_{\mathcal C}\prod_i c_i(0)$ to (6). Counting a translated grid in two open intervals gives $|c_i(0)-L_i|\le2/V$. Each factor lies in $[0,1]$. By (4) and (5) the resulting total error is
$$
\le 6 B^{-3/4}\#\mathcal C\ll B^{4-3/4+6\xi+o(1)}.
$$
Consequently the full [symmetric count](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions) satisfies
$$
R(X)=L_{\rm core}+\mathcal E+O(B^{4-c_1})
\tag{7}
$$
for some fixed $c_1>0$, using also [the cost of the previous cuts](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation).

## Bounds using only small frequencies

We can bound (6) using frequencies of size less than $K=\lfloor B^{1/16}\rfloor$. Set $\delta=K^{-1/2}$. Let $I_i^+$ contain the points at distance less than $\delta$ from $I_i$. Let $I_i^-$ contain the points at distance greater than $\delta$ from the complement of $I_i$. Both have length $L_i+O(\delta)$ since the boundary has bounded size. Define
$$
a_i^\pm(k)=(1-|k|/K)\int_{I_i^\pm} e(-kt)\,dt\qquad (|k|<K).
$$
The two sums are
$$
\mathcal E^\pm=\sum_{\mathcal C}
\sum_{0<\|\mathbf k\|_\infty<K}
\left(\prod_i a_i^\pm(k_i)\right)
e\left(\sum_i k_i\alpha_i+\frac{\mathbf k\cdot\mathbf s}{V}\right).
\tag{8}
$$
They are real by pairing opposite frequencies, and $|a_i^\pm(k)|\ll(1+|k|)^{-1}$ by integrating over intervals.

For completeness take the Fejér kernel
$$
F_K(t)=K^{-1}\left|\sum_{j=0}^{K-1}e(jt)\right|^2 .
$$
It is nonnegative with integral one, and multiplication gives Fourier coefficients $1-|k|/K$ on the stated range and zero elsewhere. By the geometric series formula $F_K(t)\le1/(4K\|t\|^2)$ away from zero. Its mass for $\|t\|\ge\delta$ is at most $1/(2K\delta)$. Convolve the product indicators for the enlarged and contracted intervals with the product of three kernels. At a point of the original product, every translation of sup norm below $\delta$ stays in the enlarged product. Outside the original product no such translation reaches the contracted product. The two convolutions bound the indicator from above and below with additive error $3/(2K\delta)$, also at endpoints.

The zero frequencies of both convolutions differ from $\prod_i L_i$ by $O(\delta)$. Combining this with (5) and the grid discrepancy gives
$$
\boxed{\mathcal E^- - O(B^{4-1/32+6\xi+o(1)})
\ \le\ \mathcal E\ \le\
\mathcal E^+ + O(B^{4-1/32+6\xi+o(1)}).}
\tag{9}
$$
The exponent loss $6\xi$ is smaller than $1/32$. No assumption that the positions are uniformly distributed is used in this comparison.

## The translated dual congruence

Fix the primary tuple and the three residues $b_i'$. The factor $e(\mathbf k\cdot\mathbf s/V)$ in (8) is a constant of absolute value one times the character $e(\boldsymbol\kappa\cdot\mathbf n/V)$, where
$$
\kappa_i\equiv k_i(q_i W)^{-1}\pmod V .
$$
Some coordinate is nonzero modulo $V$ since $0<\|\mathbf k\|_\infty<K<V$. The residue restrictions and the other weights can still depend on $\mathbf n$.

For a direction lattice $\Lambda$ from (5), the character translates its Fourier lattice to $\Lambda^*-\boldsymbol\kappa/V$ under the convention $\widehat f(\xi)=\int f(x)e(-x\cdot\xi)\,dx$. Write $m=dt$ with signed $t$. As $m\equiv abc\bmod V$, both $d,t$ are coprime to $V$. With $\{i,j,l\}=\{2,3,4\}$ the translated lattice can be written exactly as
$$
\boxed{
\Lambda^*-\boldsymbol\kappa/V
=\left\{\frac{\mathbf r}{dV}:\ \mathbf r\in\Gamma,\quad
t W r_i+q_jq_l k_i\equiv0\pmod V\text{ for all }i\right\}.}
\tag{10}
$$
Indeed $\mathbf r=V\mathbf u-d\boldsymbol\kappa$ for $\mathbf u\in\Gamma$ lies in $\Gamma$ because $d\mathbb Z^3\subseteq\Gamma$. The [sixth Lean result](MiddlePhases.lean) gives the congruences. Conversely those congruences imply $\mathbf r\equiv-d\boldsymbol\kappa\bmod V$ because $tW$ is invertible modulo $V$. The vector $(\mathbf r+d\boldsymbol\kappa)/V$ belongs to $\Gamma$ since multiplication by $V$ is invertible modulo $d$. This proves (10). It identifies the frequencies. It gives no estimate for their sum with the arithmetic and real weights.

## What would finish the moment

Use the [same expansion](OutsideSquaresCount.md#define-the-expansion) and sieve parameters as [the three-projection application](CubicDescent.md#application-and-remaining-sum). Define $S^0(T)$ by using the real interval lengths at **all** stages and applying (4) when all determinant primes are tested. Define
$$
M^0(T)=\sum_{U\subseteq T}(-1)^{|U|} S^0(T\setminus U),
\qquad
\mathcal T^0=\sum_{\substack{T\subseteq\mathcal P\\q(T)>B^{3-\varepsilon}}}M^0(T)
$$
with $\mathcal P$ the primes in $(Z,B^{20}]$ and $q(T)$ their product over $T$. At full testing $S^0(\mathcal P)=L_{\rm core}$. In fact $[m]^2/m^2=1$ and each normalized interval length is $L_i$. If a term on the cut support tests every determinant prime, its tested product above $Z$ is at least $B^{3-2\xi}$. Indeed the remaining factors of $|m|$ consume at most $B^\xi$. Thus every summand through $B^{3-\varepsilon}$ is unchanged, including every subset in its mixed difference. Finite inversion and (7) give
$$
\boxed{R(X)=\frac{12X}{\pi^2}+\mathcal T^0+\mathcal E+
 O_\varepsilon\big(X(\log B)^{-1/12}\big).}
\tag{11}
$$
The remaining target is $\mathcal T^0+\mathcal E=o(X)$. It suffices to prove $\mathcal T^0+\mathcal E^+=o(X)$ and $\mathcal T^0+\mathcal E^-=o(X)$ by (9). This isolates the integer boundaries in explicit nonconstant modes. Neither the length remainder nor the cancellation in these modes has been bounded here by $o(X)$. The [ordered-basis calculation](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions) explains the connection to the predicted second moment 6. Even that moment would leave the complete distribution open.

## Reproduce the checks

Run **python -I -B check-middle-phases.py** in this directory. It uses the existing [ideal-based reconstruction](check-rank-two-reconstruction.py) on 312 fields, with all four choices of omitted line and all orientations for each nondegenerate triple. All 167,904 rows of 55,968 representations agreed. The rows include 37,104 with $\gcd(q_i,v)>1$, 17,616 ramified at 2 and 13,920 with a ramified prime shared with $v$. These categories overlap. There were 503,712 checks of (10) at the chosen test moduli, counting repetitions.

Separate tests of the strict inequalities accepted 48,006 inputs and rejected 99,414, including 49,140 equalities. The program also checked the grid error and finite Fourier inversion on 336 grids. It uses a finite field with roots of unity for this last indexing check. This does not test complex cancellation.

[Six Lean results](MiddlePhases.lean) · [Program](check-middle-phases.py) · [Exact results](MiddlePhasesCheck.json) · [Unposted Activity draft](MiddlePhasesActivity.txt)
