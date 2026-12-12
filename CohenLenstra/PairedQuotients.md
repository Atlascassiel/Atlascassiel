# Pairing two quotients in the order-three frequency count

I subsequently [used three projections to reach every fixed $B^{3-\varepsilon}$ with $0<\varepsilon\le1/100$](CubicDescent.md).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I obtain the signed main term through prime products $B^{39/14-\varepsilon}$ for each fixed $0<\varepsilon\le1/100$.** This includes $B^{2.78}$ at $\varepsilon=1/175$. The new restriction puts the product of two integer quotients in a single residue class for each of a short list of divisors. It can lose a square factor of the modulus. Counting moduli with such a factor first pays for that loss.

This is a written argument extending the [normal conic calculation](SmallNormal.md), using [Carlo Pagano's parametrization and estimates with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). [Six Lean results](PairedQuotients.lean) check algebraic steps including a local divisibility witness. The counting estimates and their application await independent review. This leaves [a signed remainder](#application-and-remaining-sum) for one moment of the 3-torsion. The [full Sylow law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remains open.

## The frequency estimate

Use the [full-line problem](FrequencyAverage.md#the-frequency-estimate) and put
$$
\beta=\varepsilon/100,\qquad s=11/14-\varepsilon+\beta,\qquad
D_*=B^{39/14-\varepsilon},\qquad N=B^2.
$$
Let $q_0=(v,a,b,c)$ be an integer tuple of height at most $CB$ with $vabc m\ne0$, where $m=abc-v^3$. Let $d\mid |m|$ be squarefree and coprime to 6. Choose one allowed direction line at every prime of $d$ to obtain $\Lambda_0$ and write $\Gamma_0=d\Lambda_0^*$. I claim
$$
\boxed{\displaystyle
\sum_{q_0}\sum_{d\le D_*,\,\Lambda_0}
\#\{u\in\Gamma_0:0<\|u\|_\infty\le2dB^\beta/N\}
\ll B^{4-\varepsilon/2+o(1)}.}
\tag{1}
$$

On $D\le d<2D$ write
$$
U=DB^\beta/N\le B^s,\qquad T=B^{1+\beta}/U,\qquad
J=U^2 B^{\beta-1},\qquad TJ=B^{2\beta}U .
$$
For $u=(X,Y,z)$ the [cubic congruence](DualCubicFrequencies.md#the-arithmetic-of-the-frequencies) gives
$$
d\mid L(u)=aX^3+bY^3+cz^3-3vXYz,\qquad \|u\|_\infty\le4U.
$$
The [exact zeros](SmallNormal.md#exact-cubic-zeros-in-the-enlarged-box) cost $\ll B^{o(1)}(B^3U+B^2U^2+BU^3)$ including the $B^{o(1)}$ choices of $d,\Lambda_0$ per tuple. Omit empty ranges. Permute coordinates and coefficients so that $z\ne0$. For $L\ne0$ take
$$
t=m/d,\quad j=L/d,\qquad 0<|t|\ll T,\quad 0<|j|\ll J .
$$
Then
$$
Pc=G(v,X,Y),\quad P=jab-tz^3,\quad
G=jv^3+taX^3+tbY^3-3tvXYz .
\tag{2}
$$
All counts below allow a factor $B^{o(1)}$ for divisor estimates at polynomial height, signed factorizations, choices of lattices, and dyadic intervals.

**When $P=0$**, fix $t,z$ first. The nonzero product $jab=tz^3$ determines the three factors up to the divisor bound. At fixed $X,Y$ the cubic $G=0$ gives at most three choices of $v$. Allow $O(B)$ choices of $c$. This costs $TU\cdot U^2 B=B^{2+\beta}U^2$.

## Grouping by the modulus

Assume $P\ne0$. Use the [lattice cover and its normal congruences](FrequencyAverage.md#the-normal-congruences) for $P\mid G$. Put
$$
R_0=9j^4t^6z^{13},\quad h_0=\gcd(P,R_0),\quad
p=P/h_0,\quad V=|p|,\quad S=\max\{i\ge1:i^2\mid p\}.
$$
Here $p$ is a signed integer, possibly composite. The maximum is over integers. Each covering lattice $\Omega$ has index divisible by $V$ and $p\mid G$ on every vector. At most one $c$ occurs at any vector for the given parameters. Admissible vectors have $G\ne0$. We group $V,S$ and the number $M$ of points of $\Omega$ in the box of radii $CB,4U,4U$ into dyadic intervals, keeping the same letters for their sizes in estimates. Count the origin in $M$.

There are $O(TU)$ choices for $t,z$. At fixed $t,z$ the number of $h_0$ is $B^{o(1)}$ even before choosing $j$, since
$$
h_0\mid (ab)^4 R_0,\qquad (ab)^4R_0\equiv9t^{10}z^{25}\pmod{h_0}.
$$
For given $t,z,h_0,p$ the nonzero product $jab=h_0p+tz^3$ leaves only $B^{o(1)}$ possibilities. In a dyadic range for $V,S$ there are $O(V/S)$ possible signed moduli, by summing $O(V/i^2)$ nonzero multiples of $i^2$ over $i\ge S$ up to constant factors. Also $V\ll B^{1+\beta}U^2$. Thus we can count all parameters at cost
$$
\ll B^{1+\beta+o(1)}V/S .
\tag{3}
$$

Use [the earlier box estimates](FrequencyAverage.md#count-the-points-in-one-lattice) according to the dimension spanned by the lattice points. In dimension zero there is no contribution. In three dimensions $M\ll BU^2/V$, giving total cost $B^{2+\beta}U^2$. For a line containing an admissible point the generator has $|G|\ge V$, and in the box $|G|\ll B^{2+\beta}U^2$. Homogeneity gives total cost
$$
B^{1+\beta}V(B^{2+\beta}U^2/V)^{1/3}\ll B^{7/3+2\beta}U^2 .
$$

## The plane and the first cuts

In dimension two take $(x,y,w)$ to be the cross product of a basis of the plane lattice, retaining any common factor. These coordinates belong to the normal, distinct from the frequency. By [the area and congruence bounds](SmallNormal.md#previous-lattice-estimates-that-still-apply)
$$
|x|\ll X_0=U^2/M,\quad |y|,|w|\ll Y_0=BU/M,
$$
$$
kp=tzx^2-jyw,\qquad lp=zy^2-axw,\qquad rp=zw^2-bxy .
\tag{4}
$$
At least one of the integer quotients $k,l,r$ is nonzero. We may pay $M$ per choice of parameters, up to the $B^{o(1)}$ lattice multiplicity. This also works if we overcount by enumerating possible normals. Once the parameters are recovered, there is no need to enumerate any further normal coordinates.

Take $\mu=2-2s-\varepsilon$. For $M\le B^\mu$ count all $a,b,t,j,z$ directly at cost $B^2TJU B^\mu=B^{2+2\beta+\mu}U^2$. When $MV\le B^{3-\varepsilon}S$ use (3) times $M$ for a cost $B^{4-\varepsilon+\beta}$. Henceforth take
$$
M>B^\mu,\qquad MV>B^{3-\varepsilon}S.
\tag{5}
$$

At fixed $t,j,z$ a known nonzero right side of (4) gives $B^{o(1)}$ choices of $P$, since $P$ divides $R_0$ times that side. It then fixes the nonzero product $ab$.

* If $x=0$ choose a nonzero $y$ or $w$ to obtain a nonzero right side. If $x\ne0$ and $yw=0$ choose $x$. There are $O(Y_0)$ choices since $X_0\le Y_0$. This costs $TJU M Y_0=B^{1+2\beta}U^3$.
* Assume $xyw\ne0$. If $k=0$, fix $t,z,x$ first. The product $jyw=tzx^2$ gives only $B^{o(1)}$ choices. Choose $a$ when $l\ne0$, or $b$ when $l=0$ and $r\ne0$, then use the nonzero right side. This costs $TU M X_0 B=B^{2+\beta}U^2$.
* If $k\ne0$ and $l=0$, choose $y$. Now $axw=zy^2\ne0$ determines all three factors up to the divisor bound. Use the first right side. For $r=0$ exchange $y,w$ and $a,b$. This costs $B^{1+2\beta}U^3$.

For the remaining cases $xywklr\ne0$. By (4) and (5),
$$
\begin{aligned}
|k|&\ll\mathcal K=\frac{B^{1+\beta}U^4}{M^2 V}
 \ll\frac{B^{-2+\beta+\varepsilon}U^4}{MS},\\
|l|,|r|&\ll\mathcal I=\frac{B^2 U^3}{M^2V}
 \ll\frac{B^{-1+\varepsilon}U^3}{MS},\\
h_0&\ll\mathcal H=\frac{B^{1+\beta}U^2}{V}
 \ll\frac{B^{-2+\beta+\varepsilon}U^2 M}{S}.
\end{aligned}
\tag{6}
$$

## A residue class for the product

Let $D_1=j^2lr-z^2k^2$. The key restriction is
$$
\boxed{x\mid z S^2 D_1.}
\tag{7}
$$
Here $S$ denotes the exact largest square root defined above. The [paired identity](PairedQuotients.lean) gives
$$
p^2D_1=x\left(j^2abxyw-j^2z(aw^3+by^3)-t^2z^4x^3+2tjz^3xyw\right).
$$
Fix a prime $q\mid x$, and write $n=\nu_q(x)$ and $e=\nu_q(p)$. For $e=0$ the identity suffices. When $n<e$, $2\lfloor e/2\rfloor\ge n$ so $S^2$ suffices.

For $n\ge e\ge1$ take $f=q^e$, $p=fP'$, $x=fX'$. Equations (4) imply $q\mid zy^2,zw^2$, hence $q\mid zy,zw$. Put $f=qH$, $zy=qY'$, $zw=qW'$. The Lean lemma **local_factor** gives
$$
q X'\mid z(P')^2D_1.
$$
In fact after cancelling $f^2$ the quotient is
$$
X'\big((2tjz^3-j^2ab)Y'w-t^2z^5 q H^2(X')^2\big)
-j^2P'(arW'+blY').
$$
As $q\nmid P'$, we obtain $q^{n-e+1}\mid z D_1$. Since $2\lfloor e/2\rfloor\ge e-1$, this proves (7) in all cases.

**Why retain the corrections?** For $(j,t,a,b,z)=(-3,-3,-3,-3,1)$ and $(x,y,w)=(2,-2,2)$, (4) gives $p=-8$, $(k,l,r)=(3,-2,1)$ and $D_1=-27$. Thus $x\nmid z D_1$. The [tests](PairedQuotientsCheck.json) also give a case with $p=-2$, $S=1$, $x=z=2$ and $D_1=884687$ where $x\nmid S^2 D_1$. These examples test implications of (4) alone.

## The ordinary conic

Recall the [elimination and quadratic norm argument](SmallNormal.md#the-conic-and-its-exceptional-cases). Put
$$
D_0=h_0 x^2+kz^2,\qquad
D_0yw+jz(lw^2+ry^2)=jplr,\qquad
tzD_0=j(h_0yw+kab).
\tag{8}
$$
The normal lies on
$$
Ay^2+Cyw+Ew^2=F,\qquad
A=jzkr,\quad E=jzkl,\quad C=kD_0+j^2lr,\quad F=jtzlr x^2 .
\tag{9}
$$
Write $\Delta=C^2-4AE$. If $\Delta\ne0$, the nonzero right side in
$(2Ay+Cw)^2-\Delta w^2=4AF$ gives $B^{o(1)}$ choices for $y,w$ at fixed coefficients by the cited uniform argument.

First suppose $\Delta D_0\ne0$. Fix $t,z,h_0,k$. For each nonzero $x$, (8) gives $B^{o(1)}$ choices of $j$. Also
$$
\gcd(x,j^2)\mid t^2 z^6 k^2
$$
by squaring $j\mid tzD_0$ and reducing modulo $x$.

The exact value of $S$ can still vary within its dyadic interval. Fix $i=\gcd(x,zS^2)$ among the $B^{o(1)}$ divisors of $x$. Then (7) gives
$$
j^2lr\equiv z^2 k^2\pmod{|x|/i}.
$$
Put $g=i\gcd(|x|/i,j^2)=\gcd(x,zS^2j^2)$. The admissible products lie in at most one residue class modulo $|x|/g$. This class depends only on the chosen divisor and the known parameters. We have
$$
g\le S^2\gcd(x,zj^2)\le S^2\gcd(x,t^2 z^7 k^2).
$$
Indeed $\gcd(x,zj^2)$ divides $z\gcd(x,j^2)$, which divides $t^2 z^7 k^2$.

Each nonzero product $lr$ of size $O(\mathcal I^2)$ has $B^{o(1)}$ signed factorizations. For fixed $t,z,h_0,k$, summing over $x,j,i$ gives at most
$$
\ll B^{o(1)}(X_0+\mathcal I^2 S^2)
$$
choices of $x,j,l,r$. To see this use
$$
\sum_{1\le |x|\ll X_0}\frac{\gcd(x,t^2 z^7 k^2)}{|x|}\ll B^{o(1)} ,
$$
by summing over divisors of the fixed nonzero integer $t^2 z^7 k^2$ and using the harmonic sum. We used the dyadic upper bound for $S$ only after bounding the modulus.

Equation (9) now gives $y,w$ up to $B^{o(1)}$ choices. Use the first right side of (4) to recover $P,a,b$. Including the weight, the cost is
$$
\begin{aligned}
&\ll B^{1+\beta+o(1)} M\mathcal K(X_0+\mathcal I^2 S^2)\\
&\ll B^{o(1)}
\left(\frac{B^{-1+2\beta+\varepsilon}U^6}{MS}
 +\frac{B^{-3+2\beta+3\varepsilon}U^{10}}{M^2S}\right).
\end{aligned}
\tag{10}
$$
The factors $S$ saved in (6) cover the loss $S^2$ in (7).

## Exceptional conics

**If $\Delta\ne0$ and $D_0=0$**, the integer $-h_0 k$ is a positive square, since $h_0x^2=-kz^2$. At fixed $h_0$ this gives $O(\sqrt{\mathcal K})$ choices of $k$, then at most two $x$ for each $z$. By (8) we have $z\mid plr$ after cancelling $j$. Since $\gcd(z,p)\mid h_0$ by $z\mid R_0$ and $p\mid P$, the nonzero product $lr$ is a multiple of $|z|/\gcd(z,h_0)$. This leaves
$$
\ll B^{o(1)}\mathcal I^2\mathcal H/|z|
$$
pairs. There is no constant term because zero is excluded. Keep $j$ free, use (9) and sum $1/|z|$ over $z$. By (6) this costs
$$
\ll B^{o(1)}TJ M\sqrt{\mathcal K}\mathcal I^2\mathcal H
\ll B^{-5+7\beta/2+7\varepsilon/2+o(1)} U^{11}M^{-1/2}.
\tag{11}
$$

**If $\Delta=0$**, write $q=C/(2jzk)$, now an integer since its square is $lr$. Then
$$
-h_0 k x^2=(kz-jq)^2,\qquad
(2Ay+Cw)^2=4AF=(2jzrx)^2tkl.
$$
Thus $-h_0 k$ and $tkl$ are positive squares. The squarefree part of a positive integer is the product of its primes having odd exponent. Let $d_0$ be that part for $h_0$, and $u_0$ that part for $|t|h_0$. Write
$$
k=-d_0K_1^2,\quad l=\pm u_0 L_1^2,\quad r=\pm u_0 R_1^2 ,
$$
with positive $K_1,L_1,R_1$ and a common sign on $l,r$. The first square implies $K_1\mid kz-jq$, hence $K_1\mid jq\ne0$. So for each fixed $t,z,j,h_0,l,r$ there are only $B^{o(1)}$ choices of $k$. For fixed such parameters $\Delta$ is a quartic in $x$ with nonzero leading coefficient $(h_0k)^2$, giving at most four $x$.

The possible $y,w$ lie on at most two parallel lines. Since $C/(2A)=q/r$, the coprime coefficients of either line have absolute values $R_1/g_1,L_1/g_1$ for $g_1=\gcd(L_1,R_1)$. The number of points is
$$
O\left(1+Y_0\frac{\gcd(L_1,R_1)}{\max(L_1,R_1)}\right).
$$
For $L_1,R_1\ll\sqrt{\mathcal I}$, the sum of these fractions is $\ll B^{o(1)}\sqrt{\mathcal I}$. Indeed at fixed gcd $g_1$, divide both entries by it and group the reduced pairs by their maximum $n$. There are $O(n)$ pairs, each of weight $1/n$, up to $n\ll\sqrt{\mathcal I}/g_1$. Sum over $g_1$.

Recover $a,b$ by (4) as before. The resulting cost is
$$
\ll B^{2\beta+o(1)} U(M\mathcal I+BU\sqrt{\mathcal I}).
\tag{12}
$$

## Checking the exponents

Use $U\le B^s$ everywhere and $M>B^\mu$ in (10)–(12). The table gives upper exponents before the $o(1)$ loss.

| Contribution | Upper exponent |
|---|---|
| Exact zeros | $\max(3+s,2+2s,1+3s)$ |
| $P=0$, dimension three or $k=0$ | $2+\beta+2s$ |
| Dimension one | $7/3+2\beta+2s$ |
| First cut on $M$ | $4-\varepsilon+2\beta$ |
| Cut on $MV$ | $4-\varepsilon+\beta$ |
| Zero coordinate, or $lr=0$ with $k\ne0$ | $1+2\beta+3s$ |
| First term of (10) | $8s-3+2\beta+2\varepsilon$ |
| Second term of (10) | $14s-7+2\beta+5\varepsilon=4-9\varepsilon+16\beta$ |
| (11) | $12s-6+7\beta/2+4\varepsilon$ |
| (12) | $\max(4s-1+2\beta+\varepsilon,9s/2-1/2+2\beta+\varepsilon)$ |

Every affine expression is at most $4-\varepsilon/2$ at both endpoints of $[0,1/100]$, so the same is true throughout. This proves (1). The [fraction check](check-paired-quotients.py) starts with the costs before simplification.

## Application and remaining sum

With $k_0=\lfloor B^{\beta/2}\rfloor$ apply the [coset and ray comparison](FrequencyAverage.md#adding-zero-subspaces) to (1). The weighted frequency count with zero subspaces, when an available line exists at each such prime, is $O(XB^{-\beta/2+o(1)})$ for the cutoff $dB^{\beta/2}/N$. Here $X=B^4$. The [previous local support check](FrequencyAverageCount.md#which-zero-subspaces-occur) verifies this requirement.

Use the [same signed expansion and parameters](FrequencyAverageCount.md#statement) with the present $\varepsilon,\beta$, $\eta=\beta$, $\tau=\beta/10000$, $h=\tau/(10^5A)$ for $A=10(3^{1000}+1)$, and $D_*=B^{39/14-\varepsilon}$. The letter $A$ here denotes the fixed sieve parameter. The frequency saving is again $5000\tau$, so the [real and local comparison](FrequencyAverageCount.md#the-comparison-to-real-and-local-means) applies unchanged. In [the signed-sum calculation](FrequencyAverageCount.md#the-signed-sum), the central interval and the uniform upper interval still apply, and $D_*<B^{3-2h}$. The low-dimensional partition term becomes $B^{2\theta-3/7-2\varepsilon}$ with $\theta=\tau/10$. This still saves more than $6h$ in the exponent. All other estimates there are unchanged.

For $\mathcal P$ the primes in $((\log B)^A,B^{20}]$, $q(T)=\prod_{p\in T}p$ and the [mixed differences](OutsideSquaresCount.md#define-the-expansion) using real lengths until the determinant is fully tested, this gives
$$
\boxed{\displaystyle
\sum_{\substack{T\subseteq\mathcal P\\q(T)\le D_*}}\widetilde M_h(T)
=\frac{12X}{\pi^2}+O_\varepsilon\big(X(\log B)^{-1/12}\big).}
$$
The [symmetric field count](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions) is therefore
$$
R(X)=\frac{12X}{\pi^2}+
\sum_{\substack{T\subseteq\mathcal P\\q(T)>D_*}}\widetilde M_h(T)
+O_\varepsilon\big(X(\log B)^{-1/12}\big)
$$
by [finite inversion](DeterminantSieve.lean) and the [cost of the cuts](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation). The remaining sum must still be shown to be $o(X)$. It includes the exact integer middle coefficients at full determinant support. The second term of (10) uses the remaining margin as $\varepsilon$ tends to zero. Further progress could come from restricting the conic points by the original lattice or from cancellation between different products in the signed remainder. Even an estimate for that whole remainder would address just one moment.

## Reproduce the checks

Run **python -I -B check-paired-quotients.py**. The program tested 864,576 combinations. Among the 345,984 admitted by (4), the direct claim $x\mid D_1$ failed in 128 ordinary cases. All passed (7) whenever $x\ne0$. A separate 480 tests use powers of $2,3,5,7,11$ through exponent six, with both signs of the modulus. These include 120 ordinary cases where omitting $z$ fails. The outputs record the first counterexamples, all six branches and the exact bounds. These tests concern the necessary equations. They do not show that all the test normals occur as cross products in the original problem.

[Six Lean results](PairedQuotients.lean) · [Program](check-paired-quotients.py) · [Exact results](PairedQuotientsCheck.json) · [Unposted Activity draft](PairedQuotientsActivity.txt)
