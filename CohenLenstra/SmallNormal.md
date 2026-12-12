# Using all three normal congruences in the signed order-three count

I subsequently [paired two normal quotients and extended the estimate through $B^{39/14-\varepsilon}$](PairedQuotients.md) with the corresponding parameters.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**I obtain the predicted signed main term through prime products of size $B^{97/36-\varepsilon}$ for each fixed $0<\varepsilon\le1/100$.** For example $\varepsilon=1/225$ gives $B^{2.69}$. A plane containing many lattice points gives three small integer quotients. They determine a quadratic equation in two normal coordinates. Counting its integral points and treating the exceptional cases separately saves a power in the frequency calculation.

This extends the [previous signed count](FrequencyAverageCount.md). It uses [Carlo Pagano's parametrization and estimates with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The [five Lean results](SmallNormal.lean) prove the algebraic identities. The counting argument and its application await independent review. The [remaining signed sum](#application-and-remaining-sum) still prevents a conclusion for the second moment. The [full Sylow distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) requires more than this moment.

## What changes in the frequency calculation

Use the [full-line problem](FrequencyAverage.md#the-frequency-estimate) and set
$$
\beta=\varepsilon/100,\qquad
s=25/36-\varepsilon+\beta,\qquad
D_*=B^{97/36-\varepsilon},\qquad N=B^2 .
$$
For $q_0=(v,a,b,c)$ in the integer box of height $CB$ with $vabc m\ne0$, put $m=abc-v^3$ and $L(X,Y,Z)=aX^3+bY^3+cZ^3-3vXYZ$. The full-line lattice $\Lambda_0$ for a squarefree divisor $d$ of $|m|$ coprime to 6 has $\Gamma_0=d\Lambda_0^*$. In particular $u\in\Gamma_0$ implies $d\mid L(u)$. I prove
$$
\boxed{\displaystyle
\sum_{q_0}\sum_{d\le D_*,\,\Lambda_0}
\#\{u\in\Gamma_0:0<\|u\|_\infty\le 2dB^\beta/N\}
\ll B^{4-\varepsilon/2+o(1)}.}
\tag{1}
$$
The count of lattice choices per tuple is $B^{o(1)}$. As in [the change of variables](FrequencyAverage.md#a-change-of-variables), work on $D\le d<2D$ with
$$
U=DB^\beta/N\le B^s,\quad
T=B^{1+\beta}/U,\quad J=U^2 B^{\beta-1},\quad TJ=UB^{2\beta}.
$$
The auxiliary frequency is $u=(X,Y,z)$ of height at most $4U$. Permute to make $z\ne0$. The symbols $x,y,w$ below will instead denote **the coordinates of a plane normal**. We can omit empty ranges.

## Exact cubic zeros in the enlarged box

Here the earlier $B^2U^3$ error is too large. The following bound suffices for height $H=4U\ge1$.
$$
\sum_{q_0}\#\{u:0<\|u\|_\infty\le H,\ L(u)=0\}
\ll B^{o(1)}(B^3 H+B^2 H^2+BH^3).
\tag{2}
$$
Scale to a primitive triple and permute so $|z|=n$ is its height. There are at most $H/n$ multiples to count. Eliminate $c$. In the [successive congruence count](DualCubicFrequencies.md#how-often-a-small-cubic-is-exactly-zero) take the first coefficient to be $-3XYz$, the next two $X^3,Y^3$. Write
$$
g_1=n\gcd(n^2,3XY),\qquad g_2=\gcd(g_1,X^3).
$$
The last gcd is one by primitivity. The number of primary tuples at this primitive triple is bounded by
$$
\begin{aligned}
&\ll (1+Bg_1/n^3)(1+Bg_2/g_1)(1+B/g_2)\\
&\ll B^3/n^3+B^2/g_1+B^2g_1/n^3+B.
\end{aligned}
$$
The second inequality uses $1\le g_2\le g_1\le n^3$. If $XY\ne0$, at fixed $n$ the sum of $g_1$ over the two remaining coordinates is $\ll n^{3+o(1)}$. Indeed $\gcd(n^2,3XY)\le3\sum_{l\mid n^2,\,l\mid XY}l$ and the number of pairs with $l\mid XY$ is $O(n^2\tau(l)/l)$ by distributing each prime power between the two nonzero entries. Here $\tau(l)$ counts divisors. Also $g_1\ge n$. If $XY=0$, there are just $O(n)$ pairs and the bound per pair is $O(B^3/n^3+B^2)$. Altogether the bound at height $n$ before multiples is
$$
\ll B^{o(1)}(B^3/n+B^2 n+B n^2).
$$
Multiplying by $H/n$ and summing proves (2).

## Previous lattice estimates that still apply

For $L(u)\ne0$, put $t=m/d,\ j=L(u)/d$. These are nonzero signed integers with $|t|\ll T,\ |j|\ll J$. We need
$$
P c=G(v,X,Y),\quad P=jab-tz^3,\quad
G=jv^3+ta X^3+tb Y^3-3tvXYz.
$$
With $P=0$ the [earlier divisor and cubic-root count](FrequencyAverage.md#a-change-of-variables) costs $B^{1+2\beta+o(1)}U^4$. With $P\ne0$, fix $a,b,t,j,z$ and take the [covering lattices](FrequencyAverage.md#the-normal-congruences) for $P\mid G$. They cost $B^{o(1)}$ choices. Write
$$
R_0=9j^4t^6z^{13},\quad h_0=\gcd(P,R_0),\quad p=P/h_0,\quad V=|p|.
$$
The signed integer $p$ in this argument need not be prime. The [harmonic average (6)](FrequencyAverage.md#average-the-modulus) with $\omega=1/V$ still gives total costs $B^{1+2\beta+o(1)}U^4$ and $B^{2+7\beta/3+o(1)}U^{8/3}$ in dimensions three and one, respectively. Those estimates use only the displayed scales and polynomial heights. In dimension zero there is no solution with $G\ne0$.

In dimension two, let $M$ count all lattice points in the box with radii $CB,4U,4U$, including the origin. The cross product $(x,y,w)$ of an integral basis of the plane lattice satisfies
$$
|x|\ll U^2/M,\qquad |y|,|w|\ll BU/M.
\tag{3}
$$
Use the normal **before** division by any common factor. By [the three normal congruences (4)](FrequencyAverage.md#the-normal-congruences), the following are exact integer equations.
$$
\begin{aligned}
k p&=tz x^2-j y w,\\
l p&=z y^2-a x w,\\
r p&=z w^2-b x y .
\end{aligned}
\tag{4}
$$
The three quotients cannot all vanish. We count parameters and normals as an upper bound, charging $M$ per lattice. Group $M,V$ into dyadic intervals when using their magnitudes. Constant factors in these intervals and the total logarithmic number of intervals are absorbed below.

## The zero cases

Here and in the next sections a **fixed nonzero** right side of (4) allows only $B^{o(1)}$ choices of $P$, since $P$ divides $R_0$ times that side. At fixed $j,t,z,P$, the product $ab$ is determined and nonzero. This gives only $B^{o(1)}$ pairs $a,b$.

* If $x=0$, at least one of $y,w$ is nonzero. Its square times $z$ is a right side in (4). Choose that entry in $O(BU/M)$ ways. If $x\ne0$ and $yw=0$, the first right side is $tz x^2$ and one can choose $x$ in $O(U^2/M)$ ways. There is no need to enumerate any further coordinates after $a,b$ are recovered. The total over $t,j,z$ with weight $M$ costs $B^{1+2\beta+o(1)}U^3$.
* Now assume $xyw\ne0$. If $k=0$, fixing $x$ fixes $yw=tz x^2/j\ne0$. Enumerate its signed divisors. If $l\ne0$ choose $a$ first. The second right side determines a list of possible $P$ and therefore $b$. If $l=0$, use the third right side and choose $b$ first. The cost is $B^{1+2\beta+o(1)}U^4$.
* If $k\ne0$ and $l=0$, fix $x,y$. Then $w\mid z y^2\ne0$, so enumerate $w$ by divisors and use the first right side for $P$. Likewise when $r=0$, exchange $y,w$ and $a,b$. At a given $M$ this costs $B^{1+2\beta+o(1)}U^5/M$. We will use this bound only for large $M$.

## Two ranges that can be removed first

Put
$$
\mu=2-2s-\varepsilon,\qquad \rho=5-4s-2\varepsilon.
$$
For $M\le B^\mu$ just count all $a,b,t,j,z$ and multiply by $B^\mu$. The exponent is at most $2+2\beta+2s+\mu$.

For $k\ne0$ we have the stronger bound
$$
M\ll B^{(1+\beta)/2}U^2/\sqrt V
\tag{5}
$$
from the **first** equation in (4) and $|kp|\ge V$. At fixed $j,t,z$ the number of $a,b$ at dyadic size $V$ is
$$
\ll B^{o(1)}(1+V\gcd(j,tz^3)/|j|)
$$
by [progression spacing](FrequencyAverage.md#average-the-modulus). Sum over $j$ using $\sum_{0<|j|\ll J}\gcd(j,tz^3)/|j|\ll B^{o(1)}$, obtained by grouping by divisors of $tz^3\ne0$. Multiplying by (5) and summing $t,z$ gives, for $V\le B^\rho$, the two exponents
$$
2\beta+2s+(1+\beta+4s)/2,\qquad
1+\beta+(1+\beta+4s+\rho)/2 .
$$
In the first term use $V\ge1$. In the second use $V\le B^\rho$.

We can henceforth take $M>B^\mu$, $V>B^\rho$ with $xywklr\ne0$. Define
$$
\begin{aligned}
K&=1+\beta+4s-2\mu-\rho=12s-8+\beta+4\varepsilon,\\
I&=2+3s-2\mu-\rho=11s-7+4\varepsilon,\\
M_*&=(1+\beta+4s-\rho)/2.
\end{aligned}
$$
Then $|k|\ll B^K,\ |l|,|r|\ll B^I,\ M\ll B^{M_*}$ by (3)–(5). We will count $t,z$ first. There are only $B^{o(1)}$ choices of $h_0$ **before choosing $j$**. Indeed $h_0\mid R_0$ and $jab\equiv tz^3\bmod h_0$, hence
$$
0\equiv (ab)^4R_0\equiv 9t^{10}z^{25}\pmod{h_0}.
$$
In particular $h_0$ divides a fixed nonzero integer.

## The conic and its exceptional cases

Eliminating $a,b$ in (4) using $P=h_0p$ gives
$$
(h_0x^2+kz^2)yw+jz(lw^2+r y^2)=jp l r .
$$
Multiply by $k$ and substitute $kp$ from (4). The [first two Lean identities](SmallNormal.lean) check both eliminations. We get
$$
A y^2+C y w+E w^2=F,
\tag{6}
$$
where
$$
A=jzkr,\quad E=jzkl,\quad
C=h_0kx^2+k^2z^2+j^2lr,\quad F=jtzlr x^2.
$$
In particular $AEF\ne0$. Let $\Delta=C^2-4AE$. For every solution the [third Lean identity](SmallNormal.lean) also gives
$$
tz(h_0x^2+kz^2)=j(h_0yw+kab).
\tag{7}
$$

**When $\Delta\ne0$.** At fixed coefficients there are $B^{o(1)}$ possible pairs $y,w$ in our ranges. Indeed
$$
(2Ay+Cw)^2-\Delta w^2=4AF\ne0 .
$$
For a square $\Delta$ use signed divisors of $4AF$. Otherwise the integral element $2Ay+Cw+w\sqrt{\Delta}$ in the quadratic field has norm $4AF$. Its principal ideal divides $(4AF)$, which has only $B^{o(1)}$ ideal divisors since the degree is two and $|4AF|$ is polynomially bounded. This uses [unique ideal factorization and the quadratic splitting bound](https://math.stanford.edu/~conrad/154Page/handouts/undergraduate-number-theory.pdf#page=85). For each ideal, generators in our ranges differ by units with both conjugate magnitudes polynomially bounded, since the nonzero norm bounds each generator's conjugates away from zero by an inverse power. Imaginary quadratic fields have boundedly many units by the trace and norm. In a real quadratic field any unit of absolute value greater than one is at least the golden ratio in that embedding, by its integer trace and norm $\pm1$. Ordering distinct absolute values and taking ratios gives $O(\log B)$ possibilities, including signs. The element recovers $w,y$ uniquely. This argument is uniform in the coefficients and the field.

If $h_0x^2+kz^2\ne0$, choose $t,z,h_0,x,k,l,r$ first. Equation (7) supplies $B^{o(1)}$ choices for $j$. Use (6) to recover $y,w$ and then (4) for $P,a,b$. The number of choices of $x$ times $M$ is $O(U^2)$. The resulting exponent is
$$
1+\beta+2s+K+2I=36s-21+2\beta+12\varepsilon .
\tag{8}
$$
If $h_0x^2+kz^2=0$, choose $j$ freely, but at fixed $k,z,h_0$ there are at most two choices of $x$. Use $M\ll B^{M_*}$, giving exponent $2\beta+2s+K+2I+M_*$.

**When $\Delta=0$.** The rational number $q=C/(2jzk)$ has $q^2=lr$ and is integral. We have
$$
-h_0 k x^2=(kz-jq)^2 .
$$
Thus $-h_0 k$ is a positive square. For fixed $h_0$ there are $O(B^{K/2})$ choices of $k$ since the squarefree part of $|k|$ is fixed. There are $O(B^{I+o(1)})$ pairs $l,r$ with $lr$ a square, by summing over their common squarefree part. For each list $t,z,j,h_0,k,l,r$ the equation $\Delta=0$ is a nonzero quartic in $x$ with leading coefficient $(h_0 k)^2$. It gives at most four choices. Finally choose $y$ in $O(BU/M)$ ways, then $w$ in at most two ways by (6). The cost exponent is $2\beta+2s+K/2+I+1+s$.

## Checking the total

The following table lists upper exponents before the $o(1)$ loss. Each entry is an affine function of $\varepsilon$ or a maximum of such functions.

| Contribution | Upper exponent |
|---|---|
| Exact zeros | $\max(3+s,2+2s,1+3s)$ |
| $P=0$, three dimensions or $k=0$ | $1+2\beta+4s$ |
| One dimension | $2+7\beta/3+8s/3$ |
| Zero coordinate | $1+2\beta+3s$ |
| $l r=0$ at large $M$, $k\ne0$ | $1+2\beta+5s-\mu$ |
| Small $M$ | $4-\varepsilon+2\beta$ |
| Small $V$ | $\max(2\beta+2s+(1+\beta+4s)/2,4-\varepsilon+3\beta/2)$ |
| Nonzero discriminant, ordinary case | $4-24\varepsilon+38\beta$ |
| Zero dividend, nonzero discriminant | $40s-24+7\beta/2+13\varepsilon$ |
| Zero discriminant | $20s-10+5\beta/2+6\varepsilon$ |

Each individual affine expression is at most $4-\varepsilon/2$ at both endpoints $0,1/100$, hence throughout. The [exact fraction check](check-small-normal.py) evaluates the unsimplified expressions. This proves (1).

## Application and remaining sum

With $k_0=\lfloor B^{\beta/2}\rfloor$ apply the [coset and ray comparison](FrequencyAverage.md#adding-zero-subspaces) to (1). The weighted frequency count with zero subspaces, when an available line exists at each such prime, is $O(XB^{-\beta/2+o(1)})$ for the cutoff $dB^{\beta/2}/N$. Here $X=B^4$. The [previous local support check](FrequencyAverageCount.md#which-zero-subspaces-occur) verifies this requirement.

Use the [same signed expansion and parameters](FrequencyAverageCount.md#statement) with the present $\varepsilon,\beta$, $\eta=\beta$, $\tau=\beta/10000$, $h=\tau/(10^5A)$ for $A=10(3^{1000}+1)$, and $D_*=B^{97/36-\varepsilon}$. The letter $A$ here denotes the fixed sieve parameter. The frequency saving is again $5000\tau$, so the [real and local comparison](FrequencyAverageCount.md#the-comparison-to-real-and-local-means) applies unchanged. In [the signed-sum calculation](FrequencyAverageCount.md#the-signed-sum), the central interval and the uniform upper interval still apply, and $D_*<B^{3-2h}$. The low-dimensional partition term becomes $B^{2\theta-11/18-2\varepsilon}$ with $\theta=\tau/10$. This still saves more than $6h$ in the exponent. All other estimates there are unchanged.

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
by [finite inversion](DeterminantSieve.lean) and the [cost of the cuts](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation). The remaining sum must still be shown to be $o(X)$. It includes the exact integer middle coefficients at full determinant support. In (8) the unrestricted choices of $l,r$ use the last available margin as $\varepsilon$ tends to zero. A next step is to count the simultaneous divisibility restrictions on these quotients. The general odd-prime group law remains open.

## Finite checks

Run **python -I -B check-small-normal.py**. It tests 864,576 choices of coefficients and nonzero normals up to sign. Among 345,984 passing the three normal divisibilities, it reached every branch, including 784 zero-discriminant and 8,064 zero-dividend cases. These are tests of the necessary congruences. They do not assert that every such normal occurs in the original lattices.

[Five Lean identities](SmallNormal.lean) · [Program](check-small-normal.py) · [Exact results](SmallNormalCheck.json) · [Unposted Activity draft](SmallNormalActivity.txt)
