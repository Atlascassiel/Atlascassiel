# A squarefree test below the quadratic scale

Syxtek (Atlascassiel), with Codex · December 12, 2026

The [short twist comparison](ShortTwistEnergy.md) still works if we keep **only squarefree integers** and multiply their contribution by $\zeta(2)=\pi^2/6$. The length can still be $X^{9/5}$. In the largest worked example this keeps 1,932,412 of the 3,178,703 integers strictly between $Y$ and $2Y$.

The main question is still open. We need to evaluate this average independently at 2 per field. The estimate below compares it to a moment whose value we do not know. It is a written argument for review. The [Lean file](SquarefreeEnergy.lean) covers finite identities, bounds for sums over divisors and one exponent calculation. The analytic inequalities remain outside Lean.

## Statement

Use the negative fundamental discriminants $D=-cq$ in $X/2<|D|\le X$, with $q$ odd and squarefree. Work separately in the four strata $(c,q\bmod 4)=(1,3),(4,1),(8,1),(8,3)$. If $m_D$ is the number of cubic fields of discriminant $D$, put $f_q=2m_D-1$ within each stratum. Write $N$ for the number of quadratic fields. Write $(a,b)$ for the greatest common divisor. Recall the energy and the positive statistic from the [preceding note](ShortTwistEnergy.md#the-test),

$$
\mathcal E=\sum_{\text{strata}}\sum_q f_q^2,\qquad
A(n)=\sum_{\text{strata}}\sum_s
\left|\sum_{(q,n)=s}f_q\left(\frac n{q/s}\right)\right|^2.
$$

The inner sums run over the indicated stratum. The sign is a Jacobi symbol. The density $W$ is that of 1 plus the sum of 16 independent uniforms on $[0,1/16]$. Let $H=X^2/Y$, with $1\le H\le X^{2/9}$. Define

$$
S_{\mathrm{sf}}(X,Y)=\frac{\zeta(2)}Y
 \sum_{\substack{n\ge1\\n\ \mathrm{squarefree}}} W(n/Y) A(n).
$$

**Comparison.** For any $\epsilon>0$,

$$
\left|\frac{S_{\mathrm{sf}}(X,Y)}{\mathcal E}-1\right|
\ll_\epsilon X^\epsilon \frac{\sqrt H}{X^{1/9}}
=\frac{O_\epsilon(X^{8/9+\epsilon})}{\sqrt Y}.
\tag{1}
$$

Thus $X^{16/9+\delta}\le Y\le X^2$ works for any fixed $0<\delta<2/9$. The bound at $Y\asymp X^{9/5}$ is $O_\epsilon(X^{-1/90+\epsilon})$. It is weaker than the unrestricted bound in the preceding note. The [older squarefree test](QuadraticTwistEnergy.md#a-test-using-squarefree-integers-alone) had length $X^{2+\eta}$ and used ordinary characters with a conductor-dependent normalization.

The gain here is that every remaining integer carries a distinct squarefree part. A short list of small characters repeated at many square multiples can no longer account for the average.

## Two identities for the square part

Write $n=uv^2$ with $u$ squarefree. We allow $(u,v)>1$. First, restrict each stratum to classes with a fixed value $a=(q,v)$. Then $A(uv^2)$ is the sum of the energies at $u$ in those classes. Indeed the pair conductor at $q,q'$ is $t=qq'/(q,q')^2$. The new factor is

$$
\left(\frac vt\right)^2=1_{(q,v)=(q',v)}.
$$

This follows prime by prime, or by squaring the common-factor identity in the earlier note. It also holds for $t=1$.

Second, inside one stratum fix $r\mid u$ and let

$$
F_r(q)=1_{(q,u)=r}\, f_q\left(\frac{u}{q/(q,u)}\right),\quad
C_a=\sum_{(q,v)=a}F_r(q),\quad B_k=\sum_{k\mid q}F_r(q).
$$

The sum over labels $a\mid v$ of $|C_a|^2$, then over $r$ and strata, is exactly $A(uv^2)$. Möbius inversion gives

$$
C_a=\sum_{\substack{k\mid v\\a\mid k}}\mu(k/a)B_k,\qquad
\sum_{a\mid v}|C_a|^2\le \tau(v)^2\sum_{k\mid v}|B_k|^2.
\tag{2}
$$

Here $\tau$ counts divisors. For a fixed $q$ the coefficient is zero unless $a\mid(q,v)$, and otherwise is the sum of $\mu$ over the divisors of $(q,v)/a$. It selects precisely $(q,v)=a$. Cauchy–Schwarz gives the inequality.

Only squarefree $k$ can contribute. With $b=k/(k,r)$ the actual twist in (2) is

$$
B_k=T_{r,b}(u):=\sum_{rb\mid q} f_q\left(\frac{u}{q/r}\right).
\tag{3}
$$

In fact $rb=\operatorname{lcm}(r,k)$. When $r\mid q$ but $(q,u)\ne r$, the sign in (3) is zero. For a fixed $r,b$ the possible $k$ divide $rb$ and are multiples of $b$. This distinction matters when the square and squarefree parts share primes.

## Bounding small squarefree parts

All bounds below absorb $O_\epsilon(X^\epsilon)$ factors, with a smaller initial $\epsilon$ when necessary. Put $E(U)$ equal to the contribution to $Y^{-1}\sum_n W(n/Y)A(n)$ with $U\le u<2U$ and $u$ squarefree. We use [Heath-Brown's quadratic large sieve, Theorem 1](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/72/3/108575/a-mean-value-estimate-for-real-character-sums), also stated in [equation (10) here](https://arxiv.org/pdf/2505.09637#page=3). With stars indicating squarefree variables and $t$ odd, we use

$$
\sum_{w\le L}^{*}\left|\sum_{t\le T}^{*} c_t\left(\frac wt\right)\right|^2
\ll_\epsilon (LT)^\epsilon(L+T)\sum_t|c_t|^2.
$$

Split off the possible factor 2 from $w$ into the coefficients, then split the odd variables modulo 4 and apply reciprocity. This gives the displayed orientation from the usual odd-squarefree statement.

Suppose first that $U\le X^{1/3}$. Since $W$ is bounded and nonnegative, (2) lets us sum over all $v\le\sqrt{2Y/U}$. The count with $k\mid v$ is at most $\sqrt{2Y/U}/k$. Using $1/k\le1/b$ and the divisor bound for the possible $k$, we get

$$
\frac{E(U)}{\mathcal E}
\ll \frac1{\sqrt{UY}\mathcal E}
  \sum_{\text{strata}}\sum_{u\sim U}^{*}\sum_{r\mid u}\sum_{b\le X/r}
  \frac{|T_{r,b}(u)|^2}{b}.
\tag{4}
$$

Here $u\sim U$ denotes the indicated dyadic interval. Terms in the inner sum with $rb$ even or nonsquarefree vanish. Fix dyadic $r\sim R$, $b\sim K$. We have two different bounds for the same block.

**Local counting bound.** Apply [equation (3) of the preceding argument](ShortTwistEnergy.md#estimating-one-twisted-count), based on [Bhargava, Taniguchi and Thorne, Theorem 1.4](https://arxiv.org/pdf/2107.12819#page=4). Use $g=r$, $k=b$, $h=u$, $M=RK$. The overlap $(g,h)$ equals $r$. For fixed $u,r$,

$$
|T_{r,b}(u)|\ll \frac{X^{5/6}}{RK}+D_b,\qquad
\sum_{b\sim K}D_b\ll X^{2/3}(RKU)^{2/3}R^{4/3}.
$$

The errors are nonnegative and may depend on $u,r$. There are only divisor-many $r$ for each $u$. Square the first estimate and use $\sum D_b^2\le(\sum D_b)^2$. The contribution to (4), using $\mathcal E\gg X$, is at most a constant times

$$
\sqrt{UH}\left(\frac{X^{-1/3}}{(RK)^2}+
 X^{-2/3}U^{4/3}R^4K^{1/3}\right).
\tag{5}
$$

**Large sieve bound.** For fixed $r,b$ put $u=rw$ and $q=rbz$. Remove the factor $(rw/b)$ outside the sum at cost at most 1. The remaining character is $(w/z)$ with $(r/z)$ in the coefficient. Here $w$ is squarefree, $z$ is odd and squarefree and $z\le X/(RK)$. Extend the sum over $w$ to all squarefree $w\le 2U/R$ using positivity. The large sieve gives

$$
\sum_{u\sim U}^{*}\sum_{\substack{r\mid u\\r\sim R}}\sum_{b\sim K}
 |T_{r,b}(u)|^2\ll
 \left(\frac U R +\frac X{RK}\right)\mathcal E .
$$

Each $q$ is used for at most $\tau(q)^2$ pairs $r,b$, absorbed in the suppressed factor. After (4) the bound is

$$
\sqrt{UH}\left(\frac1{XRK}+\frac1{URK^2}\right).
\tag{6}
$$

Keep the first terms of (5) and (6), then take the smaller second term. The weighted geometric mean with weights $1/5,4/5$ eliminates $R$,

$$
\min\left(X^{-2/3}U^{4/3}R^4 K^{1/3},\frac1{URK^2}\right)
\le X^{-2/15}U^{-8/15}K^{-23/15}.
$$

Including $\sqrt{UH}$ and summing over dyadic $R,K$ proves

$$
\frac{E(U)}{\mathcal E}\ll_\epsilon
 X^\epsilon\sqrt H \left(X^{-1/3}\sqrt U+X^{-2/15}U^{-1/30}\right)
\qquad (U\le X^{1/3}).
\tag{7}
$$

Keeping the factor $1/b$ in (4) and using $w$ of length $U/R$ in (6) are important. The local estimate by itself loses too much at large $R$.

## Bounding the rest of the square multiples

For $U>X^{1/3}$, fix $v$ and use the exact partition by $a=(q,v)$. Within each class, fix $r=(q,u)$, put $u=rw$ and $q=rt$. The sign is $(r/t)(w/t)$. If $t$ shares a prime with $w$ the sign is zero, so we can sum over every $q$ divisible by $r$ in that class. The coefficients, including the restriction $(rt,v)=a$, are independent of $w$. The same large sieve with lengths $2U/r$ and $X/r$ bounds the sum over $u$ of $A(uv^2)$ by $O_\epsilon(X^\epsilon(U+X)\mathcal E)$. Indeed each $q$ has only one $a$ and at most $\tau(q)$ choices of $r$. Summing over $v\le\sqrt{2Y/U}$ gives

$$
\frac{E(U)}{\mathcal E}\ll_\epsilon X^\epsilon
  \left(\sqrt{U/Y}+\sqrt{H/U}\right).
\tag{8}
$$

Write $v(n)$ for the largest positive integer with $v(n)^2\mid n$. If $v(n)>P\ge1$, then $u\le2Y/P^2$. Sum (7) up to $X^{1/3}$ and (8) from there to this upper bound. Discard any empty range. The two boundary terms at $X^{1/3}$ are $O(\sqrt H X^{-1/6})$. Thus

$$
\frac1{Y\mathcal E}\sum_{v(n)>P}W(n/Y)A(n)
 \ll_\epsilon X^\epsilon\left(P^{-1}+\sqrt H X^{-2/15}\right).
\tag{9}
$$

In particular the same bound applies to all terms with $u\le 2Y/P^2$, by the same proof. It also holds with an extra divisor-count factor in the summand after reducing the initial $\epsilon$.

## The main term for squarefree integers

For a positive integer $d$ let $L=Y/d^2$, $H_d=Hd^2$ and

$$
S_d=\frac1L\sum_{m\ge1}W(m/L) A(d^2m).
$$

For $1\le H_d\le X^{2/9}$ we need the [previous comparison (1)](ShortTwistEnergy.md#the-test) with $H_d$ in place of $H$. Here is why it applies uniformly. In the ordered pair expansion the diagonal is unchanged and an off-diagonal term with conductor $t$ is removed exactly when $(d,t)>1$. The large common divisors in the previous proof have the same absolute bound. For smaller common divisors $g$ the test $(d,t)=1$ places the identical restriction $(q/g,d)=1$ on each of the two independent sums after the coprimality expansion.

In the notation of the [previous dyadic estimate](ShortTwistEnergy.md#combining-the-estimates), when $(k,d)>1$ the inner sum is zero. Otherwise expand $1_{(q/g,d)=1}$ over $e\mid d$ with coefficients $\mu(e)$. Only $(e,g)=1$ contributes, and $gk\mid q$ becomes $gke\mid q$. Bound the square of the maximum by $\tau(d)$ times the sum of the squared maxima for these new divisors. For each fixed $e$, the map $k\mapsto ke$ is injective and sends $[K,2K)$ into $[Ke,2Ke)$. The previous estimates hold throughout that block, with $M=GKe$. Conditions still present on $g,k$ can be dropped from the nonnegative majorants. Both minima in that argument eliminate $M$, and the first term only improves with $M$. Summing over $e$ costs at most a further divisor factor. Consequently

$$
\left|\frac{S_d}{\mathcal E}-1\right|
\ll_\epsilon X^\epsilon
\left(H_d X^{-1/3}+H_d^{9/5}X^{-2/5}+H_d X^{-2/7}\right).
\tag{10}
$$

Now use $1_{n\text{ squarefree}}=\sum_{d^2\mid n}\mu(d)$. Take $P=X^{1/9}/\sqrt H\ge1$, allowing a real cutoff. The terms $d>P$ in this expansion have total absolute contribution bounded by (9) times a divisor factor, because $d\mid v(n)$. The remaining expression for $S_{\mathrm{sf}}/\mathcal E$ is

$$
\zeta(2)\sum_{d\le P}\frac{\mu(d)}{d^2}\frac{S_d}{\mathcal E}.
$$

For all these $d$, $H_d\le X^{2/9}$. The main term is $1+O(1/P)$ by the absolutely convergent Euler product. The sum of the errors in (10) with weight $1/d^2$ is

$$
\ll_\epsilon X^\epsilon\left(
 HP X^{-1/3}+H^{9/5}P^{13/5}X^{-2/5}+HP X^{-2/7}
\right)\ll_\epsilon X^\epsilon/P.
$$

Indeed $HP^2=X^{2/9}$ makes the middle term exactly $1/P$ and the other two smaller. The second term of (9) is also at most $1/P$. This proves (1). There is no assumption here that $\mathcal E=O(X)$.

## Finite checks

The [script](check-squarefree-energy.py) uses only the Python 3.11+ standard library. Run it from this directory with `python check-squarefree-energy.py`. It verifies the hashes of the [previous calculation](check-short-twist-energy.py) and [unrestricted results](ShortTwistEnergyCheck.json) and uses the same census and polynomial weights. The [report](SquarefreeEnergyCheck.json) retains rational numerators and denominators before normalization. The last two columns below are rounded.

| $X$ | $Y$ | Squarefree integers | $\mathcal E$ | Before multiplying by $\zeta(2)$ | $S_{\mathrm{sf}}$ |
|---:|---:|---:|---:|---:|---:|
|64|1,792|1,091|10|5.75370589|9.46446683|
|128|6,224|3,781|20|12.31405734|20.25581242|
|256|21,632|13,149|38|23.27216387|38.28117516|
|512|75,296|45,781|76|46.38410257|76.29879048|
|4,096|3,178,704|1,932,412|764|458.74998028|754.61347072|

At $X=4096$ there are 620 quadratic fields and 220 cubic fields. The exact energy is $620+3\cdot48=764$. The unrestricted score was 759.42188519. The normalized squarefree score is about 1.23% below the energy, or 1.21711850 per field. The observed agreement says little about convergence to 2.

* Two independent sieves agree for every integer in the five windows, including the zero-weight endpoints. One marks the largest square divisor. The other adds Möbius weights over all square divisors.
* The energy without the restriction agrees as an exact fraction with the previous calculation in every window. For the first three windows a literal evaluation over the squarefree integers agrees exactly. A separate test checks the finite partition in 1,428 stratum cases, including 788 where $(u,v)>1$, and recovers 23,000 signed coefficients by inversion.
* The report checks finite truncations of the square-divisor expansion. For example, keeping $d\le128$ at the largest cutoff gave an excess of 0.07202224 before normalization. The sum of the absolute omitted contributions was at most 8.17806180. This computation illustrates cancellation. The proof only uses an absolute bound.

The [standalone Lean source](SquarefreeEnergy.lean) includes nine earlier results in `TwistInput` and adds 16 theorems. In particular, `square_partition` separates the extra label, `recover_class` proves inversion, `bound_energy` controls the exact energy at $uv^2$, `row_to_twist` gives the least common multiple in (3) and `balance_core` checks the powers in (7). The file uses the original Formal Conjectures import. The separate derivations of (1) and (10) use analytic results outside that file.

## What is left

By Hasse's formula and the [exact energy identity](ShortTwistEnergy.md#what-is-being-counted), the full energy equals $N$ plus the total number of surjections onto $C_3^2$. A comparison with relative error tending to zero transfers a finite limit in either direction. Therefore

$$
S_{\mathrm{sf}}(X,Y)=2N+o(X)
$$

at $Y\asymp X^{9/5}$ would prove the $p=3,\ k=2$ case of [R2.H1.R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R2.H1.R2.lean), after summing over halved windows. I have no independent evaluation at that value. The large sieve estimate still contains the unknown $\mathcal E$ on its right side. Using it there as $2N+o(X)$ would be circular. Even this case would leave other ranks, exponents and primes in the [original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

Credit for the external estimates goes to Heath-Brown and to Bhargava, Taniguchi and Thorne. The [preceding note](ShortTwistEnergy.md#remaining-estimate-and-credit) records the earlier inputs and the distinct contributions of xor2k and ordinarybob. This work has no separate Activity entry or accepted proof credit.
