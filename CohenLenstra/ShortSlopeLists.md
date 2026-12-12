# Short progressions starting at the prescribed slope

I next [tested the two missing rows at the next digit](MissingRowProduct.md#an-exact-equation-and-its-first-lift) and isolated a restriction from the original integer box.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**At one selected prime I can shorten the comparison to lists of order $p^\theta$ for any fixed $0<\theta<1$.** The lists start at the prescribed value. The estimate is in mean absolute error over step sizes. In particular it holds for most steps. It allows a thin set of exceptional primes, which have negligible weight in the original sum. It gives no bound at a preassigned step such as 1.

This is a written argument for independent review. It uses [the single-conic estimate](OneConic.md) and the earlier reductions based on [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). [Eight Lean results](ShortSlopeLists.lean) verify finite algebra and sums. [Exact tests](#checks-and-limits) include an example with a large spike at the prescribed slope. The spike is the main danger in trying to pass from a mean to a single value.

## Which list

Use [the setup and the row choice of (1)–(3)](OneConic.md#the-statement). Keep its fixed smooth cutoffs and $B^\beta<p\le B^\gamma$ with $0<\beta<\gamma\le1/100$, $p\equiv2\bmod3$, $p\mid r$, $d=r/p$ and $r\asymp B^3$. For each primary tuple $q=(v,a,b,c)$ keep an actual pattern at every prime of $d$. In the chosen cyclic order at $p$, let $h=v/a$ and write $U_l$ for the line spanned by $(1,l,h/l)$. Use the cubic parameter
$$
j=a l^3/b,\qquad l=l^* j^{(2p-1)/3},\qquad l^*=(b/a)^{(2p-1)/3}\pmod p .
$$
It is a bijection of the units. The two missing equations have [normalized errors $1-j$ and $1-1/j$](ConicDirections.md#one-integer-for-the-two-missing-equations). Their common solution is $j=1$.

With the same weighted line counts, common origin term and continuous mean as in [OneConic](OneConic.md#the-statement), put
$$
f(j)=A(U_l)-Z_p\quad (j\ne0),\qquad f(0)=0,\qquad
\mu=\frac{1}{p-1}\sum_{j\ne0}f(j).
$$
In particular $f\ge0$ because the origin contribution is common to every choice. The value $f(1)$ uses the actual line. In this note $f$ denotes these counts indexed by field elements. The real smooth test in the counts is unchanged.

Take the dyadic number $P$ with $P<p\le2P$ and use $H_0=\lceil P^\theta\rceil$. For all sufficiently large $B$ this is smaller than $p$. For $\alpha\in\mathbb F_p^\times$ define
$$
I_\alpha=\{1+n\alpha:0\le n\le H_0\}\setminus\{0\},\qquad
L_\alpha=\frac1{|I_\alpha|}\sum_{j\in I_\alpha} f(j).
\tag{1}
$$
All entries are distinct. Only $n=0$ gives the prescribed parameter. Only $n=-1/\alpha\bmod p$ can be dropped. Thus the length is $H_0$ or $H_0+1$.

Set
$$
k=\lceil2/\theta\rceil,\qquad \sigma=1/(8k),\qquad
\epsilon=\min(10^{-10},\sigma/100).
$$
For every eligible $p$ outside an exceptional set and all good tuples and patterns as specified below I obtain
$$
\boxed{\displaystyle
\frac1{p-1}\sum_{\alpha\ne0}|L_\alpha-\mu|\ll p^{-\sigma/3},
\qquad \mu=M_q+O(p^{-1/10000000}).}
\tag{2}
$$
The combined exclusions cost $O(B^{4-c})$ in primary pattern weight for a $c>0$ at fixed cutoffs, $\beta$ and $\theta$. The second assertion comes directly from the single-conic estimate. The new part is the first bound, including control of unusually large values of $f$.

## How much weight can concentrate on a few slopes

In [the minimum conditions (2)](OneConic.md#the-box-and-the-selected-equation) use
$$
\lambda_1(\Gamma_d)>B p^{-1/2-\epsilon},\qquad
\lambda_1(\Gamma_r)>B p^{-\epsilon}
\tag{3}
$$
for the **actual** patterns. The original proof applies. For the second condition, replace $U$ there by $B^{1-\beta\epsilon}$ and $\nu$ by $\beta\epsilon/2$ in the [auxiliary count](CubicDescent.md#the-auxiliary-count). It costs $B^{4-\beta\epsilon+o(1)}$ apart from the earlier exact-zero exceptions. A smaller $\epsilon$ in the first condition preserves the box estimates and the final exponent of the [character bound (9)](OneConic.md#applying-the-shift). Thus the same row choice and mean estimate apply.

Use Euclidean lengths below. Recall that $\Gamma_d$ consists of the integer frequencies perpendicular to the lines at the primes of $d$. For a possibly changed line $U_l$ put
$$
\Gamma(l)=\{w\in\Gamma_d:w\bmod p\perp U_l\},\qquad
\det\Gamma(l)=r.
$$
A nonzero $w\bmod p$ is perpendicular to at most two such unit slopes, since $w_2 l^2+w_1 l+h w_3=0$. See [three_roots](ShortSlopeLists.lean). In a fixed multiple of the ball of radius $B$, the only vector from $\Gamma_d$ reducing to zero modulo $p$ is zero for large $B$. Indeed divide by $p$ and use $(p,d)=1$ and (3).

### A counting bound for the upper tail

I claim for $T\ge C_0 p^{2\epsilon}$, with a large enough fixed $C_0$,
$$
\begin{aligned}
\#\{j:f(j)>T\}&\ll p^{1+2\epsilon}T^{-3/2}+1,\\
\max_j f(j)&\ll p^{3/4+\epsilon},\qquad f(1)\ll p^{2\epsilon}.
\end{aligned}
\tag{4}
$$
By Poisson summation with the [original weights](HesseFrequencies.md#frequency-formula-including-the-markings), $A(U_l)$ is bounded by a constant times the number of vectors of $\Gamma(l)$ of length at most $C B$. To see this, the absolute frequency weights are $\ll_D(1+|w|/B)^{-D}$ for every fixed $D$. Cover a ball of radius $2^m B$ by $O(2^{3m})$ sets of diameter $C B$ and subtract one lattice point in each occupied set. Sum with $D>3$.

Write $D_1,D_2,D_3$ for the successive projected lengths of the basis $W_1,W_2,W_3$ of $\Gamma_d$ [constructed previously](OneConic.md#the-box-and-the-selected-equation). In particular $D_1D_2D_3=d$, $D_{i+1}\gg D_i$ and $D_1>B p^{-1/2-\epsilon}$. Consequently
$$
D_3\ll Bp^{2\epsilon},\qquad D_2\ll Bp^{-1/4+\epsilon/2}.
\tag{5}
$$
A ball of radius $R'$ in $\Gamma_d$ contains at most
$$
\ll 1+R'/D_1+(R')^2/(D_1D_2)+(R')^3/d
\tag{6}
$$
points by counting successive basis coordinates. If the points span at least two dimensions then $R'\gg D_2$, so the last two terms suffice. If they span only a line and $R'\le C B$, their nonzero residues are proportional. Indeed the first lattice vector on the line belongs to the ball and has nonzero residue. A multiple reducing to zero is already excluded. Thus even in this case at most two slopes see a nonzero vector from this ball.

For $\Gamma(l)$ consider the span of its points up to radius $C B$. If it is three-dimensional the box volume bound and determinant $r\asymp B^3$ give $O(1)$ points. If it is a plane, its lattice area is comparable to $\lambda_1\lambda_2$, for $\lambda_1,\lambda_2$ the first two independent lengths in $\Gamma(l)$. Indeed take a shortest vector and reduce a lift of a generator of the projected plane lattice as before. Its height is at least a constant times the shortest length. Its length is comparable to the height and at least $\lambda_2$. The independent lengths also bound the area from above. The plane count is $O(B^2/(\lambda_1\lambda_2))$ by the box bound in that plane. For a line the count is $O(B/\lambda_1)$.

It follows at once from (3) that $f(1)\ll p^{2\epsilon}$. For general $j$ with $f(j)>T$, there are two possibilities.

* In the line case $\lambda_1\ll B/T$. This implies $T\ll p^{1/2+\epsilon}$. By (6) or the line observation the number of slopes is
$$
\ll 1+p/T^3+p^{1+2\epsilon}/T^2 .
$$
Here the two-dimensional term uses $D_1D_2\gg B^2 p^{-1-2\epsilon}$.
* In the plane case $\lambda_1\lambda_2\ll B^2/T$. The plane cannot be the span of $W_1,W_2$. In that span the constraint $w\perp U_l\bmod p$ has index $p$, since the normal $W_1\times W_2$ fails the chosen row and hence is never proportional to $U_l$ modulo $p$. See [normal_on_row](ShortSlopeLists.lean). The area would be $pD_1D_2\gg B^2 p^{-2\epsilon}$, excluded by the choice of $C_0$. So $\lambda_2\ge D_3$, since some member of the independent pair has nonzero third coordinate in the basis. This gives $T\ll B^2/(D_1D_3)\ll p^{3/4+\epsilon/2}$ by (5). It also gives
$$
\lambda_1\ll B\min(T^{-1/2}, B/(D_3 T)).
$$
Use (6) at this radius, with the line observation if needed. The volume term is $\ll p/T^{3/2}$. For the area term use $D_1D_2=d/D_3$ and
$$
p\frac{D_3}{B}\min\left(T^{-1},\frac{B^2}{D_3^2 T^2}\right)\le p T^{-3/2}
$$
by bounding the minimum by the geometric mean. Each nonzero vector accounts for at most two slopes.

These cases give (4). Summing dyadically with the maximum in (4) gives
$$
\frac1{p-1}\sum_{j:f(j)>T}f(j)
\ll p^{2\epsilon}T^{-1/2}+p^{-1/4+\epsilon}.
\tag{7}
$$
The estimate for the first moment of the tail is what lets us work with very short lists.

## A test on the prime alone

Use all complex multiplicative characters $\xi$ of $\mathbb F_p^\times$. Define the following test using $H_0,k$ from above. For each $v\ne0$ let $c_p(v)$ count products of $k$ integers from $1$ to $H_0$, in order, congruent to $v$ modulo $p$. Set
$$
\mathcal T_p=\frac{(p-1)\sum_{v\ne0} c_p(v)^2}{H_0^{2k}}-1.
$$
I keep primes with $\mathcal T_p\le P^{-1/4}$. By character orthogonality,
$$
\mathcal T_p=\sum_{\xi\ne1}
  \left|\frac1{H_0}\sum_{n=1}^{H_0}\xi(n)\right|^{2k}.
\tag{8}
$$
Thus at every kept prime each nonprincipal average has absolute value at most $P^{-1/(8k)}=P^{-\sigma}$. Formula (8) makes this a deterministic test by integer products. A failed test makes the prime exceptional for this estimate. It need not indicate a bad actual direction.

To bound the exceptions, let $a_m$ be the number of ordered products equal to the integer $m$ before reduction. Then
$$
\sum_m a_m=H_0^k,\quad a_m\le \tau_k(m)=P^{o(1)}\quad
 (m\le H_0^k),\quad \sum_m a_m^2\le H_0^k P^{o(1)} .
$$
Here $\tau_k$ is the number of ordered factorizations into $k$ positive integers, bounded by the ordinary divisor function to the power $k$ for fixed $k$. Use [the multiplicative large sieve, Theorem 4 in Vaughan's notes](https://personal.science.psu.edu/rcv4/LargeSieve.pdf#page=8) with length $H_0^k$ and moduli up to $2P$. Every nonprincipal character at a prime is primitive. Since $H_0^k\ge P^2$, (8) gives
$$
\sum_{P<p\le2P}\mathcal T_p
\ll H_0^{-2k}(H_0^k+P^2)\sum_m a_m^2\le P^{o(1)} .
$$
Hence at most $P^{1/4+o(1)}$ primes fail the test in this interval.

To transfer this estimate to the weighted primary sum, the number of primary tuples with $p\mid m=abc-v^3$ is $\ll B^4/p$ for $p\le B^\gamma$. For example $v\ne0\bmod p$ leaves $(p-1)^3$ residue choices and $v=0$ leaves $p^3-(p-1)^3$, for $p^3$ in all. Count each coordinate in its interval. Even after multiplication by $\rho(q)\le B^{o(1)}$, the cost of discarding tuples with any such exceptional prime is
$$
\ll B^{4+o(1)}\sum_{P\ge B^\beta/2\ \mathrm{dyadic}}P^{-3/4+o(1)}
\ll B^{4-c}
$$
for some $c>0$. Together with (3) this gives the stated exclusion bound.

## Averaging over the step

Fix a retained primary tuple, eligible prime and pattern. Let $g(x)=f(1+x)$ for $x\in\mathbb F_p^\times$. Use the probability measure on this multiplicative group. Its mean satisfies
$$
\overline g=\mu-f(1)/(p-1)
$$
since $f(0)=0$. See [sum_nonzero_steps](ShortSlopeLists.lean). The averaging operator
$$
Tg(\alpha)=\frac1{H_0}\sum_{n=1}^{H_0}g(n\alpha)
$$
preserves the mean. On the character $\xi$ its eigenvalue is $H_0^{-1}\sum_n\xi(n)$. The characters are an orthonormal basis with the probability measure. Thus (8) gives for any function $v$ on the group
$$
\|Tv-\overline v\|_2\le P^{-\sigma}\|v-\overline v\|_2.
\tag{9}
$$
This is useful for a bounded function. The untruncated $g$ can have spikes, so take $v=\min(g,p^\sigma)$. By (7) and $\mu=O(1)$,
$$
\|g-v\|_1\ll p^{2\epsilon-\sigma/2}+p^{-1/4+\epsilon},\qquad
\|v\|_2^2\le p^\sigma\overline g\ll p^\sigma .
$$
Here $p^\sigma\ge C_0p^{2\epsilon}$ for large $B$. By (9), contraction in $L^1$ and the triangle inequality,
$$
\|Tg-\overline g\|_1
\le 2\|g-v\|_1+P^{-\sigma}\|v\|_2\ll p^{-\sigma/3}.
$$
The difference from $\mu$ in the mean is $O(p^{-1+2\epsilon})$. To recover (1) put $b_\alpha=1$ if none of $1+n\alpha$ for $1\le n\le H_0$ vanishes, and $b_\alpha=0$ otherwise. Then
$$
L_\alpha=\frac{f(1)+H_0 Tg(\alpha)}{H_0+b_\alpha},\qquad
|L_\alpha-Tg(\alpha)|\le\frac{f(1)+Tg(\alpha)}{H_0}.
$$
The mean of the last bound is $O(p^{2\epsilon-\theta})$ by (4). Since $\sigma\le\theta/16$, this proves (2). In particular outside a fraction $O(p^{-\sigma/6})$ of steps, the list mean differs from $\mu$ by at most $p^{-\sigma/6}$.

## One step shared by all primary tuples

This gives a test with just **one integer step** shared across all primes, tuples and patterns. Fix $\theta$ first. In (11) of [the single-prime comparison](OneConic.md#the-remaining-single-slope) impose the extra exclusions above and take the smallest eligible prime for each retained tuple. Write
$$
E_0=B^{-4}\sum_{q,\ \mathrm{patterns}}\big(f(1)-\mu\big).
$$
Each summand uses its own $p$ and chosen equation. Subtracting $Z_p$ in $f$ changes neither difference. The additional exclusions change the comparison negligibly in the successive limits. For the actual counts use [the bound (9)](OneDirection.md#one-prime-per-tuple) and the negligible excluded pattern weight. For the old conic means use [the estimate (1)](OneConic.md#the-statement) and the conductor estimate there for $Z_p$.

Set $D=\lceil B^\gamma\rceil$. For $1\le A\le D$ take $\alpha_p(A)=A\bmod p$ if nonzero and 1 otherwise. Define
$$
E(A)=B^{-4}\sum_{q,\ \mathrm{patterns}}\big(f(1)-L_{\alpha_p(A)}\big).
\tag{10}
$$
Every step modulo a given $p$ appears at most $2\lceil D/p\rceil$ times, since $D\ge p$ and at most two residues map to it. Therefore (2) and the bounded normalized [pattern mass (4)](OneDirection.md#how-often-an-eligible-prime-occurs) give
$$
\frac1D\sum_{A=1}^D |E(A)-E_0|\ll B^{-\beta\sigma/3}.
\tag{11}
$$
No independence across different primes or tuples is needed. The exceptional steps for an individual tuple may depend on that tuple.

Consequently for **any** choice of subsets $\mathcal S_B\subseteq\{1,\ldots,D\}$ with $|\mathcal S_B|\ge D B^{-\beta\sigma/6}$, we have
$$
\left|\frac1{|\mathcal S_B|}\sum_{A\in\mathcal S_B} E(A)-E_0\right|
\ll B^{-\beta\sigma/6}.
$$
For example one can restrict to the first $\lceil D B^{-\beta\sigma/6}\rceil$ steps. The bound holds even for sets selected after seeing the counts. By [the previous equivalence (12)](OneConic.md#the-remaining-single-slope) the predicted second moment 6 at 3 is equivalent to
$$
\limsup_{L\to\infty}\limsup_{u\downarrow0}
\limsup_{\delta\downarrow0}\limsup_{H\to\infty}
\limsup_{\beta\downarrow0}\limsup_{B\to\infty}
\left|\frac1{|\mathcal S_B|}\sum_{A\in\mathcal S_B} E(A)\right|=0
\tag{12}
$$
for all the original smooth tests. It suffices to do this for one fixed $\theta$, one fixed $\gamma$ in range and one such family of sets. Here $H$ is the original small-prime cutoff, separate from the list parameter $H_0$.

For instance, $\theta=1/10$ gives $k=20$, $\sigma=1/160$. The bound in (2) is then $O(p^{-1/480})$ relative to the conic mean. This compares $f(1)$ against a mean using only about $p^{1/10}$ entries. It does not let us set $\theta=0$, prescribe $A=1$ in (11), or infer the value at the initial entry.

## Checks and limits

Run **python -I -B check-short-slope-lists.py** in this directory. The [program](check-short-slope-lists.py) uses integers and rational numbers. See [the output](ShortSlopeListsCheck.json).

* At fourteen primes it checks 722 individual lines in two ways, first by distributing box points by the cubic parameter and then by counting the points on each line via its first coordinate. The example keeps $(1,1,1)$ at 7 and uses $h=1$ at $p$. It takes unit weight except at the integer origin, in the box of radius $\lfloor(7p)^{2/3}\rfloor$.
* For 41 choices of prime and length, it compares the integer product formula (8) at $k=4$ with an independent count of products of ratios. The latter computes the trace of the fourth power of the averaging operator times its adjoint, paired as $(T^*T)^4$, after removing the constant. It checks the fourth power of the variance ratio against (8) directly, avoiding numerical roots of unity.
* The 8,648 list checks include the box weights, a truncation, a spike at 1 and a spike at another parameter. In 2,492 lists a zero must be discarded. At 107 with $H_0=35$ the ratio of variances for the box counts in (9) is $364919/18917675$. The prescribed value is 164 and the full unit mean is 9. Indeed the integer diagonal already gives all 164 prescribed points in that box. This is a deliberately concentrated finite example. No primary regularity or asymptotic goodness is asserted for it.

The [Lean declarations](ShortSlopeLists.lean) and the [unposted Activity draft](ShortSlopeListsActivity.txt) cover the progression rules and two frequency calculations. They do not certify the estimates. The next missing implication is cancellation in the signed differences (10), where the term at 1 remains distinguished. A calculation that controls only the variation among the replacement steps cannot prove (12). Even this second moment would address only part of the [full Cohen–Lenstra statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

[One conic at one prime](OneConic.md) · [Four-prime progression estimates](ConicDirections.md)
