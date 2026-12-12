# Which direction primes can still affect the second moment at three?

I next [bounded the contribution of exact cubic zeros in the dual count](HesseFrequencies.md#an-estimate-for-exact-zeros) and [isolated the remaining signed divisor sum](HesseFrequencies.md#the-remaining-signed-count).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For the point count at 3 I get the predicted main term if I retain the actual directions at any product of primes up to $B^{5/2-\eta}$ and average the rest over all lines.** Here $B=X^{1/4}$ for a discriminant window $[X,2X)$ in absolute value and $0<\eta<1/2$ is fixed. The set of retained primes can depend on the four primary integers. The total multiplicity of allowed choices is unchanged. This comparison uses a modified count that removes zero vectors at the direction primes and removes a sparse set of primary tuples.

The actual directions satisfy cubic congruences. There can be as few as one allowed line among $p^2+p+1$ at a prime $p$. The [remaining question](#a-finite-comparison-for-the-moment) is whether using those few lines at the last primes changes the average. The result confines every remaining term in a [centered expansion](#only-large-products-remain-in-the-centered-expansion) to a product whose complementary divisor is $O_L(B^{1/2+\eta})$. It also gives a version using [only a bounded number of large primes](#a-finite-comparison-for-the-moment) at any fixed precision in the successive limits.

I give two other results. A [matrix recovers the primary tuple](#recover-the-primary-tuple-from-a-basis) at this scale. For [general bounded continuous tests](#a-comparison-for-general-lattice-tests), a Hecke argument permits keeping a growing initial product of actual directions. That argument uses a smaller range and retains the original compact lattice test.

These are written arguments awaiting independent review. [Six Lean results](HeckeDirections.lean) check the local algebra, uniqueness steps and line counts. [Exact finite checks](#reproduce-the-checks) test the constructions. Neither proves the missing cancellation. The predicted second moment 6 and the [full odd-prime Sylow distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open here.

The count uses [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), the [conductor bound](ConductorRays.md), the [dual frequency estimate](DualCubicFrequencies.md) and the [compact lattice comparison](CompactLattices.md). The general test uses [Alex Eskin and Hee Oh, Theorem 1.2](https://arxiv.org/pdf/math/0409507#page=2).

## Setup and the modified point count

Use the parameters of [the bounded sum (6)](CompactLattices.md#define-a-bounded-sum) except for its dual cutoff. In particular fix $L,u,\delta,H$ with $H\ge5$. Write $N=B^2$ and
$$
b=(v,a,b_3,c),\qquad m=ab_3c-v^3,\quad
d_s=\prod_{p\le H}p^{\nu_p(m)},\qquad r=|m|/d_s.
$$
Require $v>0$, $ab_3c\ne0$, $\|b\|_\infty\le CB$, $\delta B^3\le |m|\le CB^3$ and $\nu_p(m)\le H$ for $p\le H$, with $C=C_L$. Require $r$ squarefree and coprime to $v$. Thus $r$ is comparable with $B^3$ at fixed cutoffs. The letter $d$ below is a divisor of $r$.

For every $p\mid r$ let $A_p$ be the set of lines spanned by
$$
(1,l,k),\qquad al^3=b_3,\qquad alk=v,\qquad ak^3=c
\quad\text{in }\mathbb F_p .
$$
The last equality follows from the other two and $p\mid m$. Put $\rho_q=\prod_{p\mid q}|A_p|$ for $q\mid r$ and $\rho=\rho_r$. Ignore tuples with $\rho=0$. At fixed $b$ there are at most $3^{\omega(r)}=B^{o(1)}$ choices. For a choice at $d$ let $\Lambda_d$ be the integer vectors reducing into those lines at every $p\mid d$. Its index is $d^2$.

Write $y=b/B$. Use the [real function and small-prime indicator](CompactLattices.md#define-a-bounded-sum)
$$
F_b(n)=f_y(n/N)P_b(n),\qquad n=(x_1,x_2,x_3)\in\mathbb Z^3.
$$
In particular $F_b(0)=0$, $0\le F_b\le1$ and $F_b$ vanishes outside $\|n\|_\infty\le CN$. The indicator $P_b$ has fixed period $K=\prod_{p\le H}p^{4H+4}$ coprime to $r$. Denote its mean on residue columns modulo $K$ by $\overline P_b$. Call $n$ primitive at $r$ if $\gcd(x_1,x_2,x_3,r)=1$.

Fix $0<\eta<1/2$, $\tau=\eta/10000$ and $Q=B^{5/2-\eta}$. Use only **regular** primary tuples, meaning that
$$
a w_1^3+b_3 w_2^3+c w_3^3-3v w_1 w_2 w_3\ne0
\quad (0<\|w\|_\infty\le2 B^{1/2-\eta/2},\ w\in\mathbb Z^3).
\tag{1}
$$
The [linear count at fixed $w$](DualCubicFrequencies.md#how-often-a-small-cubic-is-exactly-zero) excludes $O(B^{7/2})$ tuples, also $o(B^4)$ after weighting by $\rho$. Write $\mathcal B$ for the retained set.

Define $J(q)=\prod_{p\mid q}(p^2+p+1)$, the number of unrestricted projective line choices. This function is separate from the fixed congruence modulus in the primary marginal. For each $d\mid r$, put $t=r/d$ and define
$$
\boxed{\displaystyle
T_b(d)=\frac{\rho_t}{J(t)}
  \sum_{\text{allowed choices at }d}
  \sum_{\substack{n\in\Lambda_d\\\gcd(n,r)=1}} F_b(n).}
\tag{2}
$$
The notation $\gcd(n,r)$ includes all three coordinates. For each vector primitive at $r$ there is exactly one projective line through its reduction at each prime. Thus (2) is the expected point count times $\rho$ when the primes of $d$ use independent uniform choices from $A_p$ and the primes of $t$ use independent uniform choices from **all** projective lines. In particular $T_b(r)$ is the actual sum over all allowed choices.

### Why the actual count still works

Let $P(X)$ count planes in $\mathrm{Cl}(D)[3]$ over negative fundamental $D$ in the window. I obtain the [same estimate as (7)](CompactLattices.md#compare-the-bounded-sum-with-the-planes)
$$
\begin{aligned}
\limsup_{B\to\infty}\left|
 B^{-4}\sum_{b\in\mathcal B}T_b(r)-192P(B^4)/B^4\right|
&\le C_1(1+L)e^{-\pi L/2}+C_2 u^{1/200}\\
&\quad+C_{L,u}(\delta^{1/200}+H^{-1/48})+C_L' H^{-1/2}.
\end{aligned}
\tag{3}
$$
The argument for this change matters. Simply dropping a cutoff from an unbounded lattice count would require a separate estimate.

* For a genuine plane the [content bound (2)](CompactLattices.md#a-lower-bound-that-uses-the-omitted-class) gives $r\gcd(n)\mid m$. Since $(r,d_s)=1$, the vector is primitive at $r$. For planes with all four least norms at least $uN$, the same argument gives $N\lambda_1(\Lambda_r^*)\ge u/(3CL)$ on every contributing choice. By [compactness and packing](CompactLattices.md#define-a-bounded-sum) there are only $O_{L,u,\delta,H}(1)$ vectors in the support per such choice. Removing irregular tuples costs $o(B^4)$ here.
* A [repeated class](CompactLattices.md#a-repeated-class-forces-a-short-normal) gives a nonzero integral zero of the cubic in (1) of norm at most $L$. Regularity rules it out for large $B$. A primitive principal ideal in the retained norm range is impossible for large $B$ as in the earlier argument.
* Planes with some least norm below $uN$ contribute at most 192 per plane by the [radial normalization](RadialIdeals.md#one-unit-of-weight-for-every-class). Use [the estimate (8)](CompactLattices.md#a-tail-estimate-from-the-dyadic-boxes). All other genuine losses are the radial, degenerate and determinant losses already counted in (7) there.
* On fundamental discriminants the [relaxed tests](ConductorRays.md#integrality-on-the-lines) are exact. All nonfundamental contributions, even before imposing primitivity and regularity, cost $O_L(B^4 H^{-1/2})$ by the [conductor sum](ConductorRays.md#sum-over-conductors).

This proves (3). It also shows that we can remove a subset of $\mathcal B$ of total $\rho$-weight at most $\xi B^4$ with an additional $O_{L,u,\delta,H}(\xi)$ in (3). For this last claim charge the removed large-norm planes **by their vectors** using the packing bound. Keep the original estimates on the other contributions.

## Uniform average with many actual directions

For every $b\in\mathcal B$ and every $d\mid r$ with $d\le Q$, I get
$$
T_b(d)=M_b+O_{L,u,\delta,H,\eta}(\rho B^{-c_\eta}),\qquad
M_b=\rho\frac{N^3}{r^2}\frac{\varphi(r)}{r}\,
\overline P_b \int_{\mathbb R^3}f_y(z)\,dz ,
\tag{4}
$$
where $c_\eta>0$ depends only on $\eta$. Here $\varphi$ is Euler's totient. The important point is that the main term is **independent of which primes were retained**, even before averaging over $b$.

Fix the allowed directions at $d$. Expand the primitivity condition by inclusion and exclusion with the Möbius function $\mu$. For $e\mid d$ impose zero modulo $e$ on $\Lambda_d$, giving a sublattice $\Lambda_{d,e}$ of index $d^2e$. For $j\mid t$ impose $n\equiv0\bmod j$. Its intersection with that sublattice is $j\Lambda_{d,e}$ because $(j,d)=1$. We need the normalized sum
$$
\frac{d^2}{N^3}\sum_{n\in j\Lambda_{d,e}}F_b(n).
$$
For $j\le B^\tau$ it equals
$$
\frac{\overline P_b}{e j^3}\int f_y
 +O_{L,u,\delta,H,\eta}(B^{-90\tau}).
\tag{5}
$$
Indeed [the lattice estimate (2)](DualCubicFrequencies.md#from-frequencies-to-integer-counts) applies to $\Lambda_{d,e}$, with period $Kj\le B^{20\tau}$ for sufficiently large $B$. In the lattice, the fraction of cosets passing the periodic test is $\overline P_b/j^3$ since $K,j,d$ are pairwise coprime. Regularity gives $Z_*=0$. To apply the real estimate, integrate the three level indicators of the truncated decreasing radial weights separately. The resulting real sets have fixed semialgebraic complexity by [the radial argument](RadialIdeals.md#compare-the-new-count-with-the-planes). This handles their boundaries as well.

For $j>B^\tau$, bound the sum by $O(1/j)$ after normalization. On each ray of $\Lambda_{d,e}$ the nonzero vectors in the centered support box run through the first $m_0$ multiples of the first lattice vector. The sublattice $j\Lambda_{d,e}$ takes $\lfloor m_0/j\rfloor$ of these, at most $m_0/j$. Use (5) with $j=1$ for the box indicator without the periodic test, or directly use the same lattice estimate for that box. The zero vector has zero weight. The claimed main term of (5) is also $O(1/j)$ in this range.

There are only $B^{o(1)}$ divisor pairs. Summing with $\mu(e)\mu(j)$ therefore gives, up to $O(B^{-\tau+o(1)})$,
$$
\overline P_b\int f_y\,
 \prod_{p\mid d}(1-p^{-1})\prod_{p\mid t}(1-p^{-3}).
$$
Multiply by $N^3/d^2$, by the number $\rho_d$ of retained direction choices, and by $\rho_t/J(t)$. The identity
$$
\frac{1-p^{-3}}{p^2+p+1}=\frac{1-p^{-1}}{p^2}
$$
proves (4), since $N^3/r^2$ is bounded at fixed cutoffs. One may take $c_\eta=\tau/2$ for sufficiently large $B$.

## Only large products remain in the centered expansion

For $s\mid r$ define the signed difference
$$
D_b(s)=\sum_{d\mid s}\mu(s/d)T_b(d).
$$
It is the term obtained by using the difference between the actual and unrestricted probability laws at every prime of $s$ and the unrestricted law elsewhere, with total scale $\rho$. By [finite inversion, also checked in Lean](DeterminantSieve.lean), $T_b(r)=\sum_{s\mid r}D_b(s)$. The $s=1$ term is the unrestricted average.

For $1<s\le Q$, the main terms (4) cancel exactly. Even the sum of absolute errors over these products satisfies
$$
\frac1{B^4}\sum_{b\in\mathcal B}
 \sum_{\substack{s\mid r\\1<s\le Q}}|D_b(s)|
 \ll B^{-c_\eta+o(1)}
\tag{6}
$$
by the divisor bound and $\rho=B^{o(1)}$. Every unresolved product has
$$
s>B^{5/2-\eta},\qquad r/s\le C B^{1/2+\eta}.
$$
This assertion concerns the modified primitive count (2). The use of regularity and the absence of a lattice cutoff in that count are essential to this proof.

## A bound for the first omitted prime

The following elementary sieve gives two kinds of control. It bounds the total weight of tuples on which the omitted primes might still be small. It also controls short dual vectors for the Hecke comparison below. It does not use an independence assumption on large prime factors of $m$.

Order the primes of $r$ increasingly. For a fixed $0<\alpha<1$ let $a_0$ be the longest initial product at most $B^\alpha$, including 1 if necessary. Let $p_*$ be the next prime. It exists for large $B$ because $r\gg_{H,\delta}B^3$. Put
$$
i=\left\lfloor\frac{\log B}{\log p_*}\right\rfloor.
$$
Include all tuples before the regularity cut. I claim
$$
 B^{-4}\sum_{b:\,i=k}\rho(b)\ll_{\alpha,L,H,\delta} e^{-k}
 \quad(k\ge0).
\tag{7}
$$
If we multiply the summand by $\sum_{p\mid a_0,\,p>R}1/p$, the bound gains a factor $O(1/R)$ for $R\ge2$.

### An upper bound with fixed directions

Fix $a_0=q$ and the directions at its primes. Set $P=q\prod_{p\le H}p$ and
$$
Y=\min(B^{(1-\alpha)/10}, B^{1/(k+1)}).
$$
Any prime $p\le Y$ outside $P$ must miss $m$, because $p_* > B^{1/(k+1)}$. The directions impose exactly $\varphi(q)$ possible primary residue tuples modulo $q$. Indeed for each unit $a$ they prescribe $(v,a,b_3,c)=a(lk,1,l^3,k^3)$ at every factor. The other tests can be dropped for this upper bound.

For squarefree $h$ coprime to $P$, with $h\le Y^2$, the number in the full primary box satisfying these residues and $h\mid m$ is
$$
\frac{\varphi(q)}{q^4}\frac{(2CB)^4}{h}
 \big(1+O_C(qh/B)\big).
$$
There are $p^3$ solutions to $ab_3c=v^3$ modulo a prime $p$. Indeed the cases $v\ne0$ and $v=0$ contribute $(p-1)^3$ and $p^3-(p-1)^3$. Apply the Chinese remainder theorem and count each coordinate in an interval. The condition $qh=o(B)$ is uniform here.

For clarity, on the divisor-closed set $\mathcal D$ of squarefree $l\le Y$ coprime to $P$, put
$$
G=\sum_{n\in\mathcal D}\frac1{\varphi(n)},\qquad
\lambda_l=\frac{l}{G}\sum_{n\in\mathcal D:\,l\mid n}
  \frac{\mu(n/l)\mu(n)}{\varphi(n)}.
$$
We have $\lambda_1=1$, $|\lambda_l|\le l$ and
$$
\sum_{l,j\in\mathcal D}\frac{\lambda_l\lambda_j}{[l,j]}
=\sum_{n\in\mathcal D}\varphi(n)
 \left(\sum_{l\in\mathcal D:\,n\mid l}\lambda_l/l\right)^2=1/G ,
$$
where $[l,j]$ is the least common multiple. The first step expands the gcd as a sum of totients. The inner sum equals $\mu(n)/(G\varphi(n))$ by inversion. The square of $\sum_{l\in\mathcal D,\, l\mid m}\lambda_l$ majorizes the sieve indicator. The accumulated relative-scale error is $O_C(qY^4/B)$, which is smaller than $1/\log B$.

Grouping integers by their radical gives $G\ge\sum_{j\le Y,(j,P)=1}1/j$. Splitting every integer into a part supported on $P$ and a coprime part shows that the last sum is at least $(\varphi(P)/P)\sum_{j\le Y}1/j$. Thus the number for these fixed directions is at most
$$
\ll_{C,H} B^4\,\frac{\varphi(q)}{q^4}
                 \frac{q}{\varphi(q)\log Y}.
\tag{8}
$$

### Summing the products

There are at most $J(q)$ possible direction patterns at $q$, and
$\varphi(q)J(q)/q^4=\prod_{p\mid q}(1-p^{-3})/q\le1/q$.
The primes in $r/q$ are larger than $B^{1/(k+1)}$ and their product is at most $CB^3$. Hence their total choice multiplier is at most $3^{4(k+1)}$ for large $B$. These are the only multiplicities still to insert in (8).

For $k\ge1$ let $z=B^{1/k}$. Then
$$
B^{\alpha-1/k}<q\le B^\alpha,\qquad p\mid q\ \Longrightarrow\ p\le z .
$$
Also $p_*$ tends uniformly to infinity, since $B^\alpha<q p_*\le\prod_{p\le p_*}p$. In particular $\log z\to\infty$ uniformly on the nonempty ranges. Fix $A>0$ large enough that $A\alpha>4\log3+2$. Take $\sigma=A/\log z$. Rankin's inequality gives
$$
\sum_q\frac1q\frac{q}{\varphi(q)}
\le e^{-A(\alpha k-1)}
 \prod_{p\le z}\left(1+\frac{p^\sigma}{p-1}\right)
\ll_A e^{-A(\alpha k-1)}\log z .
\tag{9}
$$
Here $\sum_{p\le z}(\log p)/p\ll\log z$ follows by bounding $\sum_{p\le z}\lfloor z/p\rfloor\log p$ by $\log(\lfloor z\rfloor!)$. The product in (9) differs by a bounded factor from $\prod_{p\le z}(1-1/p)^{-1}$, since $p^\sigma-1\ll_A\log p/\log z$. The latter product is $O(\log z)$ by comparison with $\zeta(1+1/\log z)$ using the same sum. For $k=0$ use $q\le B^\alpha$ and the product with $\sigma=0$, $z=B$.

Now $\log z/\log Y\ll_\alpha1$. Combine (8) and (9) to get (7). If a reciprocal of a marked prime $p>R$ of $q$ is also summed, the product estimate acquires a factor at most $\sum_{R<p\le z}p^{\sigma-1}/(p-1)\ll_A1/R$, since $p^\sigma\le e^A$. This proves the additional assertion. The primes of $r/q$ contribute at most $4(k+1)/p_*$ to the reciprocal sum, which tends to zero on average by (7) and the uniform growth of $p_*$. In particular
$$
\limsup_{B\to\infty} B^{-4}\sum_b\rho(b)
       \sum_{\substack{p\mid r\\p>R}}p^{-1}
\ll_{\alpha,L,H,\delta}1/R .
\tag{10}
$$

## Evaluate the mean

By (4) it suffices to average $M_b$. The only change from the [primary marginal (10)](CompactLattices.md#the-primary-marginal) is the factor $\varphi(r)/r$. At each fixed primary residue class there, it replaces $\gamma_H$ by
$$
\gamma'_H=\prod_{p>H}\left(1-\frac1p+\frac{(1-1/p)^5}{p}\right).
\tag{11}
$$
To see this, first include $1-1/p$ only for $p\mid r$ through a fixed $R>H$. Partition into residue classes at the higher cutoff $R$ using the modulus there. Retain the old requirements at $p\le H$ and impose the original conditions at $H<p\le R$, with the actual number of directions and the extra factor at simple unit primes. Apply the earlier marginal at $R$ to the remaining primes. Each fixed factor at $H<p\le R$ is exactly the factor in (11), since the old simple-unit contribution is $(1-1/p)^4/p$. Take $B\to\infty$, then $R\to\infty$ using (10) and $1-\prod(1-x_i)\le\sum x_i$ for $0\le x_i\le1$. Removing the irregular tuples costs $o(B^4)$ in the mean.

On each fixed residue class the remaining real weight is bounded. It is continuous almost everywhere by dominated convergence off the real boundary, whose joint measure is zero by the polynomial tests in the [earlier comparison](CompactLattices.md#what-would-finish-this-moment). Approximation or the continuity-set criterion permits this weight in the marginal. Thus with $\Omega$ the scaled primary region and $a_{p,e}$ the [small-prime means](DeterminantSieve.md#local-estimates-used-in-the-proof),
$$
\lim_{B\to\infty}B^{-4}\sum_{b\in\mathcal B} M_b
=\gamma'_H\left(\prod_{p\le H}\sum_{e=0}^H a_{p,e}\right)
   \int_\Omega |m(y)|^{-2}\int f_y(z)\,dz\,dy .
\tag{12}
$$
Indeed $N^3/r^2=d_s^2/|m(y)|^2$ and the residue average of $d_s^2\overline P_b$ gives the small-prime product as in [formula (14)](CompactLattices.md#what-would-finish-this-moment). Because $\gamma'_H\to1$, the successive limits $H\to\infty$, $\delta\downarrow0$, $u\downarrow0$, $L\to\infty$ give $12/\pi^2$ by the same local and real calculations.

## A finite comparison for the moment

Let $d_b$ be the longest initial product of the increasingly ordered primes of $r$ with $d_b\le Q=B^{5/2-\eta}$. Put $t_b=r/d_b$ and let $p_0$ be its smallest prime. For large $B$, $t_b>1$ and
$$
t_b/p_0 < r/Q\le C B^{1/2+\eta}.
$$
If $r$ has a prime above $CB^{1/2+\eta}$, then $t_b$ consists just of the largest prime. Indeed all other primes have product below $Q$.

Fix an integer $k_0\ge1$ and set $\beta=1/(k_0+1)$. Keep only $b$ with $p_0>B^\beta$. There are at most $4/\beta$ primes of $t_b$ there. The excluded total $\rho$-weight divided by $B^4$ is $O_{L,\delta,H}(e^{-k_0})$ by (7) with $\alpha=1/2$, since $p_0\ge p_*$. Define
$$
\mathcal E_{k_0}(B)=
B^{-4}\sum_{\substack{b\in\mathcal B\\p_0>B^\beta}}
\big(T_b(r)-T_b(d_b)\big).
\tag{13}
$$
By (3), (4), (7) and (12), for any one fixed $\eta$ in the stated range, the predicted second moment is equivalent to
$$
\boxed{\displaystyle
\limsup_{L\to\infty}\limsup_{u\downarrow0}\limsup_{\delta\downarrow0}
\limsup_{H\to\infty}\limsup_{k_0\to\infty}
\limsup_{B\to\infty}|\mathcal E_{k_0}(B)|=0.}
\tag{14}
$$
In detail, for the actual count use the last observation after (3) with $\xi\ll_{L,\delta,H}e^{-k_0}$. On the comparison side use (4), which holds uniformly for the selected $d_b$ and gives $T_b(d_b)\ll_{L,u,\delta,H,\eta}\rho$ for large $B$. Hence removing the same tuples costs $O_{L,u,\delta,H,\eta}(e^{-k_0})$ on that side. Send $k_0$ to infinity **after** $B$ and before any of the geometric or small-prime cutoffs. The remaining errors vanish in the displayed order. The triangle inequality works in both directions using [the first-moment conversion](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions).

Here is an explicit form of the difference under the sum. For $n$ primitive at $r$ put
$$
g_b(n)=\gcd(r,\,a x_2x_3-v x_1^2,\,b_3 x_1x_3-v x_2^2,\,c x_1x_2-v x_3^2).
$$
At any prime of $r$ the three congruences force either all coordinates zero or all units. In the unit case, divide by the first coordinate squared to recover the line equations. Each nonzero vector selects exactly one line. Consequently
$$
T_b(r)-T_b(d_b)=
\sum_{\substack{\gcd(n,r)=1\\d_b\mid g_b(n)}} F_b(n)
\left(\mathbf1_{t_b\mid g_b(n)}-\frac{\rho_{t_b}}{J(t_b)}\right).
\tag{15}
$$
All terms here can be computed on the original four plus three integers. For a single remaining prime the subtracted quantity is exactly $|A_p|/(p^2+p+1)$. The summation over $n$ is very short relative to the final modulus. The fact that the parentheses have mean zero on unrestricted primitive residue columns does not evaluate their average on these integers.

**Next question.** Estimate (15) on average in $b$ with $t_b$ restricted as above. The case of one remaining prime is a concrete first test. A bound only for primes below $B^{1/2}$ would miss the entire one-prime case when $r$ is comparable with $B^3$ and $d_b\le Q$.

## Recover the primary tuple from a basis

Here is a separate structural constraint on the actual choices. For an oriented integer basis $M$ of $\Gamma_r=r\Lambda_r^*$ one has $\det M=r$. Conversely an integer matrix of squarefree positive determinant $r$ has rank two modulo every $p\mid r$. Rank at most one would force $p^2\mid\det M$ by integer row operations modulo $p$.

Take $U=\operatorname{adj}(M)^T$. At every $p\mid r$ a nonzero column of $U$ spans the normal line to the columns of $M$, since $M^T U=rI$. Such a column exists because of rank two. **The column may depend on $p$.** Normalize it to $(1,l,k)$ whenever its three entries are units. A zero coordinate rules out an actual choice.

For $p>3$ the cubic $C_b(X,Y,Z)=aX^3+b_3Y^3+cZ^3-3vXYZ$ vanishes identically on that plane if and only if the line is allowed. Indeed
$$
C_b(-lY-kZ,Y,Z)=(b_3-al^3)Y^3+(c-ak^3)Z^3+
 3(v-alk)(lY+kZ)YZ .
$$
The two pure coefficients and the $Y^2Z$ coefficient suffice. Equivalently all ten coefficients of $C_b(Mz)$ vanish modulo $r$ for an allowed basis with unit normals. One can check them by evaluating on the three unit vectors, their six pairwise sums and differences, and $(1,1,1)$. After the pure terms are known, the two mixed terms of each pair follow by adding and subtracting the two evaluations. The last value gives the triple product coefficient.

Combine $l,k$ by the Chinese remainder theorem. Modulo $r$,
$$
(v,a,b_3,c)=a(lk,1,l^3,k^3).
$$
Thus the three ratios with denominator $v$ are fixed. If $\|b\|_\infty\le T$ and $2T^2<r$, every cross minor comparing each ratio for two possible tuples is an integer divisible by $r$ of absolute value at most $2T^2$. All vanish. Hence the tuples are rational multiples. Positivity of $v$ makes the multiple positive. Specifying $d_s$, hence $|m|=d_s r$, forces its cube to equal one. **There is at most one such tuple**, even without specifying the sign of $m$. In the count this inequality holds eventually since $T=CB$ and $r\gg_{\delta,H} B^3$.

For a direct reconstruction try each positive $v\le\lfloor\sqrt{(r-1)/2}\rfloor$ coprime to $r$. Multiply the three residue ratios by $v$ and use centered representatives. Check the bound, determinant magnitude and other required cuts. The height bound makes the search complete within the uniqueness range. It does not guarantee existence for an arbitrary basis.

**Example.** For $D=-3299$ the test includes
$$
M=\begin{pmatrix}901&-364&-73\\-17&7&0\\0&0&1\end{pmatrix},
\qquad \det M=119=7\cdot17,\qquad d_s=1 .
$$
No column of $U$ works at both primes. Combining the normals gives $l=18,k=73$ modulo 119. Then $lk=5$, $l^3=1$ and $k^3=6$ modulo 119. The unique tuple up to the guaranteed height 7 is $(5,1,1,6)$, with $m=-119$. Outside the guarantee distinct tuples can agree. At $r=5$ and $d_s=1$ both $(1,-2,3,-1)$ and $(1,3,-2,-1)$ give $(1,1,2)$ as the line generator and $m=5$.

## A comparison for general lattice tests

Return to the [compact setup](CompactLattices.md#what-would-finish-this-moment), without the changes in (1)–(3). Fix an admissible residue class modulo $J_{\rm lev}=K\prod_{p\le H}p^H$ and $\kappa=r^2\bmod K$. Use the longest initial product $q\le B^\alpha$, $0<\alpha<1$, as in (7). Keep the actual choices at $q$ and replace the choices at $t=r/q$ by independent uniform projective lines. Give each primary tuple its full multiplicity $\rho$.

For this replacement I obtain the joint limit
$$
\frac1{B^4}\sum_{b\equiv b_*\bmod J_{\rm lev}}\rho(b)
 \,\mathbb E\,W(b/B,g_U,A_U)
\longrightarrow
\frac{\gamma_H}{J_{\rm lev}^4}
\int_{\Omega}\int W(y,g,A)\,d\mu_{K,\kappa}\,dy
\tag{16}
$$
for continuous compactly supported $W$. Here $U$ is a positive basis of the resulting $\Lambda_r$, $g_U=r^{-2/3}U$, $A_U=U\bmod K$. The expectation includes a uniform choice among the actual lines at each prime of $q$. The sum is over the original primary range. The density $\gamma_H$ is the one in [the original marginal](CompactLattices.md#the-primary-marginal), with exponent four. The exponent five in (11) arose from a different test with primitivity imposed.

### Tightness before averaging over the remaining primes

Tightness means that, up to arbitrarily small total normalized mass, the starting lattices lie in a common compact set. For unrestricted uniform projective lines at $q$, let $\Gamma_q=q\Lambda_q^*$. A fixed nonzero integer $w$ lies in $\Gamma_q$ with probability at most $\gcd(w,q)/q$. For $w\ne0\bmod p$ there are $p+1$ perpendicular lines out of $p^2+p+1$. For $w=0\bmod p$ all qualify.

The dual of $q^{-2/3}\Lambda_q$ is $q^{-1/3}\Gamma_q$. For $h=\theta q^{1/3}$, the chance of a nonzero dual vector of norm at most $\theta$ is bounded by
$$
\frac1q\sum_{0<\|w\|_\infty\le h}\gcd(w,q)
 \le\frac1q\sum_{e\mid q,\ e\le h}
    \varphi(e)(3h/e)^3\le54\theta^3 .
$$
Use $\sum e^{-2}<2$ and omit the zero vector before bounding. Consequently among the $J(q)$ patterns at most $54\theta^3J(q)$ are bad. The fixed-pattern bound (8) applies to every allowed pattern, and the larger set of unrestricted patterns bounds their number. Replacing $J(q)$ by this bad-pattern count in (7)–(9) shows that the actual weighted mass of bad starting lattices divided by $B^4$ is $O_{\alpha,L,H,\delta}(\theta^3)$. This counts primary tuples with the multiplicity at the remaining primes included. By [Mahler compactness](https://metaphor.ethz.ch/x/2021/fs/401-3362-21L/stoes2021.pdf#page=12), duality and the finite marking, the good starting lattices lie in a compact set.

### The full finite orbit at the remaining primes

Write $G=\mathrm{SL}_3(\mathbb R)$ and $\Delta(K)=\ker(\mathrm{SL}_3(\mathbb Z)\to\mathrm{SL}_3(\mathbb Z/K))$. Fix a positive basis $U_0$ for $\Lambda_q$. It is invertible modulo $K$ and $t$ since $\det U_0=q^2$. In these coordinates the independent unrestricted lines at $t$ are still independent and uniform. Let $D_t=\operatorname{diag}(1,t,t)$. The sublattices are exactly
$$
U_0\gamma D_t\mathbb Z^3,\qquad \gamma\in\Delta(K).
$$
Indeed $\Delta(K)$ surjects modulo $t$ onto the product of the special linear groups over its prime fields by lifting elementary matrices with coefficients zero modulo $K$. Those groups act transitively on the lines. The model $D_t$ selects the first coordinate line. The displayed lattices have index $q^2t^2$, so the congruences characterize them.

The marking $A=U_0D_t\bmod K$ is constant within this orbit. Two choices giving the same lattice differ on the right by an integral determinant-one matrix equal to the identity modulo $K$, since $A$ is invertible. Thus the normalized points are exactly one finite orbit of size $J(t)$ on $G/\Delta(K)$ translated on the left by $g_0=q^{-2/3}U_0$.

For any fixed matrix $A$ of determinant $\kappa$ modulo $K$, the map $g\Delta(K)\mapsto[(g,A)]$ identifies this quotient with the marked space in [the earlier averaging argument](CompactLattices.md#average-over-marked-lattices). Indeed the markings of determinant $\kappa$ form one orbit under the right action of $\mathrm{SL}_3(\mathbb Z)$. Reduction is surjective by elementary elimination over each prime power and the Chinese remainder theorem. Over a local ring one can move a unit entry to the pivot position by a signed row interchange and clear the column. The determinant-one diagonal pair $(a,a^{-1})$ is obtained from the product of the two signed interchanges with top right entries $a$ and $-1$. Each interchange with top right entry $s$ is $E_{12}(s) E_{21}(-1/s) E_{12}(s)$ in elementary shear notation. The stabilizer of $A$ is $\Delta(K)$, and invariant probability pushes to $\mu_{K,\kappa}$ by uniformity on each finite fiber.

Apply [Eskin and Oh, Theorem 1.2](https://arxiv.org/pdf/math/0409507#page=2) after inversion, which converts the right quotient into the left quotient in that theorem. The group is connected, noncompact and $\mathbb Q$-simple, and $\Delta(K)$ is arithmetic. The translating element $(t^{-2/3}D_t)^{-1}$ commensurates $\Delta(K)$ because its conjugation is by a rational diagonal matrix. For example the level $Kt$ subgroup works for both conjugations into level $K$. Its degree is $J(t)$ by the orbit count. This tends to infinity since $t\gg_{\delta,H} B^{3-\alpha}$. The theorem therefore gives the invariant average for each fixed starting point.

For the good starting lattices choose bases with $g_0$ in a compact set by taking finitely many local lifts. Changing that basis only permutes the unrestricted choices. There are finitely many values of $A$. On compact ranges of $y,g_0$, the functions of $x\Delta(K)$ given by $W(y,[(g_0 x,A)])$ form a compact family in the uniform norm, by continuity and a common compact support. A finite uniform approximation makes the convergence uniform on this family. The bad starting lattices cost $O(\theta^3\|W\|_\infty)$ at fixed parameters. Use the primary marginal for the resulting average and let $\theta\downarrow0$. This proves (16).

The [bounded test (13)](CompactLattices.md#what-would-finish-this-moment) is also permitted after joint convergence, by the same zero-boundary-measure argument there and convergence of total mass. This does not give uniform convergence over discontinuous tests at varying starting points. It also leaves the actual directions at the remaining primes untreated.

## Reproduce the checks

Run **python -I -B check-hecke-directions.py** from this directory. The [program](check-hecke-directions.py) uses the earlier [compact lattice helpers](check-compact-lattices.py) and records [exact results](HeckeDirectionsCheck.json). All fractions in the additional finite comparisons are exact.

* The census checks 42,181 nondegenerate triples in the same 312 fields. For these pointwise tests $r$ is the product of all simple determinant primes above 3 coprime to $v$. There are 4,517 cases with $r=1$. The other 37,664 pass the cubic restriction, and replacing $k$ by $-k$ fails in every one. The basis change forces 11,760 cases to need different columns at different primes.
* For 11,466 triples the height bound holds, and all are recovered from $M$ and $|m|/r$. They include 5,725 cases without a common column and 92 nonprimitive primary tuples. The other 26,198 cases with $r>1$ are outside the guarantee. The largest recovered modulus is $2,587,157$ with primary tuple $(125,-111,112,51)$.
* The finite test of (2) takes $b=(1,1,1,456)$ and $r=455=5\cdot7\cdot13$. It uses a separate integer weight $1+((x_1^2+2x_2x_3)\bmod 6)$ on the box of radius 11. It checks 12,016 primitive vectors, 323,361 unrestricted line patterns and all eight subsets against the direct filter in (15). Dividing by $\rho=9$, the actual average is $40/9$ and the unrestricted average is $41476/323361$. They differ substantially in this example. This finite identity test is outside the asymptotic hypotheses.
* The orbit test fixes a line at 5, takes $K=6$ and enumerates all $57\cdot133=7,581$ choices at 7 and 11 by integral matrices. It checks their determinants, ranks, marking and distinct pairs of lines. The dual incidence tests cover 3,996 normals over four fields and 9,760 nonzero integer vectors in 32 boxes. The sieve checks 35 exact weight systems, 3,535 majorant values and 46,325 primary residue tuples.

[Lean source](HeckeDirections.lean) · [Unposted Activity draft](HeckeDirectionsActivity.txt) · [Earlier compact comparison](CompactLattices.md)
