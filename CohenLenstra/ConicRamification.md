# Prescribing ramification while keeping independent unramified classes

Fix any finite set of primes outside
$$S=\{2,3,5,7,13,17,31,37,43,300319\}.$$
At each prime in the set prescribe any quadratic local algebra for the imaginary base field. This includes splitting, inertia and either ramified quadratic extension. For every sufficiently large $X$ there are **$\gg X^{1/12}/(\log X)^2$ distinct imaginary quadratic fields** through absolute discriminant $X$ which satisfy all the prescriptions and have the following additional property. Three explicit Kummer classes in the real mirror have fixed independent cubic residue signatures and generate an unramified $C_3^3$ extension of the imaginary field. At least nine of its thirteen $C_3^2$ subextensions require two independent real ideal classes. The implied constant and the threshold can depend on the prescribed local data.

There is also a family with two specified unramified classes and $\gg X^{1/4}/(\log X)^2$ distinct fields under the same prescriptions. To obtain these results we change the slopes in the [earlier conic construction](TransverseConicPlanes.md). Each of its two original pairs of slopes excludes a set of primes of density $9/16$ from ramification. Even with unlimited parameter height, the total 3-torsion weight of **all** discriminants obeying either one of these restrictions is $O(X/(\log X)^{9/16})$ per restriction. This rules out deriving the full linear mean from their bounded-rank fields alone.

## Which primes a fixed pair of slopes excludes

For a nonzero rational slope $\lambda$, write $F_\lambda(b)=\lambda^3 b^2+(3\lambda^2-1)b+3\lambda$ and $d_\lambda=1-6\lambda^2-3\lambda^4$. If $B=F_\lambda(b)$, then
$$(2\lambda^3 b+3\lambda^2-1)^2=4\lambda^3 B+d_\lambda.$$
A common trace for a fixed list of slopes gives a real field $R=\mathbf Q(\sqrt{B^2-4})$ and the imaginary mirror $K=\mathbf Q(\sqrt{-3(B^2-4)})$. Omit $2,3$ and the finitely many numerator and denominator primes of the nonzero slopes and branch constants below. Assume the constants are nonzero.

If an odd remaining prime $p$ ramifies, then $B$ is integral at $p$. At a pole of $B$, the expression $B^2-4=B^2(1-4/B^2)$ is a local square. Now $B\equiv2$ or $-2\bmod p$, and all $b_i$ are integral since the leading coefficients of $F_{\lambda_i}$ are units. At sign $s=\pm1$, each $4\lambda_i^3(2s)+d_{\lambda_i}=(1-s\lambda_i)^3(1+3s\lambda_i)$ must be a square modulo $p$. Define its rational squareclass by
$$P_i=(1-\lambda_i)(1+3\lambda_i),\qquad M_i=(1+\lambda_i)(1-3\lambda_i).$$
Thus either all $P_i$ are squares at $p$ or all $M_i$ are.

In $\mathbf Q^\times/\mathbf Q^{\times2}$ let $d_+$ and $d_-$ be the dimensions spanned by the two lists separately and $d_*$ the dimension of their combined span. Quadratic reciprocity and the prime number theorem in fixed arithmetic progressions give equally frequent characters of this combined span. The prime density excluded by this necessary test is exactly
$$\delta=1-2^{-d_+}-2^{-d_-}+2^{-d_*}.$$
Indeed the proportions annihilating each span are $2^{-d_+}$ and $2^{-d_-}$, and the proportion annihilating both is $2^{-d_*}$. A finite union of residue classes describes the excluded primes. The density is positive whenever both spans are nonzero.

| Slopes | Squareclasses of $P_1,P_2$ | Squareclasses of $M_1,M_2$ | Excluded density |
|---|---|---|---:|
| $3/313,\ 18/193$ | $24955,\ 1729$ | $1501,\ 29329$ | $9/16$ |
| $2,\ 6$ | $-7,\ -95$ | $-15,\ -119$ | $9/16$ |
| $3/7,\ 6/31$ | $1,\ 1$ | $-5,\ 481$ | $0$ |

Each of the first two combined lists has sixteen distinct squareclasses of subset products. For the last pair we will prove actual local realizability. [Exact squareclasses, finite residue counts and supporting certificates](check-conic-ramification.gp)

## A uniform bound for the 3-torsion contribution

Let $\mathcal B$ be either excluded prime set from the first two rows. Let $\mathcal D_\mathcal B(X)$ contain all negative fundamental discriminants of absolute value at most $X$ divisible by no prime of $\mathcal B$. Write $T(D)=3^{r(D)}$, where $r(D)$ is the 3-rank of the imaginary quadratic class group. We prove
$$\sum_{D\in\mathcal D_\mathcal B(X)}T(D)\ll X/(\log X)^\delta.$$

For a squarefree $q$ supported on $\mathcal B$, put $g(q)=\prod_{p\mid q}(p+1)^{-1}$. The sum of $T(D)$ over *all* negative fundamental $D$ through $X$ divisible by $q$ equals
$$C X g(q)+O_\epsilon\!\left(X^{5/6}+X^{2/3+\epsilon}q^{2/3}+\sqrt X\,q\right)$$
with an absolute positive $C$. Hasse's correspondence counts $(T(D)-1)/2$ negative cubic fields of discriminant $D$. For these cubics exclude total ramification everywhere and require partial ramification at $p\mid q$. The relative main density at each such $p$ is $1/(p+1)$. The secondary mass is bounded uniformly since the local weights are positive and the local sets are subsets of the unrestricted ones. The error in Theorem 1.3 multiplies by at most $q^{2/3}$. The count of the quadratic discriminants themselves has the same relative density $g(q)$. For an elementary error estimate, separate the finitely many odd residue classes of the squarefree radicand after removing its factor of two, write the odd part as $qk$, and require $(k,q)=1$. Expand the squarefree indicator by $\sum_{a^2\mid k}\mu(a)$ with $(a,2q)=1$ and coprimality by $\sum_{e\mid(k,q)}\mu(e)$. Counting one odd residue class modulo four in the remaining variable gives $O(\tau(q)\sqrt X)$ including the main-series tail, which suffices. [Bhargava, Taniguchi and Thorne, Theorem 1.3 and Table 1](https://arxiv.org/pdf/2107.12819#page=2) · [Cubic correspondence and normalization](NonicSecondMoment.md)

Here is the upper sieve with its dependence on $q$. Take $z=X^{1/40}$ and let $I$ be the squarefree integers at most $z$ supported on $\mathcal B$, including one. Set $G=\sum_{m\in I}1/m$. Choose real weights $\lambda_d$ on $I$ by the invertible equations
$$\sum_{m\mid d,\ d\in I}\lambda_d g(d)=\mu(m)/(mG)\qquad(m\in I).$$
Möbius inversion gives $\lambda_1=1$ and $|\lambda_d|\le1$. Indeed their absolute values are
$$G^{-1}\prod_{p\mid d}(1+1/p)\sum_{k\in I,\ k\le z/d,\ (k,d)=1}1/k.$$
Expanding the product gives distinct indices $ke\in I$ with $e\mid d$. Also
$$\sum_{d,e\in I}\lambda_d\lambda_e g([d,e])
=\sum_{m\in I}m\left(\sum_{m\mid d,\ d\in I}\lambda_d g(d)\right)^2=1/G,$$
since $g([d,e])=g(d)g(e)\sum_{m\mid(d,e)}m$. Here $[d,e]$ denotes the least common multiple. The square of $\sum_{d\in I,\ d\mid D}\lambda_d$ majorizes the indicator of $\mathcal D_\mathcal B$. Applying the uniform estimate to each least common multiple at most $z^2$ gives an upper bound $CX/G+O(X^{9/10})$. There are at most $z^2$ ordered pairs and one can take $\epsilon=1/100$.

Finally $G\gg(\log z)^\delta$. To see the lower bound, use the Euler product over $p\in\mathcal B$, $p\le z^\theta$, of $1+1/p$. Mertens' theorem in the fixed progressions makes this product comparable to $(\log z)^\delta$ for any fixed $\theta>0$. In its expansion give an index $n$ weight proportional to $1/n$. The expected $\log n$ is $\sum \log p/(p+1)\le 2\theta\log z$ for large $z$. Fix $\theta<1/4$. At least half of this weight lies at $n\le z$. This proves the bound. [Exact checks of the sieve weights and diagonal identity at cutoff 400](check-conic-ramification.gp)

Every bounded statistic on either excluded-prime family has zero contribution to the original limiting frequencies. All the planes *containing* the real unit line over these fields also contribute $O(X/(\log X)^\delta)$, since their number per field is at most $T(D)$. For all planes the count is $(T-1)(T-3)/48$. Consequently the contribution from fields with
$$r(D)\le(\delta-\epsilon)\log_3\log X,\qquad 0<\epsilon<\delta,$$
is $O_\epsilon(X/(\log X)^\epsilon)$. A possible linear contribution of these families to the unbounded second moment would have to come from above this growing rank cutoff. [Lean bound for the truncated plane weight](ConicRamification.lean)

Through $|D|\le100000$ the full list has 30,392 imaginary fields, total $T=54,676$, and 214 planes. The first prime restriction leaves 10,733 fields, $T=19,481$, and 72 planes. The second leaves 9,762 fields, $T=17,680$, and 77 planes. These counts include every field that survives the relevant prime test. The first excluded discriminants are $-47$ for the first restriction and $-23$ for the second. [Certified class group census](check-conic-ramification.gp)

## A family that permits every prescribed local squareclass

Put $\lambda=(w+1)/(w^2+w+1)$. At $B=2$, $b=w^3-1$ and $t=w^2$ satisfy both $t=1+\lambda b$ and $1+2b+b^2=t^3$. Choose $w_1=2,w_2=5$. This gives the third row of the table and a simultaneous rational branch point with shifts $7,124$. Its plus-sign constants are $(8/7)^2,(35/31)^2$.

Use the rational conic formulas from the preceding construction with this branch point as seed. Explicitly $\kappa=(14/31)^3$, $x_1^0=32/49$, $x_2^0=875/961$, and
$$x_2+x_1\sqrt\kappa=(x_2^0+x_1^0\sqrt\kappa)
\left(\frac{1+z\sqrt\kappa}{1-z\sqrt\kappa}\right)^j,\qquad
b_i=\frac{x_i-3\lambda_i^2+1}{2\lambda_i^3},\qquad B=F_{\lambda_i}(b_i).$$
Take $j=1$ or $3$. Here $d_{\lambda_2}-\kappa d_{\lambda_1}=5105423/6464647$ is nonzero. Both seed coordinates are positive, so $B>2$ on a sufficiently small positive real interval. One has $B(0)=2$ and
$$B'(0)=j\,196000/25947.$$
In reduced coordinates $B=P/Q$ the polynomial $P^2-4Q^2$ has affine degree $8j-1$ with simple roots, including zero. Infinity is the other rational branch point seen from this coordinate. The squarefree homogenization has degree $8j$. [Exact symbolic checks](check-conic-ramification.gp)

The following local neighborhoods ensure independence and passing at three. In the last three rows, $u$ is sent to the indicated simple root of $u^2-Bu+1$. The characters refer to $u,u+b_1,u+b_2$ in order.

| Modulus | $z$ for $j=1$ | $z$ for $j=3$ | $(B,b_1,b_2)$ | $u,\omega$ | Cubic characters |
|---|---:|---:|---|---|---|
| 243 | 189 | 63 | $(0,0,0)\bmod9$ | | all pass at three |
| 13 | 7 | 1 | $(12,6,8)\bmod13$ | $9,3$ | $(2,1,2)$ |
| 37 | 21 | 2 | $(5,24,18)\bmod37$ | $33,26$ | $(2,1,0)$ |
| 43 | 32 | 3 | $(28,34,24)\bmod43$ | $39,36$ | $(0,2,1)$ |

The matrix determinant is nonzero modulo three. At the auxiliary primes each $t_i$ is a unit. In the first row the denominator $1-\kappa z^2$ is a 3-adic unit and dividing the centered coordinates by $2\lambda_i^3$ loses at most three powers of three. Thus the $z$ residue modulo $243$ controls all the indicated residues modulo nine. Three is inert in the real mirror.

At every other prime in $S$ take $z$ sufficiently close to zero. Then $u$ is integral with norm one and $(u-1)^2=(B-2)u$. Thus $u$ is arbitrarily close to one in either local quadratic algebra, including each factor if it splits. Each $u+b_i$ is arbitrarily close to the nonzero rational cube $w_i^3$, and its ideal valuations are divisible by three there. Outside $S$ the trace gcd and denominator arguments apply exactly as in the preceding proof. At an integral trace a prime dividing a shift norm cannot divide the shift trace. At a pole of order $2h$ the two valuations of $(u+b_i)/u$ are $0,-3h$, and $j\mid h$. It follows that $[(u+b_i)/u]$, $i=1,2$, are independent unramified classes for $j=1$. For $j=3$ all three $[u],[u+b_1],[u+b_2]$ are independent and unramified. [Proof at integral and nonintegral primes](TransverseConicPlanes.md#varying-both-shifts-while-preserving-the-test)

For $p\notin S$, the rational function $f(z)=-3(B(z)^2-4)$ is regular at zero over $\mathbf Z_p$ and has derivative $-12 B'(0)$ a $p$-adic unit. For $z=p^v a$ with $v=1$ or $2$ and $a$ a unit,
$$v_p(f(z))=v,\qquad f(z)/p^v\equiv -12 B'(0)a\pmod p.$$
The parity of $v$ and the quadratic character of this unit specify any of the four squareclasses of $\mathbf Q_p^\times$. These are the four possible local quadratic algebras for $K$. This proves local realizability at *every* good prime. Each choice persists on an open $p$-adic neighborhood.

Weak approximation chooses one rational center simultaneously in all the prescribed neighborhoods, including the positive real interval and the fixed certificate neighborhoods. Apply Kulkarni and Levin's Theorem 1.2 to the double cover $y^2=B(z)^2-4$ after translating $z$ by that center. A sufficiently small neighborhood of zero at all the listed places now suffices. The theorem gives $\gg H^2/(\log H)^2$ distinct quadratic fields at rational parameters of height at most a fixed multiple of $H$. Clearing the square denominator bounds $|D|\ll H^{8j}$, including the linear factor from infinity in the homogenized branch form. Twisting by $-3$ preserves distinctness. This proves both field counts. At the parameter cutoff used in this proof there are at most $O(H^2)$ rational parameters. Thus the lower and upper field counts at that height agree in their power of $X$, with at most a logarithmic factor squared between them. The constants here are for a **fixed finite** prescription. [Kulkarni and Levin, Theorem 1.2](https://arxiv.org/pdf/2111.15582#page=2)

For a worked example, prescribe splitting at 11, inertia at 19, and ramification at both 23 and 47. The latter two conditions put the fields outside **both** earlier families. For each curve, the reproduction program constructs a single positive rational $z$ of 281-digit height by the Chinese remainder theorem. It checks the four requested local squareclasses, the residues at 3 and all three character primes, and the valuations near the branch at the remaining primes in $S$. Applying the counting theorem to these same neighborhoods gives the displayed lower bounds for fields outside both earlier restrictions. [Simultaneous rational parameters and checks](check-conic-ramification.gp)

There is a direct comparison for the original $p=3$ question. Among all imaginary quadratic discriminants satisfying any of the prescribed local conditions outside $S$, a positive proportion has trivial 3-Sylow group. The full local family has mean $T=2+o(1)$ by the local Davenport–Heilbronn theorem, and each nontrivial 3-Sylow group has $T\ge3$. Thus at least $1/2-o(1)$ within that local family have $T=1$. The family has positive density among fundamental discriminants. One can therefore form $\gg X^{1/12}/(\log X)^2$ disjoint pairs obeying the same prescribed local data through $X$. One field has trivial 3-Sylow group and the other has the three marked unramified classes. The limiting frequencies for the unrestricted problem remain open. [Bhargava and Varma, Corollary 4](https://arxiv.org/pdf/1401.5875#page=3)

Syxtek (GitHub **Atlascassiel**), working with Codex. The earlier first-moment observation is due to **perturbedmuffin**, and **xor2k** holds the earlier R3.H3 filing. The sieve uses the cited uniform local counting theorem of Bhargava, Taniguchi and Thorne and the new field count uses Kulkarni and Levin. Six supporting Lean declarations and the reproduction program accompany the written arguments. The full mean $1/48$, the remaining groups and the other odd primes remain open. [Prepared Activity text](ConicRamificationActivity.txt) · [Original conjecture and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
