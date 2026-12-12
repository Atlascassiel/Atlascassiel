# A polynomial bound on the period in the weighted sum

I next [found the exact bias when the cubic quotient is fixed modulo 12](QuotientBias.md) in the case $k=d=1$.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**The denominator in the real transform can be reduced from $12|m|\prod_{5\le p\le H}p^2$ to at most $12H^4|m|$.** The price is a signed sum with a squarefree index $d\le H$ and an error that vanishes in the required order of limits. The line choices remain the actual ones. The result still requires cancellation of the nonzero frequencies.

This is a written argument for review. It uses [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), including Theorem 1.1 and the estimates in the proof of Proposition 7.1, together with the earlier written reductions below. [Four Lean proofs](ShortPeriods.lean) check the finite expansion, the weighted inequality and the period bound. [Activity #2463393](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2462582) records these statements. The analytic bounds are separate.

## Which primes to keep

Start with the [weighted count](HesseFrequencies.md#a-smooth-version-of-the-plane-count) for the second moment at 3. Use $X=B^4$, $Q=(v,a,b,c)$, $m=abc-v^3\ne0$, $e_p=\operatorname{ord}_p(m)$ and the same smooth weight $f_{Q/B}(n/B^2)/X$ for $n\in\mathbb Z^3$. Retain the real cuts, regularity and the radical cuts. At the end take $B\to\infty$, then $H\to\infty$, then $\delta\downarrow0$, then $u\downarrow0$, then $L\to\infty$.

Let $R$ be the product of the primes $p\ge5$ with $p\parallel m$ and $p\nmid v$. Define
$$
 k=|m|/R,\qquad a_0=\prod_{\substack{p\mid k\\p\ge5}}p.
$$
Thus $R$ is squarefree and coprime to $k$. Impose the additional cut **$k\le H$** for $H\ge5$. It implies the earlier valuation restrictions and forces every prime above $H$ in $m$ to occur simply with $p\nmid v$. The cost of the additional cut is justified [below](#cost-of-the-additional-cut).

At 2, 3 and every prime of $k$ use the original indicator $P_p$. For $p\ge5$ with $p\nmid k$, let
$$
 U_p(n)=
 \begin{cases}
 1 & p\nmid m,\\
 \#\{\ell\text{ allowed at }p:n\bmod p\in\ell\}&p\mid R,
 \end{cases}
 \qquad C_p(n)=U_p(n)-P_p(n).
$$
The lines at $p\mid R$ are spanned by $(1,l,v/(al))$ for $al^3=b\bmod p$. At zero count **every** allowed line. The original sum already uses $U_p$ at $p>H$.

For these primes $C_p\ge0$. Off the determinant $U_p=1$. At a simple prime integrality forces any accepted point onto an allowed line and the origin fails the discriminant test. Conversely $U_p>0$ ensures integrality and the original row tests hold if $p^2\nmid D$, by the [local argument](ConductorRays.md#local-proof). Thus
$$
 C_p(n)=U_p(n)\,\mathbf1_{p^2\mid D}
 \quad\text{on the support of }U_p,\qquad C_p=0\quad\text{elsewhere}.
\tag{1}
$$
This identity is the reason for the expansion. At an ordinary simple determinant prime most points already have the right weight.

## Expand before taking the Fourier transform

Put $S=\{p:5\le p\le H,\ p\nmid k\}$. Write $d$ for a squarefree product of primes of $S$, allowing 1. Expand
$$
 \prod_{p\in S}P_p(n)=
 \sum_{d\mid\prod_{p\in S}p}\mu(d)
     \prod_{p\mid d}C_p(n)
     \prod_{\substack{p\in S\\p\nmid d}}U_p(n),
\tag{2}
$$
where $\mu(d)=(-1)^{\omega(d)}$. All factors apart from the sign are nonnegative.

**Discard $d>H$.** For any fixed $0<\sigma<1$, the sum of the absolute discarded masses in the normalized point count is
$$
 O_{L,\sigma}(H^{-\sigma}).
\tag{3}
$$
To see this write $D=f^2D_0$ with $D_0$ fundamental. All the expanded terms have integral $Y_i,D$ and the original test at 2. By (1), $d\mid f$. By [the uniform conductor estimate (5)–(6)](PrimeProjections.md#a-uniform-conductor-bound), after summing over $D_0$ and dividing by $X$ the mass at fixed $f$, with the full multiplicities of the relaxed tests, is at most
$$
 C_L\prod_{p^j\parallel f} C(j+1)^3p^{3\lfloor j/3\rfloor-2j}.
$$
The argument permits every simple prime or prime off the determinant to be relaxed at once. For each point the absolute terms gain at most $\prod_{p\mid f}(1+p^\sigma)$ when summed with the weight $d^\sigma$, by $C_p\le U_p$. Therefore the weighted total is bounded by
$$
 C_L\prod_{p\ge5}\left(1+C'(1+p^\sigma)p^{-2}\right)<\infty .
$$
Use $d^\sigma>H^\sigma$ on the discarded terms. The finite inequality is [tail in Lean](ShortPeriods.lean), taking $w(p)=p^\sigma$ and $T=H^\sigma$. In particular a point with two distinct conductor primes can require a large product in (2). One cannot simply assume that its retained terms cancel.

## The new period

For each surviving $d$ put
$$
 g=\gcd(d,R),\qquad r=R/g,\qquad
 K=12(a_0d)^2kg .
$$
The only remaining local factors apart from the lines of $r$ are $P_p$ for $p\mid6k$ and $C_p$ for $p\mid d$. Their respective periods divide $L_p=p^{e_p+2-\mathbf1_{p=3}}$ by [the local period calculation](TernaryMark.md#the-change-to-the-signed-sum). For $U_p$ it suffices to use modulus $p$ at simple primes and period one elsewhere. Thus the product of the indicated $L_p$ is $K$. It is coprime to $r$ and
$$
 \boxed{Kr=12(a_0d)^2|m|\le12H^4|m|.}
\tag{4}
$$
Here $a_0\le k\le H$ and $d\le H$. In particular $K\le12H^6$ even though $r$ can grow with $B$.

Write $\mathcal V_p(w)$ for the **normalized** Fourier transform of $P_p$ and $\mathcal C_p(w)$ for that of $C_p$, using the positive sign and dividing by $L_p^3$. The [number of perpendicular lines](HesseFrequencies.md#count-perpendicular-lines-without-searching-for-roots) at $p$ is $\nu_p(w)$. Summing a character over each line gives
$$
 \mathcal C_p(w)=
 \begin{cases}
 \mathbf1_{p^2\mid w}-\mathcal V_p(w) &p\nmid m,\\
 p^{-2}\mathbf1_{p^2\mid w}\nu_p(w/p^2)-\mathcal V_p(w)&p\mid R .
 \end{cases}
\tag{5}
$$
Divisibility of a vector here means divisibility of all its coordinates. Evaluate the first term of the second row as zero if $p^2\nmid w$. For a simple prime the frequency character of modulus $p^3$ must factor through reduction modulo $p$ to see any line sum. This explains the $p^2$ requirement and the factor $p^{-2}$.

Applying [Poisson summation](HesseFrequencies.md#frequency-formula-including-the-markings) to each term of (2) gives the following sum with the zero frequency **removed**,
$$
\begin{aligned}
 E^*={}&\frac1X\sum_{Q:\ k\le H}
 \sum_{\substack{d\le H,\ d\ {\rm squarefree}\\(d,6k)=1}}
 \mu(d)\frac{B^6}{r^2}
 \sum_{0\ne w\in\mathbb Z^3}
 \widehat f_{Q/B}\left(\frac{B^2w}{12(a_0d)^2|m|}\right)\\
 &\hspace{12mm}\cdot\prod_{p\mid6k}\mathcal V_p(w)
 \prod_{p\mid d}\mathcal C_p(w)
 \prod_{p\mid r}\nu_p(w).
\end{aligned}
\tag{6}
$$
All original cuts on $Q$ are understood. The displayed inner condition on $d$ already requires every prime factor to belong to $S$. Scalar units from the Chinese remainder theorem preserve both local tests and the line counts.

With $C_Q(w)=a w_1^3+b w_2^3+c w_3^3-3v w_1w_2w_3$, a nonzero summand satisfies
$$
 \boxed{|m|a_0d\mid C_Q(w).}
\tag{7}
$$
Indeed the [full determinant test](NormSupport.md) handles 2 and 3. At each prime of $a_0d$ the [extra factor test](ExtraDigit.md#result-and-example) applies to $\mathcal V_p$, and the other term in (5) even requires $p^2\mid w$ with $e_p\le1$. At a prime of $r$ a perpendicular line forces $p\mid C_Q(w)$. This proves the claim including primes dividing both $d$ and $m$.

## Why removing zero is legitimate

The physical bound (3) alone cannot justify the same estimate after deleting the zero frequency. I bound the continuous terms independently. Take the $B$ limit at each fixed $H$ before using any product of local means.

At an odd prime $p\ge5$, average over uniform local $Q,n$. Weight every indicator by $p^{2e_p}$. Write $A_p$ for the mean of $p^{2e_p}P_p$ and $B_p$ for the part with $e_p\ge2$ or with $e_p=1$ and $p\mid v$. By the [finite prime integral](RankTwoMass.md#the-finite-primes) and the [bounds on shared primes and higher powers](LongProductsResidues.md#the-shared-prime-and-higher-determinant-powers),
$$
 A_p=(1-p^{-2})^4,\qquad 0\le B_p\ll p^{-2}.
$$
For the shared simple part this also follows by $P_p\le$ the line multiplicity, with the scaled mean at each fixed primary at most three and the shared event of probability $O(p^{-2})$.

On the remaining primary set the mean of $p^{2e_p}U_p$, including the probability of that set, is
$$
 G_p=1-\frac1p+\frac{(1-1/p)^4}{p}.
$$
Indeed $p\nmid m$ has probability $1-1/p$. For simple determinant with unit $v$, choose three unit entries $v,a,b$ modulo $p$, solve for $c$, and require a simple lift. The mean number of cube roots of $b/a$ is one and the line count has mean $p^{-2}$ per line. Thus by positivity and subtraction the corresponding correction mean satisfies
$$
 0\le G_p-(A_p-B_p)\ll p^{-2}.
\tag{8}
$$

For the zero terms of the expansion, apply the [primary marginal (10)](CompactLattices.md#the-primary-marginal) to each fixed residue class. This applies because $H$ is fixed, and all the small-prime weights, the cut $k\le H$ and every index in the untruncated expansion are determined there, refining the modulus if needed. More explicitly, $B^6/r^2=(|m|/B^3)^{-2}(kg)^2$. Each prime in $kg$ therefore supplies $p^{2e_p}$ before its local mean. An uncorrected simple prime through $H$ instead gives the line count at zero, exactly the scaled mean of $U_p$. Primes above $H$ give the bounded factor $\gamma_H$ in that marginal. The [real integral](HesseFrequencies.md#frequency-formula-including-the-markings) is bounded in terms of $L$, and the two sparse primary cuts cost $o(1)$ at fixed cutoffs.

After weighting by $d^\sigma$, drop $k\le H$ in the resulting **nonnegative** residue sum. Bound the factors at 2 and 3 by the full local means. At $5\le p\le H$ the upper bound is
$$
 B_p+G_p+p^\sigma(G_p-A_p+B_p)\le1+O((1+p^\sigma)p^{-2}).
$$
The product converges for $\sigma<1$. Hence the limsup of the sum of absolute omitted zero terms is $O_{L,\sigma}(H^{-\sigma})$. With (3) this bounds the difference of the **nonzero** sums at the common cut $k\le H$ as well. One may sum absolute values over omitted indices $d$ after collecting their frequencies. This proof gives no absolute bound of this size over individual frequencies.

## Cost of the additional cut

The earlier determinant cut kept some tuples with $k>H$. I remove them **before** expansion.

* For the physical count on fundamental discriminants use the [dyadic estimates (8) and (9)](CompactLattices.md#a-tail-estimate-from-the-dyadic-boxes). The quantity $k$ is at most $3M_{\rm bad}$ because only a simple good 3 can be added. Thus this loss vanishes in the indicated limits. More explicitly, first separate planes with a small least norm and the degenerate tuples as in [the original comparison](CompactLattices.md#assemble-the-error). For the remaining planes (9) at $H/3$ bounds the normalized loss by $O_{L,u}(\delta^{1/200}+(H/3)^{-1/48})+o(1)$. For nonfundamental discriminants in the unexpanded count, some prime of the conductor exceeds $H$. Equation (6) of [the conductor estimate](PrimeProjections.md#a-uniform-conductor-bound) bounds all of these by $O_L(1/H)$.
* For the original zero term use the same fixed-residue limit as above, now with the original $P_p$. At primes above a fixed $Y\ge5$ through $H$, the mass with any prime of $k$ there is $O_L(\sum_{p>Y}B_p)=O_L(1/Y)$, since the other means are at most one. For the finitely many primes up to $Y$, the total means are finite, including at 2 and 3. The tail where their product of prime powers exceeds $H$ tends to zero by convergence of the finite product of series in the exponents. Take $H\to\infty$ before $Y\to\infty$.

This step uses the earlier estimates on the distribution of determinants. It does not assert a rate $H^{-\sigma}$ for the change of primary cut.

## Remaining question

Thus, under the earlier written estimates, the [second moment 6 at 3](HesseFrequencies.md#the-remaining-signed-count) is equivalent to
$$
 \limsup_{L\to\infty}\limsup_{u\downarrow0}
 \limsup_{\delta\downarrow0}\limsup_{H\to\infty}
 \limsup_{B\to\infty}|E^*|=0
$$
for all the stated smooth tests. Even at $k=d=1$ the multiplier $\prod_{p\mid |m|}\nu_p(w)$ depends on the same coefficients as the real transform. Only 2 and 3 then remain in the local period, which is 12. This is a concrete case in which to test cancellation. A proof that works only on this part would still leave the other parts. The [full odd-prime law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) is a further question.

## A finite check where truncation matters

Take $H=7$, $Q=(1,1,1,8)$ and $n=(35,70,-35)$. Here $m=7$, $k=1$. Look just at the factors at 5 and 7. Both original tests fail. At 5 the relaxed value is one and at 7 it is three, since the point is the origin on all three lines. Equation (2) gives

| $d$ | $Kr$ | Signed product at 5 and 7 | Retained |
|---:|---:|---:|:---|
| 1 | 84 | 3 | Yes |
| 5 | 2,100 | −3 | Yes |
| 7 | 4,116 | −3 | Yes |
| 35 | 102,900 | 3 | No |

The full sum is zero and the truncated sum is $-3$. This illustrates why an aggregate error bound is needed.

[Program](check-short-periods.py) · [Exact output](ShortPeriodsCheck.json) · [Activity text](ShortPeriodsActivity.txt)

Run from this directory with the two adjacent scripts [check-prime-projections.py](check-prime-projections.py) and [check-ternary-mark.py](check-ternary-mark.py).

~~~text
python -I -B check-short-periods.py
~~~

Eight local examples at 5 and 7 cover 84,880,012 points by scalar orbits, with 254 Fourier checks. The joint tests expand 287,280 terms in 2,520 examples, including 611 whose value changes under truncation. These are finite tests of the local factors, without the real window or the analytic limits.
