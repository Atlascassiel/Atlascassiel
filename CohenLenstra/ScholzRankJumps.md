# Counting distinct quadratic fields whose 3-rank exceeds the mirror rank

For every sufficiently large $X$, at least a positive constant times $X^{5/6}$ different imaginary quadratic fields of absolute discriminant between $X$ and $2X$ have 3-rank one larger than their real quadratic mirror. This holds separately when 3 ramifies and when it is unramified. One may also prescribe that every prime $5\le q\le(1/4-\delta)\log X$ split or remain inert, with an independent choice at each prime. Each such pattern still occurs in $X^{5/6-o(1)}$ or more rank-jump fields for fixed $0<\delta<1/4$. Every field counted has a nontrivial 3-Sylow group. The estimate gives no fixed positive limiting fraction or individual group type. [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier reflection weights and discriminant normalization](ReflectionWeights.md)

## An identity with one count per field

For a negative fundamental discriminant $D$, put $D^*=-3D$ if $3\nmid D$ and $D^*=-D/3$ otherwise. Let $T$ and $U$ be the orders of the subgroups killed by 3 in the ideal class groups of $D$ and $D^*$. Use $U=1$ for the single exception $D=-3$. By Scholz reflection $T=U$ or $T=3U$. Call the latter a **jump**. By Hasse's correspondence the numbers of cubic fields with these fundamental discriminants are $m=(T-1)/2$ and $n=(U-1)/2$. [Scholz reflection and Hasse's correspondence](https://www.math.u-bordeaux.fr/~kbelabas/research/mean3-99.pdf)

On a jump, $m-3n=1$. On an equal-rank pair, $m-3n=-2n$. Summing over any chosen set of fields gives

$$J=M-3P+2\sum_{\mathrm{equal}}n\ \ge\ M-3P, \tag{1}$$

where $J$ is the **number of distinct jump fields**, $M=\sum m$ and $P=\sum n$. Thus a signed difference of two cubic-field counts is a lower bound for a count with no multiplicities. Through $|D|\le100{,}000$ we get $M=12{,}142$, $P=3{,}337$, and the bound is 2,131. The equal-rank fields contribute 3,130 mirror cubics. Equation (1) recovers all 8,391 jumps. Among them 8,184 have imaginary rank one. This last figure is a finite measurement. [Lean proof of (1)](ScholzJumpCounts.lean) · [Independent cubic and quadratic counts](check-scholz-rank-jumps.gp)

## The lower bound has a positive secondary term in each family

Let $a=1/(2\pi^2)$ and let $b>0$ be the absolute value of the secondary coefficient for the **positive** fundamental cubic discriminants. In the notation of Bhargava, Taniguchi and Thorne,

$$b=\frac{-4\zeta(1/3)}{5\Gamma(2/3)^3}
       \prod_{\ell\ {\rm prime}}\left(1-\frac{\ell^{1/3}+1}{\ell(\ell+1)}\right).$$

The leading coefficients for positive and negative cubics are $a,3a$. Their secondary coefficients are $-b,-\sqrt3\,b$. Put $t=3^{-1/3}$, $U_3=(1+t)(1+t^2)$ and $R_3=(1+t)^2/3$. These are the relative local secondary masses for unramified and partially ramified cubics at 3. Totally ramified cubic algebras are excluded at every prime because the cubic discriminants are fundamental. The unramified and ramified main-term fractions at 3 are $3/4$ and $1/4$. [Bhargava, Taniguchi and Thorne, Theorems 1.2–1.3 and Table 1](https://arxiv.org/pdf/2107.12819)

When $3\nmid D$, its mirror is ramified at 3 with cutoff $3X$. When $3\mid D$, its mirror is unramified with cutoff $X/3$. Each map is a bijection onto the indicated positive discriminants, up to the single exception. In the first family the main terms of $M$ and $3P$ are both $9aX/4$. In the second they are both $3aX/4$. Writing $c_0$ for the unramified and $c_1$ for the ramified **imaginary** family, this leaves

$$\begin{aligned}
 c_0&=b\,\frac{3^{11/6}R_3-\sqrt3\,U_3}{R_3+U_3}
       =0.81427900\ldots\,b,\\
 c_1&=b\,\frac{3^{1/6}U_3-\sqrt3\,R_3}{R_3+U_3}
       =0.39146451\ldots\,b.
\end{aligned}$$

Both are positive because $\sqrt[3]3<U_3/R_3<3\sqrt[3]3$. For the lower inequality, $U_3/R_3=3(1+t^2)/(1+t)>3/2>\sqrt[3]3$. For the upper inequality use $0<t^2<t$, giving $U_3/R_3<3$. Therefore in either family $M(X)-3P(X)=c_iX^{5/6}+O_\epsilon(X^{2/3+\epsilon})$. Apply (1) **to the dyadic interval itself** to get

$$\liminf_{X\to\infty}\frac{J_i(X,2X)}{X^{5/6}}
     \ \ge\ (2^{5/6}-1)c_i>0. \tag{2}$$

This improves the exponent $13/18-\epsilon$ obtained in the earlier note by applying Cauchy–Schwarz to a weighted count. The symmetry and analytic counting theorem come from the cited authors. The passage to (2) uses the lower bound in (1). [Earlier weighted estimate](ReflectionWeights.md) · [Lean verification of both signs](ScholzJumpCounts.lean)

## Prescribed splitting and ramification away from 3

Let $Q$ be squarefree with every prime divisor $q\ge5$. At each $q\mid Q$ prescribe split, inert, or ramified for the imaginary quadratic field. Let $Q_R$ be the product of the primes prescribed to ramify. At $q\ne3$, the mirror has the same ramification; its unramified quadratic character is multiplied by $({-3}/q)$, so the two signs may be interchanged.

For $s=q^{-1/3}$ put $U_q=(1+s)(1+s^2)$ and $R_q=(1+s)^2/q$. The secondary mass of a split quadratic resolvent is the sum for cubic splitting types $(111)$ and $(3)$. It equals the mass for type $(21)$, the inert quadratic resolvent:

$$ (1+s)^3/6+(1+s^3)/3=(1+s)(1+s^2)/2.$$

The same equality holds for the main masses, since $1/6+1/3=1/2$. The ramified specification is the full partially ramified cubic row $(1^2 1)$. Consequently each prescription has the **same relative main and secondary factors on the two sides separately**: the mirror and imaginary main factors agree with each other, and their secondary factors agree with each other. The secondary factor is

$$w_q=
\begin{cases}
 U_q/[2(U_q+R_q)]&\text{for either unramified sign},\\
 R_q/(U_q+R_q)&\text{for ramification}.
\end{cases}$$

Theorem 1.3 gives error factor at most $Q^{2/3}$, up to the fixed factor at 3, since every local condition is a union of cubic splitting types. Therefore, uniformly over all patterns, the signed lower bound on $(X,2X]$ is

$$(2^{5/6}-1)c_i X^{5/6}\prod_{q\mid Q}w_q
   +O_\epsilon(Q^{2/3}X^{2/3+\epsilon}). \tag{3}$$

For some absolute $0<c<1$ we have $\prod w_q\ge c^{\omega(Q)}/Q_R$, where $\omega(Q)$ is the number of prime divisors. This follows directly from $0<s<1$, $U_q\in[1,4]$ and $R_q\in[1/q,4/q]$. Since $Q\ge\omega(Q)!$, the loss $c^{-\omega(Q)}$ is $O_\epsilon(Q^\epsilon)$. For any fixed $\delta>0$, the error in (3) is smaller than the main contribution by a power of $X$ if $Q^{2/3}Q_R\le X^{1/6-\delta}$. In particular, for unramified signs any $Q\le X^{1/4-\delta}$ works. For signs at all primes $5\le q\le(1/4-\delta)\log X$, the prime number theorem gives $\log Q=(1/4-\delta+o(1))\log X$; use a slightly smaller positive margin in the preceding bound. This proves the stated $X^{5/6-o(1)}$ lower bound for each individual pattern. [Uniform error factors, equation (7) and Table 1](https://arxiv.org/pdf/2107.12819)

## Checks and the remaining gap

PARI enumerated the negative and positive cubic fields and independently computed the two quadratic class groups in all 30,392 imaginary fields up to discriminant 100,000. In the 3-ramified family it found 2,074 jumps and the signed lower bound 652. The unramified family gave 6,317 and 1,479. The equality and inequality in (1) held in all 36 cells formed by the two half-intervals, the two statuses at 3, and the three statuses at 5 and 7. All 36 finite lower bounds were positive. Four declarations pass the pinned Lean kernel, covering the finite identity, its inequality, the equality of local sign masses and positivity. The analytic deduction uses the published counting theorem; the large-$X$ bounds are written proofs. [PARI computation](check-scholz-rank-jumps.gp) · [Lean source](ScholzJumpCounts.lean)

A jump forces at least one independent order-three class. It does not specify how many additional independent classes occur or which lift to order nine. These are the two arithmetic quantities in the [rank-slice reduction](RankSliceMoments.md). For an individual group, the [finite quotient formula](PowerSubgroupMoments.md) identifies the signed combination still to estimate.

Syxtek (GitHub **Atlascassiel**), with Codex. The reflection inequality is due to Arnold Scholz, the cubic correspondence to Helmut Hasse, and the analytic inputs to Manjul Bhargava, Takashi Taniguchi and Frank Thorne. Karim Belabas and Dongho Byeon studied related reflection weights with the real discriminant cutoff.
