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

PARI enumerated the negative and positive cubic fields and independently computed the two quadratic class groups in all 30,392 imaginary fields up to discriminant 100,000. In the 3-ramified family it found 2,074 jumps and the signed lower bound 652. The unramified family gave 6,317 and 1,479. The equality and inequality in (1) held in all 36 cells formed by the two half-intervals, the two statuses at 3, and the three statuses at 5 and 7. All 36 finite lower bounds were positive. The pinned Lean checks cover the finite identity, its inequality, the equality of local sign masses, positivity and the finite classification bound below. The analytic deduction uses the published counting theorem. The large-$X$ bounds are written proofs. [PARI computation](check-scholz-rank-jumps.gp) · [Lean source](ScholzJumpCounts.lean)

A jump forces at least one independent order-three class. It does not specify how many additional independent classes occur or which lift to order nine. These are the two arithmetic quantities in the [rank-slice reduction](RankSliceMoments.md). For an individual group, the [finite quotient formula](PowerSubgroupMoments.md) identifies the signed combination still to estimate.

## Opposite answers with the same small-prime data

Fix $0<\delta<1/4$. Let $Q$ be any squarefree integer coprime to 6 with $Q\le X^{1/4-\delta}$. In $(X,2X]$ one can form at least

$$\big[(2^{5/6}-1)(c_0+c_1)-o_\delta(1)\big]X^{5/6} \tag{4}$$

**disjoint pairs of actual fields** with the same split, inert, or ramified status at every prime dividing $6Q$. The first field of each pair has trivial 3-Sylow group. The second has a rank jump and hence a nontrivial 3-Sylow group. The error is uniform in $Q$. In particular, one may take every rational prime up to $(1/4-\delta)\log X$, with a slight adjustment of the margin as above. Any rule using only these prime statuses must give the wrong answer to the question “is the 3-Sylow group trivial?” on at least one field per pair. The rule can even be chosen after seeing the data at that cutoff.

Here are the details that permit summing over **all** ramification patterns. Include the prime 2 in the local pattern. Twisting a quadratic discriminant by $-3$ preserves its ramification there, since $\mathbf Q_2(\sqrt{-3})$ is unramified quadratic. On unramified fields it interchanges the two signs. The local cubic masses for the two signs agree by the same polynomial identity used above. At 3 refine the unramified family into its split and inert halves. They correspond to the two ramified quadratic local fields on the real side. Each gets half the ramified main and secondary coefficients, by Table 1 and the individual-completion formula following it. Thus the three possible imaginary statuses at 3 have relative main masses $d_i=3/8,3/8,1/4$ and secondary differences $c_i'=c_0/2,c_0/2,c_1$, respectively. [Local completions and their masses](https://arxiv.org/pdf/2107.12819)

Write $\tau$ for a choice of the three statuses at the primes dividing $2Q$. Its main factor $g_\tau$ is the product of $1/(q+1)$ for ramification and $q/[2(q+1)]$ for either sign. Put $w_\tau=\prod w_q$, using the local factors above also at 2. Both products sum to one over the patterns. Equation (3) bounds the number $J_{i,\tau}$ of jump fields below by

$$ (2^{5/6}-1)c_i'w_\tau X^{5/6}
     -O_\epsilon(Q^{2/3}X^{2/3+\epsilon}). \tag{5}$$

For the other side of each pair, a nontrivial 3-group contributes at least one negative cubic field. Thus the number with trivial 3-group is at least $N_{i,\tau}-M_{i,\tau}$, where $N$ counts all fields and $M$ counts the negative cubics in the cell and interval. The quadratic count is $6a\,d_i g_\tau X+O(Q\sqrt X)$. To check the error, write a fundamental discriminant as the appropriate odd squarefree discriminant or four times a squarefree radicand. Apply the squarefree Möbius sieve to each required residue set modulo $24Q$ (a fixed extra power of two can handle the even classes). Each square divisor up to $\sqrt{2X}$ costs at most $O(Q)$ in rounding the residue counts. The tail of the main sum costs $O(\sqrt X)$, since the density of allowed residues for each squarefree multiplier is at most one. The local main factors follow from the squarefree density at each prime, with the fixed classes at two checked modulo eight for odd discriminants. The negative cubic main term is $3a\,d_i g_\tau X$. Its secondary contribution to $N-M$ is positive.

For each $q$, the ratio of a quadratic main factor to the matching secondary factor is bounded below by an absolute positive constant, including for ramification. It follows that $g_\tau/w_\tau\ge \exp(-O(\omega(2Q)))=X^{-o(1)}$ uniformly in this range. For all sufficiently large $X$ the positive main term $3a\,d_i g_\tau X$ alone exceeds $(2^{5/6}-1)c_i'w_\tau X^{5/6}$. Hence (5) is also a lower bound for the trivial count with an additional $O(Q\sqrt X)$ error. Take the minimum of these two actual counts in each cell and pair that many fields. Summing costs at most $O_\epsilon(3^{\omega(Q)}[Q^{2/3}X^{2/3+\epsilon}+Q\sqrt X])=o_\delta(X^{5/6})$. The main contributions sum to (4). This summation works even in cells for which the individual error exceeds the main term. [Finite minimum-error proof](ScholzJumpCounts.lean)

Through 100,000, PARI found opposite answers in every one of the 162 cells obtained from the two half-intervals and the statuses at 2, 3, 5 and 7. The counts give 4,109 disjoint pairs in the first half and 4,280 in the second. In one upper-half pair all four primes split. The field of discriminant $-50111$ has class number 359 and trivial 3-part. The field of discriminant $-50039$ has class number 318 and 3-part $C_3$. These class numbers also agree with an independent reduced-form count. [Pair enumeration](check-scholz-rank-jumps.gp) · [Class-number census](check-sylow-drift.py)

The obstruction concerns predicting individual fields from prime splitting. The original statement asks for a limiting frequency, which can hold even when many pairs are indistinguishable by these data.

Syxtek (GitHub **Atlascassiel**), with Codex. The reflection inequality is due to Arnold Scholz, the cubic correspondence to Helmut Hasse, and the analytic inputs to Manjul Bhargava, Takashi Taniguchi and Frank Thorne. Karim Belabas's earlier weighted reflection law uses the real discriminant cutoff. Belabas credits Dongho Byeon in the [corrigendum](https://doi.org/10.1112/S0010437X04000430).
