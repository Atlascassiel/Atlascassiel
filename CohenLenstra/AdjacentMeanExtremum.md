# Which adjacent rank count must miss its prediction?

At discriminant cutoff 30,000, the known mean 3-torsion in the 9,125 imaginary quadratic fields already forces the rank-zero to rank-one comparison to miss by at least **9.2 percentage points**. At the much larger published cutoff $2^{40}$, the mean alone forces at least **0.134935 percentage points** of signed error in one of the first two comparisons. I found the exact smallest error compatible with each mean and a probability law attaining it. The actual errors are larger. These are the same comparisons that enter the proposed first-rank reduction. [First-rank reduction](AdjacentRankBalances.md) · [Mosunov and Jacobson, Table 9](https://arxiv.org/pdf/1502.07953)

For an odd prime $p$, put $a_r=p/(p^{r+1}-1)^2$. Write $P_r$ for the frequency of fields whose class group has $p$-rank $r$. A positive error $a_rP_r-P_{r+1}$ means that rank $r+1$ occurs less often than the preceding rank predicts. The Cohen–Lenstra rank model $w$ satisfies $w_{r+1}=a_rw_r$ and $\sum p^rw_r=2$. Here I use only the observed mean $m=\sum p^rP_r$. [Rank law and its mean](RankWeightNormalization.lean)

| Discriminant cutoff | Observed mean $m$ | Smallest possible largest signed error | Largest observed signed error | Ranks that must contain a witness |
| --- | ---: | ---: | ---: | --- |
| 30,000 | $219/125$ | 9.20000 percentage points | 12.41918 percentage points | $0\to1$ |
| $2^{40}$ | $331966926211/167105729335$ | 0.134935 percentage points | 0.537829 percentage points | $0\to1$ or $1\to2$ |

The first attaining law is particularly simple. Give rank zero probability $78/125$, rank one probability $47/125$ and all higher ranks probability zero. Its mean is $219/125$. Its first discrepancy is $(3/4)(78/125)-47/125=23/250$. Every later discrepancy is smaller. For the larger sample the optimal error in probability units is exactly $214661401107/159084654326920$. [Exact computation of both laws](check-adjacent-extremum.py)

## The law that minimizes the error

Fix a cap $d>0$ on the signed errors. Start with $x_0=c$ and set
$$
x_{r+1}=\max(0,a_rx_r-d).
$$
Choose $c$ so that $\sum_rx_r=1$. Such a choice is unique. For $0\le c\le1$ the terms are bounded above by $\prod_{i<r}a_i$, which tends to zero. With $d>0$ the recurrence therefore stops at zero after finitely many terms, uniformly in $c$. The sum is continuous, strictly increasing in $c$, and takes values from zero to at least one.

This law puts at least as much probability on each initial segment as any law $P$ satisfying the same cap. If $P_0>c$, the recurrence forces $P_r\ge x_r$ at every rank. The sum would exceed one. When $P_0\le c$, a difference $P_r-x_r$ can cross from negative to nonnegative only once. Once $P_r\ge x_r$, the cap implies $P_{r+1}\ge x_{r+1}$. Equal total mass now gives the asserted ordering of the partial sums. The mean of $p^r$ is therefore smallest for $x$. Equality of means forces equality of laws since $p^r$ strictly increases.

As $d$ increases from zero to $a_0$, the minimal mean decreases continuously from two to one. At zero the normalized law is $w$. Continuity there follows by domination by $p^r\prod_{i<r}a_i$, a summable sequence, and uniqueness of normalization. For $0<d<a_0$ the first two ranks have positive mass. Increasing $d$ decreases the unnormalized total at its old value of $c$ and hence increases the new $x_0$. The ordering just proved then makes the decrease of the mean strict. Thus each $1<m<2$ determines a unique cap. Every error of the attaining law is between zero and $d$, so the optimum is **the same** if one caps absolute errors. At $m=1$ rank zero has all the mass and the cap is $a_0$.

Let $R$ be the final rank with $x_R>0$. For $1<m<2$, $R\ge1$. The comparison proof needs the inequalities $a_rP_r-P_{r+1}\le d$ only for $r<R$. Beyond the support, $P_r\ge x_r=0$ automatically. If all $R$ errors were strictly below $d$, equality of means would force $P=x$, whose first $R$ errors equal $d$. This proves the stated finite list of places where a witness must occur.

## A rational certificate

On a proposed support $0,\ldots,R$ set $u_0=1$, $v_0=0$, $u_{r+1}=a_ru_r$, and $v_{r+1}=1+a_rv_r$. Then $x_r=u_rc-v_rd$. Normalization and the prescribed mean are two linear equations for $c,d$. Check $x_R>0$ and $a_Rx_R\le d$. Positivity at all earlier ranks follows from the recurrence. These computations use rational numbers when $m$ is rational.

There is an independent bound for each candidate $R\ge1$. Let $\mu_R=(\sum_{r=0}^Rp^ru_r)/(\sum_{r=0}^Ru_r)$. Set $B_{R-1}=p^R-\mu_R$ and $B_{j-1}=p^j-\mu_R+a_jB_j$ for $j=R-1,\ldots,1$. Then $a_0B_0=\mu_R-1$. Each $B_j$ is positive. Indeed $u_{j+1}B_j=\sum_{k>j}^R(p^k-\mu_R)u_k$, and the upper part has greater mean than the whole distribution. Fold the observed tail of $P$ into rank $R$ to give $y$. Telescoping gives
$$
\mu_R-m\ \le\ \mu_R-\sum_{j=0}^R p^jy_j
=\sum_{j=0}^{R-1}B_j(a_jy_j-y_{j+1})
\ \le\ \left(\sum_{j=0}^{R-1}B_j\right)
     \max_{0\le j<R}(a_jP_j-P_{j+1}).
$$
The observed tail only enlarges $y_R$. For the attaining law all three quantities agree. The script constructs the law by forward recursion, computes the bound by backward recursion and checks both on four primes and on independent rational probability distributions. [Finite identity in Lean](AdjacentMeanCertificate.lean) · [Rational checks](check-adjacent-extremum.py)

## Consequence for actual fields

For any fixed odd $p$ put $\Delta=2-m>0$ and $L=\log_p(1/\Delta)$. The optimal cap has size, up to two positive constants depending only on $p$,
$$
\Delta\exp\big(-\sqrt{(\log p)\log(1/\Delta)}\big).
$$
For the lower bound in the certificate take $R=\lceil\sqrt L\rceil+2$. Since $u_r$ is between two fixed positive multiples of $p^{-r^2}$, $2-\mu_R=O(p^{-R(R+1)})=o(\Delta)$. The explicit tail sum for $B_j$ is at most $C_p p^{j+1}$. To see this, bound it by $\sum_{k>j}p^ku_k/u_{j+1}$. After its first term each successive ratio is at most $p a_1=p^2/(p^2-1)^2<1$. Thus $\sum B_j\ll_p p^R$. For the upper bound, transfer $\Delta/(p^r-1)$ of model mass from rank $r=\lfloor\sqrt L\rfloor-1$ to zero. There is enough mass for sufficiently large $L$, and every adjacent error changes by at most $(1+a_0)\Delta/(p^r-1)$.

At $p=3$, Bhargava, Taniguchi and Thorne give $\Delta_X\sim bX^{-1/6}$ with $b>0$ for the exact imaginary quadratic sample. Consequently for every sufficiently large $X$, one of the first $\lceil\sqrt{\log_3(1/\Delta_X)}\rceil+2$ adjacent comparisons has a **positive** error at least $cX^{-1/6}\exp(-\sqrt{(\log3)\log X/6})$. Its index can change with $X$. This result permits every fixed comparison to tend to zero, which is the arithmetic limit still needed in R3.H1. I derived the extremal law and wrote the checks as Syxtek (Atlascassiel), working with Codex. [Arithmetic mean, Theorem 1.2](https://arxiv.org/pdf/2107.12819) · [Discriminant normalization](SecondaryRankDeficit.md)
