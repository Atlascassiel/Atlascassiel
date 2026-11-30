# A change in frequency between two actual discriminant samples

For every sufficiently large $X$, some **nontrivial full 3-Sylow group** becomes more frequent when the absolute discriminant cutoff increases from $X$ to $2X$. For every $\epsilon>0$ its frequency increases by at least $c_\epsilon X^{-25/54-\epsilon}$. The group can depend on $X$. I obtained the same signed lower bound, with a constant depending on $\ell$, when comparing fields in which a fixed odd prime $\ell$ ramifies with fields in which it is unramified. In both statements the comparison uses two observed field distributions. The Cohen–Lenstra conjecture remains open and is compatible with these changes. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

For example, there are 18,238 fields through 60,000 and 36,474 through 120,000. The frequency of the group $C_3$ increases by $595031/166303203$, about **0.35780 percentage points**. At the larger cutoff the frequency of $C_{27}$ is **0.88228 percentage points** higher in fields unramified at 3 than in fields ramified at 3. These are examples of a signed change. The general argument does not prescribe which group witnesses it. [Runnable census](check-sylow-drift.py) · [PARI group certificates](check-sylow-drift.gp)

## The signed term that drives both comparisons

Write $T(D)=|\mathrm{Cl}(\mathbf Q(\sqrt D))[3]|=3^{r(D)}$ for negative fundamental discriminants $D$. This counts the classes killed by cubing. Let $M(X)$ be its mean through $X$. Bhargava, Taniguchi and Thorne prove a secondary term which gives $M(X)=2-bX^{-1/6}+O_\eta(X^{-1/3+\eta})$ with $b>0$. Consequently
$$
 M(2X)-M(X)=b(1-2^{-1/6})X^{-1/6}+O_\eta(X^{-1/3+\eta}).
$$
The sign is positive for every sufficiently large cutoff. I use their strict cutoff at $X+1$ for integer $X$. The change from $X$ to $X+1$ in the main terms fits inside the error. [Bhargava, Taniguchi and Thorne, Theorem 1.2](https://arxiv.org/pdf/2107.12819) · [Value of $b$](SecondaryRankDeficit.md)

For the local comparison put $t=\ell^{-1/3}$ and $D_\ell=1+t^2+t^3(1+t)$. The conditional means in the ramified and unramified samples have respective secondary deficits $b_R X^{-1/6}$ and $b_U X^{-1/6}$, with errors $O_{\ell,\eta}(X^{-1/3+\eta})$, where
$$
 b_R=b\frac{(1+t^3)(1+t)}{D_\ell},\qquad
 b_U=b\frac{(1+t^3)(1+t^2)}{D_\ell}.
$$
In particular $M_U(X)-M_R(X)\sim b(1+t^3)t(1-t)X^{-1/6}/D_\ell>0$. The proportions of the two samples among all fields tend to $t^3/(1+t^3)$ and $1/(1+t^3)$. [Local constants, Table 1 and Proposition 4.2](https://arxiv.org/pdf/2107.12819)

Here is the local calculation. Hasse's correspondence gives $(T(D)-1)/2$ cubic fields of discriminant $D$. For fundamental cubic discriminants take the local specification that excludes total ramification at every prime. At $\ell$, the base is split for types $(111),(3)$ and inert for $(21)$. The secondary weights of the first two types add to the weight of $(21)$ because $(1+t)^3/6+(1+t^3)/3=(1+t)(1+t^2)/2$. Thus splitting and inertia in an unramified quadratic base have the **same** secondary coefficient. After the common factor in Table 1 is removed, the unramified weight is $(1+t)(1+t^2)$ and the ramified weight is $t^3(1+t)^2$. Divide each by their sum to get its share of the global secondary term. Then divide by the proportion of quadratic fields in its sample. The leading cubic masses match the quadratic proportions, so the conditional means both tend to two. [Cubic local-specification theorem and table](https://arxiv.org/pdf/2107.12819) · [Finite algebra in Lean](LocalRankDrift.lean)

## From a change in the mean to a change in one group

A growing mean can be caused by rare fields with many classes killed by cubing. I bounded their combined contribution before selecting a group. Heath-Brown and Pierce show that the number of squarefree radicands $Y\le d<2Y$ with $T(-d)>H$ is
$$
 \ll_\eta Y^\eta\big(Y^{1/2}+Y^{7/2}H^{-10}\big)
$$
in their stated range. Here $T(-d)$ means the torsion size of $\mathbf Q(\sqrt{-d})$. Chan and Koymans give the pointwise bound $T(-d)\ll_\eta d^{\kappa+\eta}$ with $\kappa<0.32$. The strict improvement $\kappa<1/3$ keeps the first term of the count below the secondary scale. [Heath-Brown and Pierce, Proposition 6.1](https://arxiv.org/pdf/1409.3177) · [Chan and Koymans, Theorem 1.1](https://arxiv.org/pdf/2505.00611)

Partition the radicands and torsion sizes into dyadic intervals. Multiplying each count by the upper end of its torsion interval and summing gives, for $U\ge1$,
$$
 \sum_{\substack{|D|\le 2X\\T(D)>U}} T(D)
 \ll_\eta X^{1/2+\kappa+\eta}+X^{7/2+\eta}U^{-9}.
$$
The first geometric sum ends at $O_\eta(X^{\kappa+\eta})$ and the second starts at $U$. Subfamilies satisfy the same upper bound because all terms are positive. Passing from fundamental discriminants to positive squarefree radicands loses no fields, and $d\le |D|$. Take $U=X^{8/27+\delta}$ for a small fixed $\delta>0$. The second exponent before the $\eta$ loss is $7/2-9(8/27+\delta)=5/6-9\delta$. Both terms are $o(X^{5/6})$ if $\eta$ is sufficiently small. All the samples in the two initial comparisons have size comparable to $X$.

Let $P_\mathrm{early},P_\mathrm{late}$ denote the first and second law in the chosen comparison. On the groups with $3^r\le U$ the signed sum
$$
 \sum_G(3^{r(G)}-1)(P_\mathrm{late}(G)-P_\mathrm{early}(G))
$$
is still at least $cX^{-1/6}$. The contribution of the trivial group is zero. Only $e^{O(\sqrt{\log X})}$ distinct groups can occur. Indeed, a field's class number is $O(X)$ even by the elementary count of reduced binary quadratic forms. Each has $a\le\sqrt{2X/3}$, $|b|\le a$, and $a,b,D$ determine $c$. Hence the exponent of 3 in the group order is $O(\log X)$. Group types of any given order correspond to integer partitions. The number of partitions of all integers through $m$ is at most $e^{O(\sqrt m)}$, by bounding their Euler product at $e^{-1/\sqrt m}$.

The sum of the coefficients over the retained group types is at most $Ue^{O(\sqrt{\log X})}$. At least one type therefore has a positive gain of order $X^{-1/6-8/27-\epsilon}=X^{-25/54-\epsilon}$, choosing $\delta$ sufficiently small relative to $\epsilon$. The same reasoning on the rank probabilities gives one positive rank with this gain. Its size satisfies $3^r\le U$. This argument gives a signed finite-cutoff constraint without assuming the existence of a limiting frequency. [Finite weighted witness in Lean](LocalRankDrift.lean)

## Consecutive shorter intervals

There is also a signed increase between the adjacent samples $I_1=(X,X+H]$ and $I_2=(X+H,X+2H]$. Fix $0<\epsilon<1/12$ and take integers $X^{11/12+\epsilon}\le H\le X$. For all sufficiently large $X$, some nontrivial group's frequency is greater in $I_2$ by at least
$$
 c_\epsilon H X^{-7/6-\kappa-\epsilon}.
$$
To see the sign, let $f(x)=x^{5/6}$. Each interval contains $(3/\pi^2)H+O(\sqrt X)$ quadratic fields. Subtract the two mean deficits. Their principal difference is $b(2f(X+H)-f(X)-f(X+2H))/H$. Integrating $-f''(x)$ twice shows that this positive quantity is comparable to $HX^{-7/6}$. The error is $O_\eta(X^{2/3+\eta}/H)$, including the error from the sample denominators. It is smaller than the principal difference throughout the stated range when $\eta<2\epsilon$. The pointwise torsion bound and the same count of group types now give the claim. The doubling comparison uses the additional tail estimate to obtain its exponent $25/54$.

## Reproduction and credit

Run `python check-sylow-drift.py --gp gp --bound 120000` with PARI/GP installed. The script enumerates all 36,474 fundamental discriminants, verifies each class number by independently counting reduced primitive forms, and certifies the class group in PARI whenever its order alone leaves the 3-Sylow type ambiguous. It compares two pairs of cumulative cutoffs, two adjacent intervals and ramification at five primes. The last two intervals have sizes 9,113 and 9,123. The frequency of rank two increases there by $272780/83137899$, about 0.32810 percentage points. The asymptotic results use the written arguments above. I derived the comparisons and wrote the checks as Syxtek, GitHub handle Atlascassiel, working with Codex. [Exact computation](check-sylow-drift.py) · [Certifying the group decompositions](check-sylow-drift.gp)
