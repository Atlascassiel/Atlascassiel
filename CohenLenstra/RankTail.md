# How many thresholds do we need for the trivial group at 3?

I next [extended the search to vectors with a common divisor](RankLift.md). The new estimate uses a smaller asymptotic width and the same bound on the discarded thresholds.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**Keeping only $O(\log\log X)$ thresholds costs $O(X/\log X)$ in the count of fields with trivial 3-Sylow group.** The estimate below bounds everything beyond the last retained comparison. It uses the number of possible cubic roots and the estimate for short classes in [the smaller search](RankWindow.md). It requires no second moment estimate. The remaining task is to evaluate a weighted sum of counts of distinct discriminants.

[Limit to evaluate](#the-limit-to-evaluate) · [Large groups](#fields-with-many-classes-killed-by-three) · [Worked example](#what-the-totals-can-and-cannot-tell-us) · [Lean](RankTail.lean) · [Exact checks](check-rank-tail.py) · [Results](RankTailCheck.json)

This is a written argument for independent review. The coordinates come from Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17). The scope here is one case of the [Cohen–Lenstra question](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

## A sharp bound for the omitted score

Take $D=-d$ negative fundamental with $X\le d<2X$. Let $N_D$ count successful cubic roots as specified in [the integer test](RankWindow.md#the-integer-count). For integer $R\ge1$ put $B=R^3$. Crossing level $j\ge1$ requires at least
$$
 C_j=2B(3^j-1)(3^j-3)+1
$$
roots at the **same** $D$. The one accounts for a strict inequality on integers. We have $C_1=1$ and
$$
 C_{j+1}-C_j=16B\,3^j(3^j-1).
$$
Write $W_{\ge J}(N)=\sum_{j\ge J}2\cdot3^j\mathbf1_{\{N\ge C_j\}}$ for the omitted part when keeping only $j<J$. The full score is $W_D=W_{\ge1}(N_D)$.

For any $J\ge2$, any real $0\le c<C_J$ and any integer $N\ge0$,
$$
 \boxed{\quad (C_J-c) W_{\ge J}(N)\ \le\ 2\cdot3^J\max(N-c,0).\quad}
 \tag{1}
$$
Equality holds at $N=C_J$. Thus the coefficient on the right cannot decrease for arbitrary integer counts. This makes no claim that a particular count occurs for an arithmetic field.

To prove (1), the left side is zero below $C_J$. If $k\ge J$ is the last crossing, the omitted score is $3^J(3^{k-J+1}-1)$. Set $P_k=(3^k-1)(3^k-3)$. For $k\ge2$, $P_k\ge48$ and $P_{k+1}-9P_k=24(3^k-1)$. Hence $C_{k+1}-c\ge4(C_k-c)$. The factor $3^{k-J+1}-1$ grows by at most four per step. At $k=J$ it equals two. Induction gives
$$
 (3^{k-J+1}-1)(C_J-c)\le 2(C_k-c)\le 2(N-c).
$$
This proves (1).

With $c=0$, use $27P_J\ge16\cdot9^J$ for $J\ge2$ and the [bound on all candidate roots](RankWindow.md#how-many-roots-are-tested). In the range of that estimate,
$$
 \sum_D W_{\ge J}(N_D)
 \le \frac{27}{16 R^3 3^J}\sum_D N_D
 \ll \frac{XR^3}{3^J}.
 \tag{2}
$$
All sums over $D$ here and below use the indicated window. We count each successful root once. There is no assumption on how the roots distribute over fields.

## The limit to evaluate

Take $R=\lceil\log X\rceil$ and the least $J\ge2$ with $3^J\ge R^4$. Put
$$
 A_j(X)=\#\{D:N_D\ge C_j\},\qquad
 S(X)=\sum_{1\le j<J}2\cdot3^j A_j(X).
$$
Each $A_j$ counts distinct discriminants. In particular $A_1$ counts fields with any success. Write $T_D=|\mathrm{Cl}(D)[3]|=3^{r_D}$. These are the classes killed by three, so triviality of the 3-Sylow group is equivalent to $T_D=1$.

The [absolute error estimate](RankWindow.md#result-and-open-limit) and (2) show
$$
 \left|\sum_D\max(T_D-3,0)-S(X)\right|\ll X/R.
$$
The identity $T_D+2\mathbf1_{\{T_D=1\}}=3+\max(T_D-3,0)$ now gives
$$
 \boxed{\displaystyle 2\#\{D:T_D=1\}=\frac{3X}{\pi^2}+S(X)+O(X/\log X).}
 \tag{3}
$$
Indeed [Bhargava, Taniguchi and Thorne, Theorem 1.2](https://arxiv.org/pdf/2107.12819#page=1) gives $\sum_D T_D=6X/\pi^2+O(X^{5/6})$ by subtraction. The field count is $3X/\pi^2+O(\sqrt X)$. To see the latter, odd squarefree integers in each of the classes 1 and 3 modulo 4 have density $2/\pi^2$ and error $O(\sqrt X)$ by summing the Möbius function over odd square divisors. The same holds for squarefree integers congruent to 2 modulo 4 by doubling odd squarefree integers. Take $d$ squarefree and 3 modulo 4, or $d=4n$ with $n$ squarefree and 1 or 2 modulo 4. The three contributions have densities $2/\pi^2,1/(2\pi^2),1/(2\pi^2)$.

Consequently the open estimate for this case is exactly
$$
 \boxed{\displaystyle
 \frac{S(X)}{X}\ \longrightarrow\
 \frac{3}{\pi^2}\left(2\prod_{i\ge1}(1-3^{-i})-1\right).}
 \tag{4}
$$
Use [dyadic summation](UnitLines.md#the-comparison) on the indicator in (3) to pass between windows and cumulative counts. This does not require the weights to agree in different windows. The growing cutoff is important. Bound (2) by itself gives no negligible error for fixed $J$.

## Fields with many classes killed by three

The same information gives an independent estimate on the actual high ranks. For all sufficiently large $X$ and $U\ge(2\log X)^4$ I obtain
$$
 \sum_{T_D\ge U} T_D\ll XU^{-1/4},\qquad
 \#\{D:T_D\ge U\}\ll XU^{-5/4}.
 \tag{5}
$$
This is weaker than what would follow from the linear second moment bound stated in [Pagano and collaborators, Part II, Theorem 1.1](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=2). That bound would give $O(X/U)$ in the first estimate directly. Here is a route to (5) without it.

Let $K_D$ count the nonidentity classes killed by three with least ideal norm below $H\sqrt d/R$, for the fixed large $H$ in [the short class estimate](RankWindow.md#the-classes-that-can-cause-errors). Put $z=N_D/R^3$, $T=T_D$ and $K=K_D$. On $T\ge U\ge9$ we have
$$
 4UT\le27z+450000\,UK.
$$
In fact when $100000K\le T-1$, [the comparison for independent pairs](RankWindow.md#charging-the-errors-to-short-classes) gives $(T-1)(T-3)\le4z$. Use $16T^2\le27(T-1)(T-3)$. Otherwise $T\le112500K$ since $T-1\ge8T/9$. Sum and apply $\sum_D K_D\ll X/R$ and $\sum_D N_D\ll XR^6$ to get
$$
 \sum_{T_D\ge U}T_D\ll X\left(\frac{R^3}{U}+\frac1R\right).
 \tag{6}
$$

For clarity, the estimates used for (6) extend from $\log X\le R\le X^{1/12}$ to $\log X\le R\le X^{1/7}$. In [recovery of the first vector](RankWindow.md#ensuring-recovery-from-the-first-vector) replace $R^{3/2}/d^{1/4}\le X^{-1/8}$ by $R^{3/2}/d^{1/4}\le X^{-1/28}$. The norm ceiling still satisfies $R\sqrt d<d/4$. The integers listing large prime divisors still have polynomial size in $X$ and the loss relative to $R^3$ is $O(\log X/(R\log R))$. The annulus estimates depend on $R$ and the shortest length as before. The count of short classes uses only $R\ge1$ for its upper range of ideal norms, and the bound for all roots holds in every sufficiently large box.

Each class has a representative of norm at most $\sqrt{d/3}$ by reduction of positive binary quadratic forms. Indeed its leading coefficient $a$ satisfies $d=4ac-b^2\ge3a^2$ for $|b|\le a\le c$. The number of ideals of norm $n$ is at most the divisor count by prime factorization. Summing to $Y$ gives at most $Y(1+\log Y)$ by counting products. Thus $T_D\ll \sqrt X\log X<X^{4/7}$ for sufficiently large $X$, with the constant absorbed. For nonempty sums take $R=\lfloor U^{1/4}\rfloor$ in (6). It belongs to the extended range and proves (5).

For example $\sum_D T_D^{5/4}\ll X\log X$. Below $(2\log X)^4$ use $T^{5/4}\le 2T\log X$ and the first moment. Each doubling interval above this cutoff costs $O(X)$ by (5). This estimate still leaves (4) open.

## What the totals can and cannot tell us

Take $c=C_{J-1}$ in (1). At each field we may subtract $\min(N_D,c)$ from the available roots. If we know just $S=\sum N_D$ and $m=\#\{D:N_D\ge c\}$ then at least $mc$ roots have already been used. The omitted score is a multiple of $2\cdot3^J$, so
$$
 \sum_D W_{\ge J}(N_D)
 \le 2\cdot3^J\left\lfloor\frac{S-mc}{C_J-c}\right\rfloor.
 \tag{7}
$$
Here $S$ is a root count, distinct from the weighted sum $S(X)$ in (4).

In the [four finite intervals](RankWindow.md#examples-and-checks) at $R=2$, take $J=2$. We have $C_1=1$, $C_2=769$, $S=3696$, $m=43$. The known first term is $6\cdot43=258$. The rest is at most $18\lfloor3653/768\rfloor=72$. Both endpoints are attained among abstract lists with the same information.

| Positive counts | Total roots | Full score |
|---|---:|---:|
| 41 copies of 86 and two of 85 | 3,696 | 258 |
| 1,350, three copies of 769 and 39 ones | 3,696 | 330 |

The actual score is 258. The independently computed excess $\sum_D\max(T_D-3,0)$ is 312. These examples concern the score only. Width 2 lies below the asymptotic range for these intervals.

A tempting rule is to bring as many fields as possible to the next threshold before considering a higher one. It can fail. Still at width 2, take two positive counts and 9,986 roots. Giving both fields at least 769 roots leaves neither able to reach $C_3=9985$. The score is $24+24=48$. The allocation $(9985,1)$ scores $78+6=84$.

For an exact maximum, take the $m>0$ fields that have reached $c$ and $b=S-mc$ remaining roots. Other fields can be set to zero when maximizing given only $m,S$. Let $F(m,b)$ be the greatest omitted score possible with **at most** $b$ additional roots. It is zero if $m=0$ or $b<C_J-c$. Otherwise
$$
 F(m,b)=\max_{\substack{k\ge J\\ C_k-c\le b}}
 \left(3^{k+1}-3^J+F(m-1,b-C_k+c)\right).
$$
Indeed some field must reach a new level at an optimum. Choose its last crossing $k$ and set its count equal to $C_k$. This preserves its score and can only increase the budget available to other fields. Conversely every choice on the right can be realized. Unused roots can always be added to one field without decreasing the score. If $b\le m(C_J-c)$ then (7) is attained by buying first crossings alone.

## Checks and limits

Run `python -I -B check-rank-tail.py` with [the pinned input](RankWindowCheck.json) beside the script. The [report](RankTailCheck.json) checks 20,358 inequalities at and around thresholds, 522 equality cases and 732 large-field inequalities. It compares the recurrence with exhaustive lists of crossings in 2,226 small budget tests. These are checks of the calculation. They do not sample the limiting distribution.

[Twelve Lean results](RankTail.lean) cover the conversion from strict comparisons, the growth and sharp bound for any finite number of terms, equality for one term, the sum and its bound in terms of roots, and the deductions for individual and aggregated large fields from the comparison hypothesis. They use Lean 4.33.1 with formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The geometric and analytic estimates, their extension in $R$, the recurrence proof and the limit comparison are written arguments. Evaluating (4) would resolve only the trivial target at 3.