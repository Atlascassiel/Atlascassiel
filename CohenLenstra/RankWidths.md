# Choosing a search width separately for each field

I next [held the width fixed and bounded the error from counting by remainders](FixedWidth.md). The rank-three example there tests the second threshold.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**Increasing the width can lose a detection. Combining widths can recover it.** At discriminant $-27156$, the [expanded search](RankLift.md#the-expanded-test) gives 24, 0 and 176 successes at widths 2, 3 and 4. I show below that for sufficiently large widths we can take the best score separately for every field, with a bound on the total error that does not grow with the number of widths tried.

In a finite check, widths 3 and 4 together detected all 52 rank-two fields in the initial sample. I then used the same pair in the next interval. It detected all 91 rank-two fields there. **The samples had no higher ranks.** The experiment verifies the first threshold in these fields. It neither verifies the asymptotic estimate nor determines the limiting distribution.

[Uniform estimate](#one-error-bound-for-all-widths) · [Unions of detections](#counting-distinct-discriminants) · [Finite checks](#what-the-two-intervals-show) · [Lean](RankWidths.lean) · [Program](check-rank-widths.py) · [Counts by field](RankWidthsCheck.json)

The written estimates are for independent review. I use [the lifted congruence argument](RankLift.md) based on coordinates of Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17).

## One error bound for all widths

Let $D=-d$ run over negative fundamental discriminants with $X\le d<2X$. Write $T_D=|\mathrm{Cl}(D)[3]|=3^{r_D}$ and $E_D=\max(T_D-3,0)$. The 3-rank $r_D$ is the dimension over $\mathbb F_3$ of the group killed by three. For each integer $R$ let $N_D(R)$ count the successful labels in the [expanded test](RankLift.md#the-expanded-test). The score is
$$
 W_D(R)=\sum_{j\ge1}2\cdot3^j\mathbf1_{\{N_D(R)>2R^3P_j\}},\qquad
 P_j=(3^j-1)(3^j-3).
$$

Fix an integer $R_0$ with $10^8\log\log X\le R_0\le X^{1/7}$, with $X$ sufficiently large. Use all integer widths $R_0\le R\le X^{1/7}$. I get
$$
 \boxed{\displaystyle
 \sum_D\max_R |W_D(R)-E_D|\ll X/R_0 .}
 \tag{1}
$$
The maximum is **inside** the sum. A separate estimate for each $R$ would lose a factor when summed over many choices. This is an error estimate. The computational work still depends on how many widths we search.

### Proof

Use a single count $K_D^*$ of nonidentity classes killed by three. Include a class if it meets either condition below, counting it once.

* Its least ideal norm is below $H_0\sqrt d/R_0$, for the same fixed $H_0$ as in [the estimate at one width](RankLift.md#why-the-width-can-shrink).
* At any allowed width $R$ it contains a primitive ideal of norm $Y$ in the search interval with cube generator $(t+q\sqrt D)/2$ such that $\omega(Y)+\omega(q)>\delta R$, where $\delta=10^{-7}$ and $\omega$ counts distinct prime factors.

The first condition includes all short classes from every width because their norm cutoff decreases with $R$. It costs $O(X/R_0)$ by [counting short classes](RankWindow.md#the-classes-that-can-cause-errors). For the second use the prime-divisor estimate **before** simplifying it at each width. The total over all fields and all widths is at most
$$
 \ll X(\log X)^4\sum_{R\ge R_0} R\,2^{-\delta R}
 \ll X(\log X)^4 R_0\,2^{-\delta R_0}
 \ll X/R_0 .
$$
The middle estimate sums a geometric series and its first moment. For the last estimate $R_0^2 2^{-\delta R_0}$ decreases in the stated range for large $X$, and $10^8\delta\log2>6$. Hence $\sum_D K_D^*\ll X/R_0$.

At each width the number $K_D(R)$ used in the [error argument](RankWindow.md#charging-the-errors-to-short-classes) with the [expanded exclusions](RankLift.md#why-the-width-can-shrink) is at most $K_D^*$. Thus
$$
 |W_D(R)-E_D|\le 5400000 K_D^*
$$
for every $R$ simultaneously. Taking the maximum and summing proves (1). The absolute constants can be large. The proof permits a different reduced basis at each label and width.

### Truncation after choosing a width

Let $U=R_0^4$ and stop before any level $J$ with $3^J\ge U$. The stopping level can also depend on the field and width. The truncated score is $\min(W_D(R),3^J-3)$, since crossings form an initial segment. For any $c\ge U-3$,
$$
 |\min(W_D(R),c)-E_D|\le 5400000 K_D^*+\max(T_D-U,0).
$$
To see this, the upper error can only decrease on clipping. For the lower error, either the score is unchanged or the shortfall is at most $\max(E_D-c,0)$.

The [large group argument](RankTail.md#fields-with-many-classes-killed-by-three) at the **single reference width** $R_0$ gives
$$
 4U\max(T_D-U,0)\le27N_D(R_0)/R_0^3+450000\,U K_D^* .
$$
Indeed the right side is nonnegative below $U$, and above it the cited estimate bounds even $4UT_D$. The [total number of labels](RankLift.md#counting-the-expanded-search) is $O(XR_0^6)$ at that width. Divide by $4U$ and sum. The clipping loss is $O(X/R_0)$ because $R_0^3/U=1/R_0$. So (1) still holds with arbitrary choices of these cutoffs.

## Counting distinct discriminants

Define $A_j(R)=\{D:N_D(R)>2R^3P_j\}$ and $B_j=\{D:r_D>j\}$. Let $F_j$ consist of the fields where **some** allowed width disagrees with the true answer at threshold $j$. Then
$$
 \boxed{\displaystyle \sum_{j\ge1}2\cdot3^j\,|F_j|\ll X/R_0 .}
 \tag{2}
$$
For fixed $D$ put the true score $E_D$ and all the observed scores into one list. Each is $3^a-3$ for some integer $a\ge1$. In the true case $a=\max(1,r_D)$, and in the observed case $a$ is one more than the number of crossings. If the smallest and largest exponents are $i,k$, the disputed thresholds are exactly $i\le j<k$. For each such $j$ the two extreme answers differ, so at least one differs from the true answer. Their combined weight is $3^k-3^i$, at most twice the largest absolute score error. Sum (1) to obtain (2).

In particular, for any nonempty family of allowed widths $\mathcal R$, the symmetric difference between $\bigcup_{R\in\mathcal R} A_1(R)$ and the rank-at-least-two fields contains $O(X/R_0)$ discriminants. Under the size conditions a positive first score already proves independence, so the possible discrepancies there are misses. For higher thresholds (2) controls errors in both directions.

For $J$ least with $3^J\ge R_0^4$, define
$$
 S_{\mathcal R}(X)=\sum_{1\le j<J}2\cdot3^j
 \left|\bigcup_{R\in\mathcal R}A_j(R)\right|.
$$
Here each field is counted once per threshold even if many searches accept it. This is the sum of the maximum truncated scores, since crossings for each width form an initial segment. With the [first moment in Theorem 1.2](https://arxiv.org/pdf/2107.12819#page=1) and $T_D+2\mathbf1_{\{T_D=1\}}=3+E_D$, the [same window argument](RankTail.md#the-limit-to-evaluate) gives
$$
 2\#\{D:T_D=1\}=\frac{3X}{\pi^2}+S_{\mathcal R}(X)+O(X/R_0).
$$
Thus for the trivial target at 3 the missing estimate is
$$
 \frac{S_{\mathcal R}(X)}X\longrightarrow
 \frac3{\pi^2}\left(2\prod_{i\ge1}(1-3^{-i})-1\right).
$$
It suffices to evaluate this for one admissible choice of the widths. The freedom to combine searches does not estimate the overlaps of their images. The [full question](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) also requires the other groups and odd primes.

## What the two intervals show

The program first determines the 3-rank from order-three classes for every field. It runs the ideal enumeration for the 143 rank-two fields, using both the [original search](RankWindow.md) and the [additional labels](RankLift.md). The other fields have rank zero or one. The [independence proof](RankLift.md#why-the-lattice-still-separates-different-inputs) rules out a success there since $\sqrt d>4R$. The program does not run the label search again for those fields.

| Range of $d$ | All fields | Rank two | Width 2 | Width 3 | Width 4 | Width 3 or 4 |
|---|---:|---:|---:|---:|---:|---:|
| 2,048 through 32,767 | 9,338 | 52 | 44 | 50 | 49 | 52 |
| 32,768 through 65,535 | 9,969 | 91 | Untested | 91 | 90 | 91 |

I chose widths 3 and 4 after looking at the first sample, then tested them in the next interval. Width 3 alone missed $-27156$ and $-28031$ in the first sample. Width 4 missed $-22443,-23428,-27635$ there and $-49924$ in the next interval. The norm interval moves with $R$, and the length cut changes as well. Success at a larger width need not preserve success at a smaller width.

Taking the maximum of the two scores gives the correct excess of 6 for each of the 143 fields. The original search with both widths also detected all 143. The extra labels improved the width-2 detection count from 43 to 44. No field here tested the rank-three threshold. The combined sample has 12,100 fields with $T_D=1$ among 19,307. The observed fraction $0.626716$ differs from the predicted limit $0.560126\ldots$. Exact detection on these finite inputs does not decide convergence.

Run `python -I -B check-rank-widths.py` beside the linked programs. The [report](RankWidthsCheck.json) gives the separate counts for every rank-two field. Each pair in an array lists original successes and additional lifted successes, in the stated order of widths.

[Twelve Lean lemmas](RankWidths.lean) check the finite deductions for clipping, field-dependent selection, the finite maximum, and the cost of disputed thresholds. They use Lean 4.33.1 with formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The simultaneous exceptional class count and the analytic estimates are written proofs.