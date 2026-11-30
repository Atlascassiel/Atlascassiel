# How far the quadratic fields must be from the 3-Sylow prediction

I obtained an unconditional lower bound on the discrepancy between the **actual** 3-Sylow groups of imaginary quadratic fields and the proposed Cohen–Lenstra law. For all sufficiently large discriminant cutoffs $X$, the total variation distance is at least
$$
 c X^{-1/6}\exp\!\left(-\sqrt{(\log 3)(\log X)/6}\right)
$$
for some $c>0$. Total variation is the largest difference in probability over all sets of group types. A set defined by a single rank threshold already witnesses the bound. I also obtain an individual, possibly changing group type whose frequency is too small by $X^{-1/6-o(1)}$. Both lower bounds tend to zero. The limiting frequency of a fixed group remains open. [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Bhargava, Taniguchi and Thorne, Theorem 1.2](https://arxiv.org/pdf/2107.12819)

For example, take Mosunov and Jacobson's 334,211,458,670 fields below $2^{40}$. Their mean 3-torsion size is $331966926211/167105729335$, about 1.98657. That mean alone forces the rank probabilities to differ from the model by at least **0.14819 percentage points** in total variation. The observed distance is about **0.36313 percentage points**. The table uses the summary rank counts, for which the thesis and journal article agree. [Original tabulation, Table 9](https://arxiv.org/pdf/1502.07953) · [Explanation of the counts](LargeRankCensus.md) · [Exact rational bounds](check-secondary-rank-deficit.py)

## What the known arithmetic mean implies

Let $P_X(r)$ be the fraction of negative fundamental discriminants through $X$ with $3$-rank $r$. The rank counts the cyclic factors of the 3-Sylow. Write $w_r$ for the predicted probability, $w_0=\prod_{i\ge1}(1-3^{-i})$, and $\eta_r=\prod_{i=1}^r(1-3^{-i})$. The rank formula is $w_r=w_0\,3^{-r^2}/\eta_r^2$. Under this model the mean of $3^r$ is two. The exact arithmetic mean has a negative secondary term. With $\Delta_X=2-\sum_r3^rP_X(r)$,
$$
 \Delta_X=bX^{-1/6}+O_\epsilon(X^{-1/3+\epsilon}),\qquad
 b=\frac{-8\pi^2\zeta(1/3)}{5\sqrt3\,\Gamma(2/3)^3}
 \prod_\ell\left(1-\frac{\ell^{1/3}+1}{\ell(\ell+1)}\right)>0.
$$
I used the fundamental-discriminant count $3X/\pi^2+O(\sqrt X)$ to divide the 3-torsion sum in Theorem 1.2. At integer cutoffs apply its strict bound at $X+1$. This proves eventual positivity of the deficit without assuming a limiting group distribution. [Arithmetic mean and sign](https://arxiv.org/pdf/2107.12819) · [Fulman and Kaplan's group measure](https://arxiv.org/abs/1803.03722)

There is an exact best bound using just a positive mean deficit $\Delta\le1$. Put
$$
 Q_j=\sum_{r\ge j} w_r,\qquad B_j=\sum_{r\ge j}(3^r-1)w_r.
$$
Choose $R\ge1$ with $B_{R+1}\le\Delta\le B_R$. The smallest possible rank total variation among all probability laws $P$ with mean $2-\Delta$ is
$$
 d_*(\Delta)=Q_{R+1}+\frac{\Delta-B_{R+1}}{3^R-1}.
$$

To prove the lower bound, express $3^r-1$ as the sum of $3^j-3^{j-1}$ for $1\le j\le r$. Through $j=R$ the sum of coefficients is $3^R-1$. The remaining model contribution is $\sum_{r>R}(3^r-3^R)w_r$ and the empirical contribution there is nonnegative. Thus for at least one $j\le R$,
$$
 P(r<j)-w(r<j)\ \ge\
 \frac{\Delta-\sum_{r>R}(3^r-3^R)w_r}{3^R-1}=d_*(\Delta).
$$
For equality, transfer all mass above $R$ and exactly $(\Delta-B_{R+1})/(3^R-1)$ from rank $R$ into rank zero. The definition of $R$ guarantees enough mass at that rank. This distribution realizes the lower bound for total variation and for the largest cumulative discrepancy. [Finite deficit inequality](RankDiscrepancyBounds.lean)

As $\Delta$ tends to zero, $d_*(\Delta)$ is bounded above and below by positive constants times
$$
 \Delta\exp\!\big(-\sqrt{(\log3)\log(1/\Delta)}\big).
$$
Indeed $w_r$ is between two fixed positive multiples of $3^{-r^2}$. Write $L=\log_3(1/\Delta)$. At $R=\lceil\sqrt L\rceil+2$, the model contribution above $R$ is $O(3^{-R(R+1)})=o(\Delta)$. The threshold bound gives the lower estimate. For the upper estimate move $\Delta/(3^r-1)$ from rank $r=\lfloor\sqrt L\rfloor-1$ to zero. The available mass is enough for all large $L$. Substituting the arithmetic $\Delta_X$ proves the first displayed bound. Projecting a group to its first rank preserves the threshold event, so the same lower bound applies to the full group distribution.

## One exact group under the predicted frequency

Write $a=\log3$. For all sufficiently large $X$ there is a nontrivial finite abelian 3-group $G_X$ with
$$
 \frac{w_0}{|\operatorname{Aut}G_X|}-P_X(G_X)
 \ \ge\ cX^{-1/6}\exp\!\left(-\sqrt{a\log X/6}-C(\log X)^{1/4}\right).
$$
The group may depend on the cutoff. It has order at most $X^{1/6}\exp(C\sqrt{\log X})$. In particular a uniform $O(X^{-1/6-\epsilon})$ absolute error over all group types is impossible for any $\epsilon>0$.

For a group $G$, let $r_j$ count its factors of order at least $3^j$ and set $v(G)=\sum_j r_j^2$. Let $s$ be the number of distinct factor lengths and $m_j$ the multiplicity of length $j$. The partition formula gives
$$
 w(G)=w_0\,3^{-v(G)}\prod_{j:m_j>0}\eta_{m_j}^{-1}.
$$
There are $s$ different positive values among the $r_j$, so $v(G)\ge1^2+\cdots+s^2\ge s^3/3$. Also $\eta_m\ge 1-\sum_{i\ge1}3^{-i}=1/2$. Thus $w(G)\le3^{-v(G)}\exp(C v(G)^{1/3})$. [Automorphism masses in the group model](https://arxiv.org/abs/1803.03722) · [Checked finite mass formula](RankMassSubmission.lean)

The number of possible groups with $v(G)\le n$ is at most $\exp(C n^{1/3})$ for $n\ge1$. Their column heights form partitions into squares. For $u>0$, multiply by $e^{un}$ and bound their generating product. Its logarithm is at most $\sum_{k\ge1}k^{-1}\int_0^\infty e^{-ukx^2}\,dx=C/\sqrt u$. Set $u=n^{-2/3}$. Since $r_1\le\sqrt{v(G)}$, the model contribution of $3^{r_1}-1$ from $v(G)>V$ is at most $\exp(-a V+a\sqrt V+C V^{1/3})$ for all large $V$. This follows by summing the resulting geometric upper tail, whose ratio is eventually bounded away from one.

Set $L=\log_3(1/\Delta_X)$ and take $V=\lceil L+\sqrt L+C' L^{1/3}\rceil$ with $C'$ sufficiently large. The omitted model contribution is at most $\Delta_X/2$. In the remaining groups,
$$
 \sum_{v(G)\le V}(3^{r_1}-1)\ \le\ \exp\!\big(a\sqrt V+C V^{1/4}\big).
$$
For a given $r=r_1$, removing the first column leaves square weight at most $V-r^2$. There are at most $\exp(C(1+V-r^2)^{1/3})$ choices. Write $h=\sqrt V-r$. The excess over $a\sqrt V$ in the logarithm of the contribution is at most $-ah+C+C'V^{1/6}h^{1/3}$, whose maximum is $O(V^{1/4})$. The $O(\sqrt V)$ possible ranks fit in this bound. The positive weighted deficit on the remaining groups is at least $\Delta_X/2$. At least one group therefore has an individual probability deficit as large as claimed. Finally, $\log_3|G|=\sum_j r_j\le v(G)$ gives the order bound.

There is also a sharp **individual-group** certificate at a finite cutoff. Let $d=\sup_{G\ne1}(w(G)-P(G))$, and put $a_G=3^{r_1(G)}-1$. Then $\Delta\le\sum_G a_G\min(d,w(G))$. Equality is attainable by removing $\min(d,w(G))$ from each nontrivial group and giving the removed mass to the trivial group. Thus the least possible $d$ is the unique solution of this scalar equation for $0<\Delta<1$. If $S=\{G\ne1:w(G)>d\}$, at least one member of $S$ incurs a deficit at least $d$. Otherwise the weighted sum would be strictly too small. The candidate list is finite because $|\operatorname{Aut}G|\ge3^{v(G)}(2/3)^{r_1(G)}\ge2^{v(G)}$. Sorting the groups by their integer automorphism counts and bounding the Euler product gives a rational certificate.

At $X=30,000$, the mean forces at least one of $C_3,C_9,C_{27},C_3^2$ below its predicted probability by **1.07446 percentage points**. At $X=2^{40}$ it forces at least one of twelve explicit types below its prediction by **0.014924 percentage points**. These are the seven cyclic groups $C_{3^j}$ for $1\le j\le7$ and the five types $C_{3^j}\times C_3$ for $1\le j\le5$. The tabulation identifies an actual witness. At that cutoff $C_3$ falls short of its model probability by **0.17496 percentage points**. [Exact search and interval enclosures](check-secondary-rank-deficit.py) · [Source of the group counts](LargeRankCensus.md)

## Checking the arithmetic input by adjacent ranks

For any finitely supported rank distribution $P$ and any prime $p$, put $A_r=(p^r-1)^2P_r-pP_{r-1}$ for $r\ge1$. The first term counts ordered pairs of nonzero $p$-characters at rank $r$ after division by the sample size. The second counts a scalar mark at rank $r-1$. For the proposed rank probabilities every $A_r$ vanishes. Fulman and Goldstein give the related characterizing identity for square-matrix ranks. A direct telescoping calculation gives
$$
 \sum_{r\ge1}p^{-r}A_r=\mathbb E_P[p^r]-2 .
$$
Consequently the known 3-torsion theorem supplies the signed asymptotic for this particular arithmetic combination. Determining the individual balances would require more information on the quadratic fields. [Fulman and Goldstein](https://arxiv.org/abs/1211.0504) · [Finite telescoping identity](RankDiscrepancyBounds.lean)

There is also a numerical bound using all the adjacent discrepancies. Put $\alpha_r=p/(p^r-1)^2$ and $D=\sum_{r\ge1}|P_r-\alpha_rP_{r-1}|$. For any odd $p$,
$$
 \frac{2}{7}D\ \le\ d_{\rm TV}(P,w)\ \le\ \frac{64}{61}D.
$$
For the first inequality apply the triangle inequality to $P_r-w_r-\alpha_r(P_{r-1}-w_{r-1})$, using $\alpha_1\le3/4$. For the second, let $v_r=P_r-(P_0/w_0)w_r$. Its recurrence starts at zero and has forcing $P_r-\alpha_rP_{r-1}$. For $r\ge2$ the ratio $\alpha_r$ is at most $3/64$. Summing the resulting geometric series gives $\sum|v_r|\le64D/61$. Since $P-w=v-(\sum v_r)w$, the stated variation bound follows. At $p=3$ the known first moment supplies tightness by Markov's inequality. Hence at this prime the vanishing of each fixed adjacent balance is sufficient for the first-rank limit.

| Discriminant cutoff | Mean deficit | Optimal bound from this mean | Observed rank variation |
| --- | ---: | ---: | ---: |
| 30,000 | $31/125$ | $[0.0638739220,0.0638739221]$ | $[0.0793259768,0.0793259769]$ |
| $2^{40}$ | $2244532459/167105729335$ | $[0.0014819795,0.0014819796]$ | $[0.0036313364,0.0036313365]$ |

These are probability units. I enclosed the infinite product with rational endpoints and verified the finite normalization identities and adjacent-rank sums independently. Lean checks the finite deficit bound, individual-target witness lemma and telescoping balance identity. The asymptotic estimates use the written arguments above. The 30,000 input comes from my certified PARI census. Mosunov and Jacobson supply the larger tabulation. Bhargava, Taniguchi and Thorne supply the asymptotic arithmetic input. I derived the bounds and performed the checks as Syxtek. [Rational certificate](check-secondary-rank-deficit.py) · [Field computation](check-single-hom-fields.gp) · [Large census and attribution](LargeRankCensus.md)
