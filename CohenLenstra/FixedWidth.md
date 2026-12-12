# A fixed-width count for the trivial 3-Sylow group

I next [removed the ideal class calculation from the search](BoundedLift.md). A single cubic root at a squarefree modulus suffices together with extra root tests bounded in terms of the width.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I can hold the width fixed while the discriminant bound tends to infinity.** The resulting error in the proportion is $O(1/R)$, where $R$ is the width. For the first threshold this bounds the cost of counting each discriminant once by testing a remainder, even if many witnesses give the same field. A weighted version gives an equivalent limit problem for the trivial group at 3. I have not evaluated that limit.

The [earlier search](RankLift.md) required a width growing at least as fast as a constant times $\log\log X$. Here the count changes. I keep additional triples, including ones where a prime divides all four primary integers. I count actual witnesses using primitive ideals and a least-norm test for one further class. The bound on successful witnesses below gives no running-time estimate.

[Detailed proof](FixedWidthProof.md) · [Limit criterion](#the-open-estimate) · [An incorrect score](#finite-checks) · [Lean](FixedWidth.lean) · [Exact program](check-fixed-width.py) · [Report](FixedWidthCheck.json)

The analytic estimates are written arguments for independent review. The starting coordinates are due to Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17). The counting argument here does not assume a second moment estimate.

## The count for one discriminant

Let $D=-d$ be negative fundamental. Put $T_D=|\mathrm{Cl}(D)[3]|=3^{r_D}$, the number of ideal classes killed by three. Write $a(C)$ for the least norm of a nonzero integral ideal in class $C$. Choose an integer $R\ge1$, and set $P_0=\max(6,R)$, $\tau=2^{-120}$. Set the count to zero when $\sqrt d\le4R$. This affects finitely many discriminants at any fixed width.

1. Use ordered triples of primitive integral ideals $I_i$ of norms $R\sqrt d/2\le Y_i<R\sqrt d$. Primitive means that no rational integer greater than one divides the ideal. Require $I_i^3=(\alpha_i)$, $I_1I_2I_3=(\beta)$ and $\alpha_1\alpha_2\alpha_3=\beta^3$. Write
$$
 \alpha_i=(w_i+q_i\sqrt D)/2,\qquad
 \beta=(u+v\sqrt D)/2.
$$
Take $v>0$ and all four compatible sign choices of the $\alpha_i$. In this range the only units are $\pm1$.

2. Write $C_i=[I_i]$ and $C_4=C_2/C_3$. Require $a(C_4)\ge\sqrt d/R$. This excludes repetitions of the same class. Indeed none of $C_1,C_2,C_3$ is principal since $1<Y_i<d/4$. With their product one and each killed by three, they are either all equal or the first two are independent.

3. Put
$$
 Q=(v,q_1,q_2,q_3),\quad m=q_1q_2q_3-v^3,\qquad
 n_i=(v w_i-u q_i)/(2Y_i).
$$
Require all $n_i$ nonzero, $|m|\ge\tau R^{9/2}d^{3/4}$ and $\|n\|_2\ge\tau R^2\sqrt d$. The [forward formulas](OneVector.md#how-the-count-records-ideal-classes) give integral $n_i$ and nonzero $q_i$.

4. For $p\le P_0$ exclude $p\mid\gcd(v,q_1q_2q_3)$ and $p\mid\gcd(n_1,n_2,n_3)$. For $p>P_0$ require only $p^2\nmid Y_i q_i$ for each $i$.

Divide the resulting signed count by two to get $N_D$. In fact
$$
 b_D=N_D/24\quad\text{is a nonnegative integer}.
$$
Every ordered triple gives four signs if it passes. Permutations give six different triples because the classes are independent in pairs. They preserve the class $C_4$ up to inversion. Conjugation doubles this orbit because the three inverse classes are disjoint from the original three. It preserves all the cuts, using $-\overline{\beta}$ and $-\overline{\alpha_i}$ to restore the sign convention. The signed orbit has size 48. Equivalently $b_D$ counts triples of ideals up to permutation and simultaneous conjugation.

This count can also be defined by the [integer reconstruction](RankTwoReconstruction.md#reconstruct-the-generators) including the checks for primitive ideal cube roots. Use the norm range and the tests above in place of the least representatives for the three input ideals. A given $(Q,n)$ fixes $Y_i,D,u,w_i$ and those ideals. All bounds here count each actual witness once.

## From witnesses to distinct fields

Use windows $X\le d<2X$. For all sufficiently large $X$, uniformly for sufficiently large **constant** $R$ up to $X^{1/7}$, I obtain
$$
 \boxed{\displaystyle
 \sum_D N_D\ll XR^6,\qquad
 \sum_D\left|W_D-\max(T_D-3,0)\right|\ll X/R,}
 \tag{1}
$$
where
$$
 P_j=(3^j-1)(3^j-3),\qquad
 W_D=\sum_{j\ge1}2\cdot3^j\,\mathbf1_{\{24b_D>2R^3P_j\}} .
$$
See the proofs of [the error estimate](FixedWidthProof.md#exceptional-classes) and [the witness bound](FixedWidthProof.md#summing-the-multiplicities). The constants are absolute. I give no numerical lower cutoff on $R$.

Since $P_1=0$, a field contributes to the first threshold if $b_D>0$. This certifies $r_D\ge2$. Every rank-two or higher field missed costs at least 6 in the error in (1). There is a further way to count this union of fields with a bounded test. For every positive integer $L$,
$$
 0\le\#\{D:r_D\ge2\}-\#\{D:b_D\bmod L\ne0\}
 \ll X/R+XR^6/L .
 \tag{2}
$$
Indeed a positive count confused with zero must be at least $L$. Thus $L=R^7$ suffices for the first threshold. The modulus stays fixed as $X$ grows.

## The open estimate

For the full score let $J\ge2$ be least with $3^J\ge R^4$, take $L=R^{11}$ and put
$$
 H_R(t)=\sum_{1\le j<J}2\cdot3^j\,\mathbf1_{\{24t>2R^3P_j\}} .
$$
This gives a finite table with one value for each residue $0\le t<L$. It is important to keep **one** contribution per field. Adding the scores of separate witness lists generally gives the wrong answer.

The [upper bound for omitted levels](RankTail.md#a-sharp-bound-for-the-omitted-score) and (1) show
$$
 \sum_D |W_D-H_R(b_D)|\ll XR^3/3^J\ll X/R .
$$
The remaining change is bounded by
$$
 \sum_D |H_R(b_D)-H_R(b_D\bmod L)|
 \le \frac{3R^4}{24 L}\sum_D N_D \ll X/R,
$$
since $H_R$ lies between 0 and $3^J-3<3R^4$ and there is no change below $L$.

Let $A_R(X)$ be the **mean over all** negative fundamental discriminants of absolute value at most $X$ of $H_R(b_D\bmod R^{11})$. Let $f(X)$ be the proportion with trivial 3-Sylow group in this same sample. By (1), the last two inequalities and
$$
 T_D+2\mathbf1_{\{T_D=1\}}=3+\max(T_D-3,0),
$$
there is an absolute $C$ such that for every sufficiently large integer $R$ and then every sufficiently large integer $X$ depending on $R$,
$$
 |2f(X)-1-A_R(X)|\le C/R .
 \tag{3}
$$
Indeed sum the error over successive half-size windows, absorbing the finitely many smaller fields at fixed $R$. Divide by the field count $\sim 3X/\pi^2$ and use the first moment tending to two from [Bhargava, Taniguchi and Thorne, Theorem 1.2](https://arxiv.org/pdf/2107.12819#page=1). For inclusive endpoints one can start at the upper endpoint $X+1$.

Consequently the [exact trivial 3-Sylow case](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) is equivalent to the following statement. For every $\epsilon>0$, for all sufficiently large fixed $R$, and then all sufficiently large $X$ depending on $R$ and $\epsilon$,
$$
 \boxed{\displaystyle\left|A_R(X)-\left(2\prod_{j\ge1}(1-3^{-j})-1\right)\right|<\epsilon.}
 \tag{4}
$$
No existence of the separate limits of $A_R(X)$ at each fixed $R$ is required. The target is about $0.120252$ per field. The absolute discriminant ordering agrees with the [radicand convention](UnitLines.md#the-comparison) in the formal conjecture.

Equivalently, at fixed $R$ put $\zeta=\exp(2\pi i/L)$. Finite Fourier inversion gives an exact expression for the left-hand statistic,
$$
 A_R(X)=\sum_{h=0}^{L-1}
 \left(\frac1L\sum_{t=0}^{L-1}H_R(t)\zeta^{-ht}\right)
 \operatorname{mean}_{d\le X}\zeta^{h b_D}.
$$
This is a finite linear combination of means of bounded functions. It does not require high moments of the number of witnesses. The missing cancellation or bias in those means is an arithmetic question. In particular the residue distribution cannot simply be taken uniform. Even solving (4) would leave the other target groups and odd primes open.

## Finite checks

The [program](check-fixed-width.py) enumerates the ideal triples from reduced forms, using the earlier arithmetic routines in this directory. It takes one compatible choice of signs and counts two per retained ordered triple as above. The class count $T_D$ comes independently of the score from enumerating classes killed by three. These small widths illustrate the tests. They lie below the range used in the proof.

| $D$ | $R$ | $N_D$ | $b_D$ | Score $W_D$ | Actual $\max(T_D-3,0)$ |
|---:|---:|---:|---:|---:|---:|
| $-19427$ | 3 | 1,200 | 50 | 6 | 6 |
| $-3321607$ | 3 | 1,296 | 54 | 6 | 24 |
| $-3321607$ | 4 | 11,832 | 493 | 24 | 24 |
| $-3321607$ | 6 | 95,304 | 3,971 | 24 | 24 |

For the rank-three field the second threshold needs $N_D>96R^3$. At width 3, $1296<2592$, so the score misses the additional 18. At width 4, $11832>6144$ and the third threshold is still out of reach. This is a score error before taking any remainder. The counts use the new rules and differ from the counts in [the earlier samples](RankWidths.md).

The [report](FixedWidthCheck.json) records 102,288 ordered triples after the preliminary tests and 54,816 after the remaining cuts. It checks the index, coordinates, primitivity and norm congruences of 239,256 local bases. Of these, 13,524 involve a prime dividing the leading coefficient and 72 use the same prime ideal over a split prime in all three positions. The five worked lattices combine the local tests and check 343 integer combinations each.

* At $D=-19427$, $R=3$, take $Q=(63,35,41,62)$ and $n=(938,-359,-681)$. The prime 7 divides $v$ and $q_1$. The vector reduces to $(0,5,5)$, so the ratio is one. The [extra cubic equation](FixedWidthProof.md#a-prime-dividing-the-leading-coefficient) says $41\cdot1^3=62\bmod7$, which holds.
* At $D=-3321607$, $R=3$, the norms $(2938,2756,3991)$ are each divisible by 13 exactly once. The vector $(-6760,3718,3887)$ is divisible by $13^2$ and $|m|=2370563=13^3\cdot1079$. This tests the rescaling at a split prime.
* In 612 triples the four primary entries have common factor $t>1$. At width 4 the tuple $(287,-476,469,203)$ gives $t=7$ and $M_0=201045$. It passes. In 36 triples a prime of $t$ also divides $M_0$. All 36 fail the final cuts. For example at width 6 the tuple $(273,1120,791,91)$ gives $t=7$ and $M_0=175721=7\cdot25103$. The fourth class fails since $284<\sqrt{3321607}/6$. The proof allows this overlap regardless of whether it survives the cuts in a sample.

The program also examines all 8,298 planes in 38 finite field examples used to test the [sextic restriction](FixedWidthProof.md#a-saving-from-the-common-factor). No projective line tested contains more than six zeros. It checks 1,110 cases for the remainder estimate, including all threshold boundaries at ten selected widths. As a synthetic example, $R=2$ and $b=2048$ give a capped score of 24 but a remainder score of zero. The error in (3) is an average bound.

Run `python -I -B check-fixed-width.py` from a full checkout of this directory with Python 3.11 or later. Compare its standard output with the report. The program uses integer arithmetic and the standard library.

The [15 Lean results](FixedWidth.lean) check algebraic identities, inequalities for the count and the effect of taking remainders. The final result `trivial_three_iff` uses the formal conjecture's frequency and weight. It proves the equivalence **assuming (3)** for a supplied statistic. The construction of the statistic, the analytic proof of (3) and the evaluation sought in (4) are outside those Lean results. This work is supporting research and has no Left to Solve Activity ID.
