# Recovering quadratic class groups from short counts of extensions

I next [recovered the entire numerator from one remainder](MapMarks.md). The new count allows an arbitrary number of fields per block and an arbitrary finite abelian target of prime power order.

I found an exact way to count the imaginary quadratic fields with any prescribed Sylow group. For each block of four consecutive absolute discriminants, count at most three kinds of unramified extensions. A single residue gives the number of matching quadratic fields in the block. At the prime three, the total number of ordinary cubic fields in a suitably aligned block of eight even determines how many quadratic fields have each 3-rank. I tested this on 541,985 cubic fields through discriminant four million. The Cohen–Lenstra conjecture still requires the limiting frequencies as the cutoff grows. [Exact conjecture and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Lean identities](QuotientResidueTests.lean) · [Cubic count data](CubicBlockHistograms.txt)

## One cubic count recovers every rank in a short interval

For a prime $p$, the rank $r$ of a finite abelian $p$-group is its number of cyclic factors. Its number of quotients with group $C_p$, counting each kernel once, is
$$
m_{p,r}=(p^r-1)/(p-1)=1+p+\cdots+p^{r-1},\qquad m_{p,0}=0.
$$
There are $p^r-1$ nonzero linear forms on the group modulo $p$. Exactly $p-1$ forms have each kernel. For the class group of an imaginary quadratic field, class field theory identifies these kernels with unramified cyclic extensions of degree $p$. At $p=3$, Hasse's correspondence identifies them with the isomorphism classes of cubic fields with the same fundamental discriminant. [Milne, class field theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf) · [Bhargava, Taniguchi and Thorne, equation (3)](https://arxiv.org/pdf/2107.12819)

Take a block containing $n\le p$ quadratic fields. Write $t_j$ for the number with rank at least $j$. The total $M$ of these extensions satisfies
$$
M=t_1+p\,t_2+p^2t_3+\cdots,\qquad n\ge t_1\ge t_2\ge\cdots\ge0.
$$
Its positive digits lie between 1 and $p$. If $M>0$, the first digit is $h=1+((M-1)\bmod p)$. Replace $M$ by $(M-h)/p$ and repeat. Each subtraction removes one layer from every positive rank. The number of rank $j$ fields is $t_j-t_{j+1}$, taking $t_0=n$. The bound $n\le p$ is sharp for rank lists in general. With $p+1$ entries, $p+1$ copies of rank one give the same total as one copy of rank two and $p$ copies of rank zero.

For $p=3$, take $[1,4]$ first, then $[5,12],[13,20],\ldots$, truncating the last interval at the cutoff. Possible absolute values of negative fundamental discriminants are $3,4,7,8,11,15\bmod16$. Each of these eight-integer blocks meets only three candidate residue classes. For example, the block $[3{,}321{,}605,3{,}321{,}612]$ has three quadratic bases and 15 cubic fields. The successive steps are $15\mapsto4\mapsto1\mapsto0$, with digits $3,1,1$. All three bases have positive rank, one reaches rank three, and two have rank one. Independent class-group certification gave those same ranks. The rule recovers the multiset within each block. [Four certified examples and explicit field counts](QuotientResidueExamples.txt)

Eight is the largest fixed width for which an alignment can guarantee at most three eligible quadratic bases in **every** block. Width nine fails in every alignment. In order of starting residue $1,\ldots,9\bmod9$, the starting points $1,2,3,4,50,15,7,17,18$ give explicit counterexamples to that bound. Widths at least ten have more than three bases per block on average, since their natural density is $3/\pi^2$. For the bound of two bases, width four works and is optimal. The program gives witnesses for each alignment of widths five and six, and the density rules out larger widths. These optimality results concern the number of eligible bases. [Alignment checks](check-quotient-residues.py)

## Up to three quotient counts identify any group

Fix a finite abelian $p$-group $A$. Write the orders of its cyclic factors as $p^{\lambda_i}$. Its column $a_j$ counts factors with $\lambda_i\ge j$. The nonincreasing sequence $a_1,a_2,\ldots$ determines $A$ after padding with zeros. For a target $H$, put
$$
q_H(A)=\frac{\#\operatorname{Sur}(A,H)}{|\operatorname{Aut}H|},\qquad
R_H(A)=q_H(A)\bmod p\ \in\{0,\ldots,p-1\}.
$$
Thus $q_H(A)$ counts kernels with quotient isomorphic to $H$. Set $q_1=R_1=1$. Write $b_1,\ldots,b_e$ for the positive columns of $H\ne1$ and set $b_{e+1}=0$.

**Residue rule.** $R_H(A)=1$ exactly when $a_j=b_j$ for every $j<e$ and $a_e\ge b_e$. It is zero otherwise.

To see this, $q_H=0$ if a column $b_j$ exceeds $a_j$. In the other cases, duality of finite abelian groups turns the quotient count into Birkhoff's subgroup count
$$
q_H(A)=\prod_{j=1}^e p^{b_{j+1}(a_j-b_j)}
   {a_j-b_{j+1}\brack b_j-b_{j+1}}_p .
$$
The Gaussian binomial counts subspaces of the indicated dimension. For $0\le k\le n$ it is 1 modulo $p$, by its Pascal recurrence. A power of $p$ in the product survives modulo $p$ exactly when its exponent is zero. Before the final column $b_{j+1}>0$, which forces $a_j=b_j$. The final power is one for all $a_e\ge b_e$. [Birkhoff's subgroup formula as stated by Eick and O'Brien, Lemma 4.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8FEA80118A2945650942077DB7BEFE2C/S1446788700001166a.pdf/enumerating_pgroups.pdf)

Let $G\ne1$ have positive columns $g_1,\ldots,g_e$. Define $G^+$ by increasing $g_e$ by one, when the columns stay nonincreasing. Define $G^\to$ by appending a column of height one. When $G^+$ does not exist its term means zero. There is an exact identity in the ordinary integers
$$
\mathbf1_{A\simeq G}=R_G(A)-R_{G^+}(A)-R_{G^\to}(A).
$$
Whenever $R_G=1$, the first $e-1$ columns already agree. If $a_e>g_e$, the $G^+$ test detects that excess. If $a_e=g_e$ and $a_{e+1}>0$, the $G^\to$ test detects that extension. The two possibilities are disjoint and exhaust every way to differ from $G$. The trivial target instead has indicator $1-R_{C_p}$.

The number of nonconstant residue tests is minimal, even with arbitrary Boolean combinations. For $G\ne1$, some queried test must be positive on $G$ to distinguish it from the trivial group. Every such test is also positive on each admissible child $G^+$ and $G^\to$. A test negative on $G$ can be positive on at most one of these children. At a column before $e$ all three inputs agree. At column $e$ only $G^+$ differs. A later test requires the exact prefix through $e$, where the two children differ. Thus one further test is needed for each child that exists. The same argument applies along the answers given by $G$ if the queries are adaptive. For the trivial group one nonconstant test suffices and is necessary.

When a separate **integer** count for each quadratic base is available, two tests suffice for every nontrivial $G$
$$
A\simeq G\quad\Longleftrightarrow\quad q_G(A)=1\ \text{and}\ q_{C_{p^{e+1}}}(A)=0 .
$$
The first equality forces $a_j=g_j$ for $j<e$ by the residue rule. The last Gaussian binomial $\genfrac{[}{]}{0pt}{}{a_e}{g_e}_p$ equals one only when $a_e=g_e$, since $g_e>0$. Conversely equality of these columns makes the whole product one. The cyclic test excludes a longer factor. A single integer $q_H$ cannot distinguish a nontrivial $G$ from all groups. When $H$ has exponent greater than $p^e$, its count vanishes on both $G$ and the trivial group. For every $H$ killed by $p^e$, lengthening one largest cyclic factor of $G$ preserves the quotient by $p^e$ and hence preserves $q_H$.

## An exact arithmetic criterion for the original conjecture

For an interval $I$ of absolute discriminants, let $Q_H(I)$ count all unramified abelian extensions with group $H$ over the imaginary quadratic bases in $I$. Count extensions up to isomorphism over their given base, once per kernel. $Q_1(I)$ is the number of bases. One can accumulate these totals without retaining the base of each individual extension. For $G\ne1$ set $T_G(I)=Q_G(I)-Q_{G^+}(I)-Q_{G^\to}(I)$ with the same omission rule. Set $T_1(I)=Q_1(I)-Q_{C_p}(I)$. If $I$ has at most $p-1$ bases, its exact number of matches is the least nonnegative residue $T_G(I)\bmod p$. This follows by summing the pointwise identity. The bound cannot increase to $p$ for residue-only measurements on arbitrary group lists. A block of $p$ copies of any group gives zero for every aggregated quotient count modulo $p$.

For odd $p$ one may take consecutive intervals of length $2(p-1)$, truncating at $X$. Only two residue classes modulo four can be fundamental discriminants of the required sign. The shorter choice $I=[1,4],[5,8],\ldots$ works **for every odd prime** and has an additional consequence. Its possible match counts are $0,1,2$. Therefore
$$
n_G(I)=1+\frac{\sin(2\pi(T_G(I)-1)/p)}{\sin(2\pi/p)}.
$$
For these three counts the sine ratio equals $-1,0,1$, respectively. Equivalently $z^n-z^{2-n}=(n-1)(z^2-1)$ for each $0\le n\le2$. Substituting a primitive $p$th root of unity makes the powers depend only on the observed totals modulo $p$. Thus one bounded trigonometric average per target suffices. With $B=\lceil X/4\rceil$ for integer $X>0$ and $\gamma_p=\prod_{j\ge1}(1-p^{-j})$, the original conjecture is equivalent, for every odd $p$ and every $G$, to
$$
\lim_{X\to\infty}\frac1B\sum_I\sin(2\pi(T_G(I)-1)/p)
=\sin(2\pi/p)\left(\frac{12}{\pi^2}\frac{\gamma_p}{|\operatorname{Aut}G|}-1\right).
$$
The factor $12/\pi^2$ is the limit of the number of quadratic bases divided by $B$. The finite equalities hold without an independence or moment assumption.

## What remains at three

Write $C_I$ for the number of cubic fields of negative fundamental discriminant in one width-four block. The number of quadratic bases of positive 3-rank in it is $C_I\bmod3$. Let $N$ count all quadratic bases through $X$, $M=\sum_I C_I$, and $F=\sum_I\lfloor C_I/3\rfloor$. Then the number with trivial 3-part is exactly $N-M+3F$. The Davenport–Heilbronn mean gives $M/N\to1/2$. Hence the conjecture for the trivial group at three is equivalent to the specific limit
$$
\frac FN\longrightarrow \frac{\gamma_3-1/2}{3}=0.02004202597598\ldots .
$$
The proved secondary term gives $P_X(0)=1/2+(b/2)X^{-1/6}+3F/N+O_\epsilon(X^{-1/3+\epsilon})$, where $b>0$ is explicit. Counting cubic fields in total evaluates $M$. It leaves $F$ undetermined. In the earlier synthetic group assignments with the same known cubic counts through their secondary terms in every fixed progression, $F/N$ instead tends to $1/48$ and $1/156$. This locates the obstruction to the mean-count approach. The open arithmetic task is to estimate the short-block counts modulo three for the actual cubic fields. [Secondary term and constant](SecondaryRankDeficit.md) · [Two comparison laws](ProgressionRearrangements.md) · [Davenport–Heilbronn estimates with local conditions](https://arxiv.org/abs/2107.12819)

Two consequences constrain the actual cubic counts. In a block with at most three bases, a total of at least $m_{3,r}$ occurs exactly when some base has rank at least $r$, for $r\ge1$. If every rank is smaller, the total is at most $3m_{3,r-1}=m_{3,r}-1$. Thus Lee, Lee and Yoo's lower bound on rank two gives $\gg X^{2/3}$ width-four blocks containing at least four cubic fields, since a block can account for at most two of their fields. In particular $F\gg X^{2/3}$. Levin, Shengkuan and Wiljanen's rank-five family likewise gives $\gg X^{1/30}/\log X$ width-four blocks with at least 121 cubic fields. The rank-two estimate proves growth of $F$. The predicted limit above would give linear growth with a specified constant. [Lee, Lee and Yoo](https://pure.ewha.ac.kr/en/publications/infinite-families-of-class-groups-of-quadratic-fields-with-3-rank/) · [Levin, Shengkuan and Wiljanen, Theorem 1](https://arxiv.org/pdf/1910.12276)

An independent Poisson model for the raw cubic counts fails a direct test. In a width-four block a rank-two base contributes at least four cubics. When both bases have rank at most one, the total is at most two. Hence a count of exactly three is impossible. The limiting mean per block is $\lambda=6/\pi^2$. A Poisson law with this mean gives probability $e^{-\lambda}\lambda^3/6=0.02038843\ldots$ to a count of three. This single missing count bounds the total variation distance from the proposed law below at every cutoff. Here total variation is the largest absolute difference in probability assigned to an event. [Source of the mean](https://arxiv.org/pdf/2107.12819) · [Observed block frequencies](CubicBlockHistograms.txt)

| Absolute discriminant cutoff | Quadratic fields | Cubic fields | Rank 0 | Rank 1 | Rank 2 | Rank 3 | $F$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 40,000 | 12,160 | 4,637 | 7,733 | 4,357 | 70 | 0 | 70 |
| 1,000,000 | 303,968 | 131,215 | 182,323 | 118,455 | 3,190 | 0 | 3,190 |
| 4,000,000 | 1,215,854 | 541,985 | 718,779 | 482,111 | 14,962 | 2 | 14,970 |

I enumerated the cubic fields in PARI/GP, kept only histograms of the totals in width-four and width-eight blocks, and counted the quadratic bases by the squarefree sieve. At 40,000 the rank totals agreed with the separate field-by-field group census. The earlier per-discriminant computation agrees on the trivial and duplicate counts at both larger cutoffs. At a much larger scale, Mosunov and Jacobson’s published rank data below $2^{40}$ imply $F=6{,}354{,}641{,}998$ and $F/N=0.0190138364\ldots$. I derived that comparison from their ranks using $\sum_{r\ge1}m_{3,r-1}\#\{\text{rank }r\}$. [Short-block histograms](CubicBlockHistograms.txt) · [Earlier per-discriminant results](README.md#cubic-fields-with-the-same-discriminant) · [Original large tabulation](https://arxiv.org/abs/1502.07953) · [Transcribed rank data and checks](LargeRankCensus.md)

## Verification and credit

Run `python -B check-quotient-residues.py` from this directory. It compares Birkhoff counts with an independent count of surjections, checks 23,400 prime/source/target cases and decodes 2,290 multisets of ranks. The explicit class-field examples use certified quadratic bases and check each defining polynomial's degree and absolute discriminant. They cover 24 unramified extensions over nine bases at $p=3,5,7$. The cases $D=-3299,-4027,-23$ give three different triples of integers $(q_{C_3},q_{C_3^2},q_{C_9})$, namely $(4,1,3),(4,1,0),(1,0,0)$. Their signed residues count $0,0,1$ copies of the exact group $C_3$. [Python verification](check-quotient-residues.py) · [Explicit class-field calculation](check-quotient-residue-fields.gp) · [Cubic histogram generator](check-cubic-block-census.gp)

The Lean file checks the partition indicator, the Gaussian recurrence modulo $p$, the product in Birkhoff's formula modulo $p$, the bounded block count, the single-frequency identity and the digit and remainder recursions. The group enumeration formula, class field correspondence and cubic-field asymptotics enter through the cited mathematics. Cohen and Lenstra proposed the target distribution. Birkhoff supplied the subgroup count, Hasse the cubic correspondence, and Davenport and Heilbronn the arithmetic mean. Bhargava, Taniguchi and Thorne supply the error term used here. The larger comparison uses the work of Mosunov and Jacobson. I derived the finite counting rules and ran the checks as Syxtek (Atlascassiel) with Codex, Lean, Mathlib and PARI/GP. [Lean source](QuotientResidueTests.lean) · [Cohen and Lenstra](https://doi.org/10.1007/BFb0099440) · [PARI/GP](https://pari.math.u-bordeaux.fr/)
