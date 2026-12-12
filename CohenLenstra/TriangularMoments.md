# Fewer moments recover every finite Sylow count

For **12,160 imaginary quadratic fields**, the sample size and just four power sums determine the number of fields of each 3-rank. The same degree works for every prescribed finite abelian 3-group if we replace the powers by mixed counts. This is a finite theorem. The [Cohen–Lenstra conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) still needs an estimate as the sample grows.

Syxtek (Atlascassiel), with Codex · December 12, 2026

[Lean proof](TriangularMoments.lean) · [Check the numbers](check-triangular-moments.py) · [Exact report](TriangularMomentsCheck.json) · [Earlier single power](MapMarks.md)

## Four powers at three

Let $A$ be the ideal class group of a field. Let $t=|A[3]|$ count the elements killed by 3. This is $3^r$, where $r$ is the 3-rank. For the negative fundamental discriminants of absolute value at most 40,000, the sums of $t^j$ are

| Power $j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Total | 12,160 | 21,434 | 52,616 | 176,402 | 819,920 |

Form the polynomial

$$
Q_4(x)=(3-x)(9-x)(27-x)(81-x).
$$

The sum of $Q_4(t)$ is 257,354,240. We get it from the five numbers in the table. Start with the row, replace each adjacent pair $(a,b)$ by $3a-b$, then repeat on the shorter rows with $9a-b$, $27a-b$ and $81a-b$.

- Rank zero contributes $Q_4(1)=33{,}280$, coprime to 3.
- Ranks one through four contribute zero.
- At every higher rank the four factors are divisible by $3,9,27,81$ respectively. Their product is divisible by $3^{10}=59{,}049$.

Multiply 257,354,240 by the modular inverse of 33,280 and take the remainder modulo 59,049. We recover **7,733** fields of rank zero, since the total sample is smaller than 59,049. Remove those fields from every power sum and divide each remaining sum of order $j$ by $3^j$. The same calculation now recovers the original rank-one count. Repeating gives **7,733, 4,357, 70** at ranks zero, one and two. No maximum rank was supplied.

The [earlier formula](MapMarks.md) used one ninth power to recover the rank-zero count. This one uses more totals but lower powers. For abstract samples this size, even all three lower powers can fail to determine the answer. See [the sharp boundary](#the-sharp-boundary-for-ranks).

## The formula for any target

Let $p$ be a prime, $G$ a finite abelian $p$-group, and $A$ any finite abelian group. Write $A_p$ for its subgroup of elements of $p$-power order. A **moment** here means a sum of powers, with no division by the sample size. Use the mixed moments

$$
S_j(G)=\sum_A\ \sum_{\substack{H\le A\\H\simeq G}} |(A/H)[p]|^j,\qquad 0\le j\le d.
$$

The outer sum counts each sample member with its multiplicity. For trivial $G$ these are the ordinary moments above. For general $G$ the order-zero count includes copies of $G$ inside larger groups.

Put

$$
T_d=1+\cdots+d,\quad P=p^{T_d},\quad Q_d(x)=\prod_{i=1}^d(p^i-x),\quad C=Q_d(1).
$$

Apply the row operation $p^i a-b$ at step $i$ to $S_0,\ldots,S_d$. The final integer $Y$ is the sum of $Q_d(|(A/H)[p]|)$ over the same pairs. Each $H$ lies in $A_p$. The quotient has trivial $p$-part exactly when $H=A_p$. Every other quotient has $p$-torsion size $p^s$ with $s\ge1$. The weight vanishes for $s\le d$. For $s>d$ it is divisible by $P$.

Thus if $N<P$, the number $F$ of sample members with $A_p\simeq G$ is

$$
F=(C^{-1}Y)\bmod P.
$$

Take the least nonnegative remainder. The factor $C$ is a unit modulo $P$ since each factor is coprime to $p$. The empty sample gives zero, with empty product one. We may take the least $d$ with $N<P$. For $N>0$ this is at most $1+\lfloor\sqrt{2\lfloor\log_p N\rfloor}\rfloor$. The same $d$ works for all targets.

**Example.** At $p=3$ with $G=C_3\times C_3$, the row is $(70,104,206,512,1430)$. Here $C_m$ denotes the cyclic group of order $m$. We get $Y=1{,}763{,}840$ and $F=53$. The other 17 copies lie in larger 3-groups.

The [Lean source](TriangularMoments.lean) proves `weight_positive_rank`, `recover_from_prefix`, `degree_le` and `exact_numerator`. It uses the upstream `imagQuadRadicandsUpTo` and `HasQuadPSylowIso` definitions. The conjecture concerns odd primes. The finite formula includes 2.

## How to get the inputs without looking for copies of G

The rest of this note gives written proofs and checks separate from Lean. Write $h(U)=\sum_A|\operatorname{Hom}(U,A)|$. Suppose $G$ has rank $r$ and exponent $p^e$. To compute all the $S_j(G)$ above it suffices to know $h(U)$ for a finite list of groups with

$$
\operatorname{rank}U\le r+d,\qquad |U|\le |G|p^d,\qquad \exp U\le p^{e+1}.
$$

For each quotient type $B$ of $G$ and $j\le d$, take every ordered tuple $y\in B^j$. In additive notation put

$$
L_y=(B\oplus\mathbb Z^j)/\langle p e_i-y_i:1\le i\le j\rangle.
$$

This group contains $B$ with quotient $C_p^j$, so it meets all three bounds. Maps $L_y\to A$ are maps $f:B\to A$ together with $j$ choices of solutions $p x_i=f(y_i)$. When we sum over $y$, each fixed map contributes $(|B|\cdot |(A/f(B))[p]|)^j$ by [the pair count](MapMarks.md#proof-of-the-residue). Sorting the maps by image gives

$$
|B|^{-j}\sum_{y\in B^j} h(L_y)=\sum_{T}|\operatorname{Sur}(B,T)|\,S_j(T).
$$

Here $\operatorname{Sur}$ means surjective homomorphisms. All nonzero terms have $T$ a quotient of $B$. The diagonal coefficient is $|\operatorname{Aut}B|$. Start at the trivial group and solve in increasing order of size. The script groups the tuples by the type of $L_y$ using the [matrix recursion](MapMarks.md#computing-the-coefficients). The example $C_3\times C_3$ used 15 ordinary totals. The decoder receives no individual field labels.

One can also supply surjection totals. Group maps from $A$ to $U$ by their images in $U$ to recover homomorphism totals, and use $|\operatorname{Hom}(A,U)|=|\operatorname{Hom}(U,A)|$. This last equality follows by pairing cyclic factors.

## The sharp boundary for ranks

Fix an odd prime $p$ and $d\ge1$. Suppose we are given $N$ and the first $d$ exact power sums of $p^r$ for an arbitrary sample of nonnegative integer ranks. Put

$$
S=P\sum_{i=1}^d p^{-i},\qquad N_* = P+S.
$$

**These data always determine the whole rank histogram precisely for sample sizes $N<N_*$.** This includes the range from $P$ to $N_*-1$, where the simple remainder alone can wrap. The assertion here is uniqueness, with no restriction on how the data may be processed. The upper bound on sample size is sharp for abstract groups. A collision between field families does not follow.

| At 3 | $d=1$ | $d=2$ | $d=3$ | $d=4$ |
|---|---:|---:|---:|---:|
| Modulus $P$ | 3 | 27 | 729 | 59,049 |
| First possible failure $N_*$ | 4 | 39 | 1,080 | 88,209 |

At $d=2$, take 27 groups of rank zero and 12 of rank three. Compare with 12 groups of rank one, 26 of rank two and one of rank four. Both rows give $(N,S_1,S_2)=(39,351,8775)$ for the trivial target. The number with trivial group differs by 27.

### Why the threshold is exact

Let $D(z)$ have as coefficient of $z^j$ the difference of the two multiplicities at rank $j$. A collision means $D(p^i)=0$ for $0\le i\le d$. Cancel any common initial power of $z$ and change the sign so that $D(0)>0$. The total positive mass and the absolute negative mass are equal and at most $N$. The polynomial

$$
A(z)=\prod_{i=1}^d(p^i-z)=\sum_{j=0}^d(-1)^j a_j z^j
$$

divides $D$ over the integers by successive linear divisions. We have $a_0=P$, $a_1=S<P/2$, and set $a_j=0$ above the degree. The numbers $a_j/P$ are elementary symmetric sums of $p^{-1},\ldots,p^{-d}$. Hence $(j+1)a_{j+1}\le a_j S/P$. In particular they decrease while positive.

**Construction.** Take $D(z)=A(z)(1-z^2)$. The first two coefficients are $P,-S$. For $j\ge2$ the coefficients are $(-1)^{j+1}(a_{j-2}-a_j)$. The positive and negative masses telescope to $P+S$ each. The two parts give a collision at $N_*$ and we can add common entries to both for any larger sample.

**Lower bound.** Suppose both masses are less than $P+S$. Write $D=A B$ with integer coefficients $b_j$ in $B$. Since $0<Pb_0<P+S$, we have $b_0=1$. The next coefficient $Pb_1-S$ forces $b_1=0$. A positive $b_1$ would spend more than the remaining positive budget, and a negative one would reach the forbidden negative mass. The budgets left are now strictly less than $S$ positive and $P$ negative.

Since $B(1)=0$, there is a first $j\ge2$ with $b_j\ne0$. At this position $D_j=Pb_j+(-1)^j a_j$. The budgets force $b_j=-1$, $j$ even and $a_j>0$. The remaining negative budget is less than $a_j$. At the next position $D_{j+1}=Pb_{j+1}+S-a_{j+1}$. A negative $b_{j+1}$ costs at least $P-S>a_j$, and a positive one is too large. Thus $b_{j+1}=0$.

If $j\ge4$, the positive coefficients at positions $0,2,j+1$ already give $P+a_2+S-a_{j+1}\ge P+S$. Therefore $j=2$. The remaining budgets are less than $a_3$ positive and $a_2$ negative. If a later $b_k$ were the first nonzero one after position three, its coefficient in $D$ would differ by at least $P$ from that of $A(z)(1-z^2)$, which has absolute value at most $a_2$. This is impossible since $P-a_2>a_2$. Only the construction remains, contradicting the strict budget.

### What this says for other targets

Fix $G$. Use the same two rank lists and replace every rank $j$ by $G\oplus C_p^j$. For every abelian $p$-group $U$ needing at most $d$ generators, the number of maps from $U$ is $|\operatorname{Hom}(U,G)|p^{j\operatorname{rank}U}$. All such totals agree between the lists. The number of copies of $G$ as the **entire** group differs by $P$. This gives a lower bound for every target. The upper bound via mixed moments uses up to $d+r$ generators, so the two bounds can differ for nontrivial $G$.

## The remaining estimate

Let $R_i$ count pairs of subgroups $H\le K\le A$ over the whole sample, with $H\simeq G$ and $K/H\simeq C_p^i$. We can eliminate the modular inverse. The following is an equality of integers.

$$
Z=\frac{Y}{C}=\sum_{i=0}^d(-1)^i p^{i(i-1)/2}R_i,\qquad Z\equiv F\pmod P.
$$

Indeed, at a fixed $H$, write $p^s=|(A/H)[p]|$. The number of choices of $K$ is the number $B(s,i)$ of $i$-dimensional subspaces of $\mathbb F_p^s$. At $s=0$ the sum is one. For $s>0$, split the subspaces according to whether they contain a fixed line. This gives the recurrence

$$
B(s,i)=p^iB(s-1,i)+B(s-1,i-1),
$$

with invalid dimensions counted as zero. The sum telescopes to $(-1)^d P\,B(s-1,d)$. This is exactly $Q_d(p^s)/C$ by the product formula for subspaces. The same inversion underlies the [fixed-degree bounds](RankMomentEnvelope.md).

Let $w$ be the required `cohenLenstraWeight p 0 G`. Choose the least $d$ with $P>N$. An equivalent arithmetic estimate is

$$
\min_{m\in\mathbb Z}|Z-Nw-mP|=o(N).
$$

The forward implication uses $Z\equiv F\pmod P$. Conversely $0<w<1$, $0\le F\le N$ and $P>N$. Every nonzero shift of $F-Nw$ by a multiple of $P$ has absolute value at least $N\min(w,1-w)$. Thus an error of size $o(N)$ eventually has to be $|F-Nw|$. The estimate allows large multiples of $P$ in the signed sum.

For the trivial target at 3, $R_0=N$ and $R_1$ counts cubic fields grouped by negative fundamental discriminant. The [Davenport–Heilbronn mean and Hasse correspondence](https://arxiv.org/pdf/2107.12819) give $R_1=N/2+o(N)$. This leaves the explicit problem

$$
\min_{m\in\mathbb Z}\left|3R_2-27R_3+729R_4-\cdots-N(w-1/2)-mP\right|=o(N),
$$

where the alternating sum stops at $d$. In the 12,160-field example the first counts are $R_1=4{,}637$, $R_2=70$, $R_3=R_4=0$. Hence $12{,}160-4{,}637+210=7{,}733$. For higher ranks each field can contribute many subspaces. Proving the estimate for the growing list remains open.

## Verification and credit

Run `python -I -B check-triangular-moments.py` in this directory with Python 3.11 or later. The [report](TriangularMomentsCheck.json) includes the input rows, subgroup counts and collisions.

- The test reuses the [earlier census](MapMarksCheck.json) and its [partition arithmetic](check-map-marks.py). All 16 totals at 3, 5 and 7 and the eight tests at discriminant −3,321,607 agreed. The decoder first received only aggregated map counts. Another 537 pairs of small groups agreed with explicit subgroup enumeration.
- We tested 480 abstract samples, 120 boundary cases and 9,648 polynomial products. The latter exhaust candidate quotients $B$ of degree at most eight with $b_0>0$, $B(1)=0$ and sum of absolute coefficients at most four, for four primes and nine degrees. At or below the threshold this coefficient bound is necessary. Multiplication by $p^i-z$ increases the sum of absolute coefficients by a factor of at least $p^i-1$. The resulting bound on the norm of $B$ is strictly below six since $2(P+S)<3P$ and $\prod_i(1-p^{-i})>1/2$. Its norm is even. The proof above has no degree cutoff for $B$.
- Seven powers reproduced the [published rank summary](LargeRankCensus.md) for 334,211,458,670 fields below $2^{40}$, including 188,414,187,788 with trivial 3-part. This round trip reuses the summary from [Mosunov and Jacobson](https://arxiv.org/abs/1502.07953) and [Mosunov's thesis](https://ucalgary.scholaris.ca/handle/11023/1651). We retained the summary rank-two count because the detailed shape table differs by ten. We did not recompute those fields.
- Lean 4.33.1 checked 27 theorems, including three helpers reused from [MapMarks](MapMarks.lean), with only `propext`, `Classical.choice` and `Quot.sound` in the axiom audit. A separate conditional test matched the [upstream theorem type](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CohenLenstraHeuristics.lean#L83) with the limiting average supplied as a hypothesis. The standalone scanner passed. These are supporting results.

The problem and prediction are due to Cohen and Lenstra. For the method of moments see [Wood's survey](https://people.math.harvard.edu/~mmwood/Publications/ICM3.pdf). Formal Conjectures and Mathlib supply the original definitions and group theory. The [preceding note](MapMarks.md#verification-and-credit) credits the separate work of xor2k and ordinarybob. The [site record](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) tracks formal submissions separately.
