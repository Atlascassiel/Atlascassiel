# A factor of two suffices to read the 3-rank

I next [reduced the box for counting independent classes](RankWindow.md). The smaller search controls the sum of the errors across fields and permits exceptional fields.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**There is a simpler test for the 3-rank of every sufficiently large negative fundamental discriminant.** For each cubic congruence root, test just the first vector of a reduced lattice basis. Count a success once. There is no extra residue selection, no distinction between signs and no need to find a shortest vector. Even an estimate of this count within a factor of two determines the rank.

The proof has two parts. First, the unfiltered count can vary with the field and its classes. I bound that variation by calculating the exact local exclusions. Second, the first basis vector can miss a solution. I bound those misses and give a stronger criterion when the three classes are distinct. The full enumeration of roots can still be expensive.

[Counting rule](#the-count) · [How to read the rank](#reading-the-rank) · [Missed vectors](#when-the-first-vector-suffices) · [Local calculation](#exact-local-exclusions) · [Lean](PairRank.lean) · [Tests](check-pair-rank.py) · [Report](PairRankCheck.json)

The [original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) for the trivial group at 3 becomes a specific weighted count of how often thresholds are crossed. I have not proved its limit. This is a written argument for review. It builds on [the cubic-root comparison](UnitLines.md), [the integral squared length](OneVector.md#why-one-vector-suffices) and the coordinates of Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17).

## The count

Fix $B$ large and real. Let $D=-d$ be fundamental with $B^4\le d<2B^4$. Here $T=|\mathrm{Cl}(D)[3]|=3^r$, so $r$ is the dimension over $\mathbb F_3$ of the subgroup of classes killed by three. Use
$$
 P_j=(3^j-1)(3^j-2).
$$

1. Enumerate integral $Q=(v,a,b,c)$ with $v>0$, $abc\ne0$, $\gcd(v,abc)=1$ and $\|Q\|_\infty\le3B^{5/2}$. Put $m=abc-v^3$, $M=|m|$. Skip $M<2$.
2. For each root $l\bmod M$ of $al^3=b\bmod M$, put $k=v/(al)\bmod M$. Reduce the basis $(1,l,k),(0,M,0),(0,0,M)$ by the Lenstra–Lenstra–Lovász algorithm (LLL) with parameter $3/4$. Take the first vector $n=(x,y,z)$ only.
3. Require $\|n\|_\infty\le3B^4$ and [equation (1) of the integer test](UnitLines.md#the-integer-test). That is, with $q=(a,b,c)$ and cyclic indices, form
$$
\begin{aligned}
 Y_i&=(q_i n_jn_k-vn_i^2)/m,\qquad h=xyz,\\
 S&=bcx^3+acy^3+abz^3,\qquad U=c(xy)^3+b(xz)^3+a(yz)^3,\\
 F&=(S-3v^2h)^2-4m(U-3vh^2).
\end{aligned}
$$
Require $B\sqrt d/2\le Y_i<B\sqrt d$ for each $i$ and $F=m^4D$. Count the root once if all the tests pass.

Call the total $N_D(B)$. Either sign gives the same decision. Use exact LLL or verify the size-reduction and Lovász inequalities on a basis of the specified lattice. Any such basis will do. The test can also omit every $M\le45 B^7$ from the outset. Both conventions satisfy the same bounds below, although their finite counts can differ.

## Reading the rank

Uniformly for all sufficiently large $B$,
$$
 \boxed{\quad \frac{17}{50}P_r\ \le\ \frac{N_D(B)}{B^3}
 \ \le\ \frac{19}{25}P_r .\quad}
 \tag{1}
$$
This does not specify how large $B$ must be. Let $Z_D$ be any value between half and twice the actual count. Then for any nonnegative integer $j$,
$$
 \boxed{\qquad 38 B^3 P_j<25 Z_D\quad\Longleftrightarrow\quad j<r .\qquad}
 \tag{2}
$$
Indeed $P_{j+1}-9P_j=18\cdot3^j-16>0$. For $j\ge r$ the upper bound gives $25Z_D/B^3\le38P_j$. For $j<r$ the lower bound gives $25Z_D/B^3\ge17P_r/4>38P_j$. This includes zero rank. The first failed comparison returns the rank. If exact counts are used one may simply compare $B^3P_j<N_D(B)$.

For example $P_1=2$ and $P_2=56$. Even after a factor of two error, rank one gives a positive value of $Z_D/B^3$ at most $3.04$, whereas rank two gives at least $9.52$. At high ranks the margin becomes narrower. The ratio $P_{j+1}/P_j$ tends to nine, and $4(19/25)<9(17/50)$ is essential for this particular two-sided error guarantee.

### A positive count for the trivial group

Let $\mathcal D_B$ be the set of discriminants above. Define
$$
 W(B)=\sum_{j\ge1}2\cdot 3^j
 \#\{D\in\mathcal D_B:38 B^3 P_j<25 Z_D\}.
$$
The sum stops once all the tests fail. For each individual field its contribution is
$$
 \sum_{1\le j<r}2\cdot3^j=\max(T-3,0).
$$
Thus ranks zero and one contribute nothing. Rank two contributes 6, rank three contributes 24, and rank four contributes 78. The [earlier finite identity](ThreeTorsionLimit.lean) gives
$$
 \sum_{D\in\mathcal D_B} T_D+2\#\{D\in\mathcal D_B:r_D=0\}
   =3|\mathcal D_B|+W(B).
$$
Using the [Davenport–Heilbronn mean, Theorem 1(a) here](https://arxiv.org/pdf/1401.5875#page=1), the exact conjecture for $p=3$ and trivial target is equivalent to
$$
 \boxed{\displaystyle
 \frac{W(B)}{|\mathcal D_B|}\longrightarrow
 2\prod_{i\ge1}(1-3^{-i})-1=0.120252\ldots .}
 \tag{3}
$$
Indeed the first term divided by $|\mathcal D_B|$ tends to two. The conversion between windows and cumulative counts for the bounded rank-zero event is [given here](UnitLines.md#the-comparison). This uses no asymptotic for the mean square of $T_D$. In particular, once the per-field bounds (1) hold, an estimate within a factor of two for each field gives the **exact** sum in (3) before taking any limit. Accuracy for the aggregate over all fields alone would not do this.

## When the first vector suffices

Start with any vector $n$ passing the tests apart from the choice of basis vector. [The generation proof](UnitLines.md#why-the-residue-generates) and [the ideal reconstruction](UnitLines.md#why-the-ideal-tests-follow) apply for every $M\ge2$. Their lower bound on $M$ was needed only to separate vectors. In particular $n$ is primitive in $\mathbb Z^3$, its residue generates the line, and we have three primitive ideals $I_i$ of norms $Y_i$ representing nonidentity classes $C_i$ killed by three with $C_1C_2C_3=1$.

Let $b$ be the first vector of the reduced basis and let $a_1,a_2,a_3$ be the squared lengths of its Gram–Schmidt orthogonal vectors. The size-reduction bounds $|\mu_{ij}|\le1/2$ and the Lovász inequalities imply $a_1\le2a_2$ and $a_2\le2a_3$. At the last nonzero basis coefficient of $n$, its orthogonal component is a nonzero integer times the corresponding orthogonal vector. Therefore
$$
 \|b\|_2^2=a_1\le4\|n\|_2^2\le108B^8.
 \tag{4}
$$
In particular we need only these verified properties of a basis. They do not assert that its first vector is shortest.

Use the [complex columns and map](OneVector.md#why-one-vector-suffices) $A(e)=\sum e_i L_i$, where $|L_i|^2=Y_jY_k$ and $L_j\overline L_k=\gamma_i$. Their kernel over the reals is the line through $n$. The squared length $|A(e)|^2$ is integral for integral $e$. Since $b=t n+M e$ with $t$ and $e$ integral, either $b=\pm n$ or $A(b)=MA(e)\ne0$. Indeed two parallel primitive vectors in the lattice agree up to sign. In the second case, writing $Y_*=\max_i Y_i$, we have
$$
 M\le |A(b)|\le3Y_*\|b\|_\infty\le3\sqrt{2}B^3\sqrt{108}B^4<45B^7.
$$
Consequently $M>45B^7$ forces recovery.

### A stronger bound from the missing class

The integer $|A(e)|^2$ is itself the norm of an integral ideal when $A(e)\ne0$. Its class is $C_2/C_3$. This supplies extra separation exactly when the three classes are distinct.

To see this, define $J_i=I_j\overline I_k$ cyclically. They satisfy
$$
 N(J_i)=Y_jY_k,\qquad J_j\overline J_k=(\gamma_i).
$$
The second equation follows from $\gamma_i=\beta\overline{\alpha_i}/Y_i$ and $(\beta)=I_1I_2I_3$, $(\alpha_i)=I_i^3$. All $J_i$ have the same class, since $C_i^3=1$ and the three classes have product one. Each $L_i/L_1$ lies in the quadratic field, by multiplying numerator and denominator by $\overline L_1$. Comparing ideals gives $(L_i/L_1)=J_i/J_1$. Hence
$$
 (A(e)/L_1)J_1\subseteq\mathcal O_D,\qquad
 N\big((A(e)/L_1)J_1\big)=|A(e)|^2.
$$
For the inclusion, each summand $(L_i/L_1)J_1$ is integral. If $C_2\ne C_3$ the class is nontrivial of order three. The cube of the resulting ideal has a nonreal generator. Indeed a rational generator would force the original ideal to equal its conjugate and its class to have order dividing two. Therefore $4|A(e)|^6\ge d$. If two classes agree then all three agree and we retain the bound $|A(e)|^2\ge1$.

In particular put
$$
 R=4\|n\|_2^2 (Y_2Y_3+Y_3Y_1+Y_1Y_2).
$$
Every miss must have $M^2|A(e)|^2=|A(b)|^2\le R$ by Cauchy–Schwarz and (4). Thus either of the following is a sufficient condition for recovery.
$$
 M^2>R,\qquad\text{or}\qquad C_2\ne C_3\quad\text{and}\quad M^6 d>4 R^3.
 \tag{5}
$$
In the distinct case $M>45 B^7(4/d)^{1/6}$ also suffices by the earlier maximum-norm estimate. These inequalities explain why many inputs below the simple cutoff still work. They are proof and diagnostic tools. The integer test does not need to know the classes.

## Exact local exclusions

We now count primitive ideal triples satisfying
$$
 \gcd(v,abc)=1,\qquad \gcd(n_1,n_2,n_3)=1.
 \tag{6}
$$
Use [the projective input directions and outputs](UnitLines.md#what-the-residue-rule-sees) at $p$. Briefly, there are $p+1$ nonzero directions modulo scalars in $\mathcal O_D/p$. The group of unit directions has size $u=p-1,p,p+1$ in the split, ramified and inert cases. The three inputs $x_i$ give outputs
$$
 z_i=A_i x_i^3,\qquad w=Lx_1x_2x_3,\qquad
 g_i=(L/A_i)x_jx_k\overline{x_i}^{\,2},
$$
allowing the zero output. These are the reductions up to scalars of $\alpha_i,\beta,\gamma_i$. The constants are units with $A_1A_2A_3=L^3$. A failure means $w$ and some $z_i$ are scalar, or all $g_i$ are scalar. Zero is scalar.

Let $k_i$ be the number of cube roots of $1/A_i$ in the group and $k_{12}$ the number for $A_1/A_2$. For three units the [forbidden count](UnitLines.md#a-rule-with-the-same-count-in-every-class) is
$$
 H=u(k_{12}+k_1+k_2+k_3)-3k_1 k_2.
$$
One nonunit cannot fail. Here are the exact counts $b$ of failing triples, including all nonunits.
$$
 b=\begin{cases}
 H+2(k_1+k_2+k_3)+2 & \text{split},\\
 H+3p+1 & \text{ramified},\\
 H & \text{inert}.
 \end{cases}
 \tag{7}
$$
For ramification, two or three nonunits force all $g_i=0$, since the unique nonunit direction squares to zero. This gives the $3p+1$ extra failures.

In the split algebra the nonunit directions are the two coordinate axes. With two on the same axis, $w$ and the $g_i$ at the unit index are nonzero nonscalars. With two on opposite axes, $w=0$ and a $g_i$ at a nonunit index is nonzero nonscalar. Thus failure occurs precisely when the remaining unit output $z_i$ is scalar. This gives $2k_i$ possibilities for that index. With three nonunits on the same axis, every $g_i$ vanishes, giving two failures. With both axes present, every $z_i$ is nonscalar and the $g_i$ at the singleton axis is nonzero nonscalar. This proves (7).

The following bounds $\ell_p\le b\le h_p$ work for every field and every class triple.

| Prime | $\ell_p$ | $h_p$ |
|---|---:|---:|
| 2 | 9 | 12 |
| 3 | 13 | 19 |
| $p\ge5$, $p\equiv1\bmod3$ | $3p-1$ | $12p-19$ |
| $p\ge5$, $p\equiv2\bmod3$ | $3p+3$ | $12p-15$ |

For a check, the split, ramified and inert counts at 2 are $9,12,9$ and at 3 are $13,19,13$. For $p\ge5$, ramification gives $7p-2$. Whenever cubing permutes the units in the unramified case the answer is $4p+1$. Otherwise the three cosets of cubes are all trivial, all equal nontrivial, or all distinct. In this order the split values are $12p-19,3p-1,3p+5$ and the inert values are $12p-15,3p+3,3p+3$. This also explains why using one universal fraction for the raw count would require further justification.

## From local bounds to the global count

Fix one ordered triple $(C_1,C_2,C_3)$ as above, allowing equal classes. Put
$$
 c(C_1,C_2,C_3)=\prod_p \left(1-\frac{b(p;C_1,C_2,C_3)}{(p+1)^3}\right)
$$
with the actual failures in (7) for this field. The product converges to a positive value because $b<12p$ and $b<(p+1)^3$. The number of triples of primitive ideals in the specified annulus satisfying (6), $v\ne0$, all $n_i\ne0$ and $M>45B^7$ is
$$
 (3B/\pi)^3 c(C_1,C_2,C_3)+O_\eta(B^{3-1/6+\eta}).
 \tag{8}
$$

Here are the changes to the [uniform count for a class triple](UnitLines.md#counting-the-representatives). Use the actual failure sets of (6) throughout. A single specified direction at each prime dividing a squarefree $s$ gives $3B/(\pi\prod_{p\mid s}(p+1))+O(B^{5/6}\log B)$ choices of primitive rays up to sign, and also $O(1+B/s)$ choices. The number of triples of directions failing at all these primes is at most $12^{\omega(s)}s$. For $s\le B$ these estimates give total error $O(12^{\omega(s)} B^{3-1/6}\log B/s)$ in multiplying the three main terms, and independent upper bound $O(12^{\omega(s)}B^3/s^2)$ for the count.

Apply inclusion-exclusion at primes through $\lfloor\sqrt B\rfloor$, stopping each branch when the product of chosen primes first exceeds $\sqrt B$. The stopped products are distinct and at most $B$. The independent bound controls both the stopped terms and the tail of the main product by $O_\eta(B^{5/2+\eta})$. Summing the other errors gives the error of (8). The [large-prime argument](UnitLines.md#remove-the-remaining-exceptions) already treats (6) itself and uses no selection among the good outputs. It costs $O(B^{5/2})$. Replacing 15 by 45 in the [angular sublevel estimate](OneVector.md#removing-small-determinants-without-a-weight) multiplies its angle threshold by three and keeps the loss at $O(B^{3-1/6}\log B)$ per triple. In particular adding back any subset of $2\le M\le45 B^7$ changes (8) by at most this last error.

Each ideal triple counted in (8) has one generator $\beta$ with $v>0$ and four compatible sign choices of the three $\alpha_i$. For each choice the ideal identities give a vector with generating residue and the unique root $l=y/x\bmod M$, as in [the inverse construction](UnitLines.md#why-the-ideal-tests-follow). The size bounds hold and (4) forces the returned vector to agree up to sign. Conversely each successful root reconstructs precisely two signed sets of data from the two signs of the returned vector. These sets are distinct and the signed data determine $Q,l$ uniquely. This accounts for the factor $4/2=2$. Possible successes at smaller $M$ contribute at most the error above by the same reconstruction, even if other vectors in those lattices were missed.

Summing over the $P_r$ ordered triples of classes gives
$$
 \frac{N_D(B)}{B^3}=
 \frac{54}{\pi^3}\sum_{(C_1,C_2,C_3)} c(C_1,C_2,C_3)
    +O_\eta(B^{-1/6+\eta} P_r).
 \tag{9}
$$
There is no error at rank zero. For the main term bound each coefficient separately. With the table and the first 97 primes through 512, define
$$
 L=\prod_{p\le512}\left(1-\frac{h_p}{(p+1)^3}\right),\qquad
 U=\prod_{p\le512}\left(1-\frac{\ell_p}{(p+1)^3}\right).
$$
The remaining loss is at most $\sum_{n>512}12/n^2\le12/512$. Using $3.14<\pi<22/7$ the [rational calculation](check-pair-rank.py) gives
$$
 0.343381\le \frac{54 L(1-12/512)}{(22/7)^3}
 \le\frac{54c(C_1,C_2,C_3)}{\pi^3}
 \le\frac{54U}{(3.14)^3}\le0.753666.
$$
These leave positive room on both sides of (1) for the uniform error in (9), taking any fixed $0<\eta<1/6$. This completes the proof.

## Worked cases and checks

**Recovery.** At $B=16$ and $D=-125848$ take
$$
 Q=(2219,-2378,902,831),\quad M=12708727895,\quad
 l=793916366,\quad k=8374216272.
$$
Here $M>45\cdot16^7$. The first reduced vector is $(52377,-170458,-161591)$, giving $Y=(5633,5674,5143)$.

**Miss.** At $B=7$ and $D=-3299$ take $Q=(88,63,63,157)$, $M=58339$, $l=1$ and $k=35190$. The ideal data give $(247,247,-581)$, with $Y=(247,247,345)$. The first vector returned is $(63,63,88)$. Thus one cannot claim recovery for every individual root just from the congruences. The size estimate for the exceptional set is needed.

Run `python -I -B check-pair-rank.py` with the adjacent arithmetic scripts. The [exact results](PairRankCheck.json) are as follows.

* The local count (7) matched all 656 models at primes $2,3,5,7,11,13,19$. Among 471,324 direction triples, 17,856 failed (6). The test covered all compatible constants through 5 and representatives of the cube classes thereafter.
* All 20,604 threshold comparisons passed. They include both extreme errors for ranks through 100 and indices through 101.
* In the same six-field sample of 56,303 ideal triples as [the previous test](UnitLines.md#worked-example-and-checks), 17,941 supplied nondegenerate directions with $M\ge2$ and (6). The first vector recovered 16,689 pairs, including all 1,112 with $M>15B^7$. Only three examples had $M>45B^7$. The first condition of (5) guaranteed recovery in 7,789 cases. The distinct-class condition covered another 4,390. Every guaranteed case passed.
* Among the 1,252 misses, 1,057 came from equal classes and 195 from distinct ones. The script lifts each missed vector to $e$ and computes $|A(e)|^2$ using the integral cross terms. Every miss satisfied the necessary upper bound, and all 195 distinct-class misses passed $4|A(e)|^6\ge d$. This sample tests recovery. It does not exhaust the fields or estimate (3).

[Eleven Lean results](PairRank.lean) check the threshold, uniqueness of the rank, the weighted identity and supporting algebra, including (4) from the three orthogonal lengths and the separation calculation. They use Lean 4.33.1 at formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The local classification, ideal argument, uniform estimates and asymptotic comparison are written mathematics. The outstanding question is the frequency in (3). A rank count alone cannot identify the full Sylow group.
