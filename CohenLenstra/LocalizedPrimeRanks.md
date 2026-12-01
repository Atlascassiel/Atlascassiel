# What inverting one split prime tells us about the class group

At the prime 3, one can replace a uniformly chosen ideal class by an actual prime ideal in a much stronger sense than agreement of one mean. For each rational prime $q$, take all imaginary quadratic fields through absolute fundamental discriminant $X$ in which $q$ splits. In each field remove the class of a prime ideal above $q$ and count the ranks that remain. For any fixed tolerance, only a bounded number of primes $5\le q\le X^{1/7-\delta}$ can give a rank histogram further than that tolerance from the uniform-class histogram. The bound is independent of $X$. The two ideals above $q$ give the same quotient because their classes are inverses.

This yields an arithmetic test for the full predicted **rank distribution at 3**. One side counts how primes split in cubic fields. The other counts the 3-class ranks of those cubic fields. Whether the two histograms approach each other is open. There is also a test for the **exact group at every odd prime** using quotients by an actual prime ideal. [Registered problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier uniform-class criterion](UniformClassQuotients.md)

## A bounded number of exceptional primes

Let $N$ count the negative fundamental discriminants $D$ with $|D|\le X$, and let $\mathbb E_D$ assign them equal weight. Write $A_D$ for the ideal class group, $V_D=A_D/3A_D$, $r_D=\dim_{\mathbf F_3} V_D$ and $T_D=3^{r_D}$. For $v\in V_D$ the residual rank is $\dim(V_D/\langle v\rangle)$. Define two probability distributions on the nonnegative integers.

- $Q_X$ samples $D$ and then a uniform $v\in V_D$. Its conditional probabilities $m_{D,s}$ at a given field are $1/T_D$ at $s=r_D$ and, if $r_D>0$, $1-1/T_D$ at $s=r_D-1$.
- $W_{q,X}$ samples only the fields in which $q$ splits, giving each equal weight, and uses the actual class of an ideal above $q$. When this sample is empty, assign any probability distribution.

For $0<\delta<1/7$,

$$
\sum_{\substack{5\le q\le X^{1/7-\delta}\\q\ {\rm prime}}}
 d_{\rm TV}(W_{q,X},Q_X)^2 \ll_\delta 1 .
$$

Here total variation, $d_{\rm TV}$, is half the sum of the absolute differences between the probabilities at all ranks. Consequently at most $O_\delta(\epsilon^{-2})$ primes in this range can have distance greater than $\epsilon>0$. For **any** subset of $m$ such primes the average distance is $O_\delta(m^{-1/2})$, even when the subset is chosen after inspecting the counts.

### The cubic splitting estimate

Choose any real, even function $f_D$ on $V_D$ in each field. Write $\bar f_D$ and $\operatorname{Var}_D(f_D)$ for its uniform mean and variance. At a split $q$, write $v_q$ for either ideal class modulo 3. Put $Z_q=\mathbb E_D[{\bf1}_{q\ {\rm split}}(f_D(v_q)-\bar f_D)]$. With $5\le q\le Y\le X^{1/7-\delta}$, the uniform bound is

$$
\sum_q Z_q^2\ \le\ (1/4+o_\delta(1))\,\mathbb E_D\operatorname{Var}_D(f_D).
$$

To see this, give the primes arbitrary real weights $w_q$. In each $V_D$ form the signed measure $\nu_D=\sum_{q\ {\rm split}}w_q(\delta_{v_q}+\delta_{-v_q})/2$ with total mass $h_D$. In the cubic fields $F$ of negative fundamental discriminant set $z_q(F)=1$ for total splitting, $-1/2$ for inertia of degree three and zero otherwise. Character orthogonality and Hasse's correspondence give

$$
\mathbb E_D\,T_D\sum_{v\in V_D}(\nu_D(v)-h_D/T_D)^2
=\sum_{q,t}w_q w_t G_{qt},\qquad
G_{qt}=\frac{2}{N}\sum_F z_q(F)z_t(F).
$$

Indeed each pair of nontrivial inverse characters of $V_D$ gives one cubic field with discriminant $D$. The average of the character on the two orientations is precisely the displayed score when $q$ splits in the quadratic field. Centering removes the trivial character. [Field-by-field Fourier identity](ThreePrimeClassDistribution.md) · [Cubic correspondence, equations (2) and (3)](https://arxiv.org/pdf/2107.12819#page=1)

Bhargava, Taniguchi and Thorne's Theorem 1.3 permits the ordinary restriction of no total ramification everywhere and the two specified splitting tests. After that restriction the two local primary masses in the score are $q/(6(q+1))$ and $q/(3(q+1))$. At different primes their products give zero in the signed sum. On the diagonal their squared scores give $q/(4(q+1))$. The overall primary normalization is $1+O(X^{-1/2})$, since the cubic count has leading coefficient half that of $N$. The normalized local secondary masses are positive and sum to one, so the secondary contribution in each entry is $O(X^{-1/6})$. The two-prime error per entry is $O_\eta(X^{-1/3+\eta}Y^{4/3})$ for every $\eta>0$. At a repeated prime a single local condition suffices. The inclusive integer cutoff is obtained by applying the strict-cutoff theorem at $X+1/2$ for integer $X$. [Counting theorem, error factors and Table 1](https://arxiv.org/pdf/2107.12819#page=2)

Since $(\sum|w_q|)^2\le\pi(Y)\sum w_q^2$, the errors in the quadratic form are bounded by

$$
O_\eta\!\left(X^{-1/2}
  +Y X^{-1/6}+X^{-1/3+\eta}Y^{7/3}\right)\sum_q w_q^2.
$$

This is $o_\delta(1)\sum w_q^2$ for sufficiently small $\eta$. Pair $\nu_D-h_D/T_D$ with $f_D-\bar f_D$. Cauchy–Schwarz on all pairs $(D,v)$, with reciprocal factors $T_D$ and $1/T_D$, bounds $(\sum w_q Z_q)^2$ by the product of the mean variance and the displayed quadratic form. Taking $w_q=Z_q$ gives the estimate, including the case where every $Z_q$ vanishes. [Finite transpose inequality in Lean](LocalizedPrimeRanks.lean)

### From centered classes to complete rank histograms

For each odd $q$, the periodic function of positive integers
$H_q(m)=2{\bf1}_{(\frac{-m}{q})=1}-(1-1/q)$ has mean zero and absolute value at most two. Distinct $H_q,H_t$ have zero product mean over a full period $qt$. The incomplete period costs $O(qt)$. The sum of their squares through $X$ is $O(X)$ on the diagonal. For real weights $w_q$, expand the square over **all** $m\le X$ to obtain $O(X+Y^3)\sum w_q^2$. Restricting this nonnegative square to $m=|D|$ and dividing by $N\asymp X$ gives $O(1)\sum w_q^2$ in the stated range. By Cauchy–Schwarz and the same transpose argument, for any real field weights $b_D$,

$$
\sum_q |\mathbb E_D H_q(|D|)b_D|^2\ll\mathbb E_D b_D^2 .
$$

Let $f_D(v)$ indicate residual rank $s$. Its uniform mean is $m_{D,s}$. Write $Q_s=\mathbb E_Dm_{D,s}$, and let $U_{q,s}=2\mathbb E_D[{\bf1}_{q\ {\rm split}} f_D(v_q)]$. The exact identity is

$$
 U_{q,s}-Q_s=2Z_{q,s}+\mathbb E_D H_q(|D|)m_{D,s}-Q_s/q .
$$

Square, sum over $q$ and use $\sum q^{-2}<\infty$. The upper bound is a constant times $\mathbb E_D m_{D,s}$, since $0\le m_{D,s}\le1$. Multiply by $3^s$ and sum over every rank. The sum on the right is at most a constant times $\mathbb E_D3^{r_D}$, which tends to two by Davenport–Heilbronn. Cauchy–Schwarz with reciprocal weights $3^{-s}$ and $3^s$ now bounds $\sum_q\|U_q-Q_X\|_1^2$, because $\sum_s3^{-s}=3/2$. Finally $U_q=a_q W_{q,X}$ with $a_q=2\Pr_D(q\ {\rm splits})$. Its mass difference $|a_q-1|$ is at most $\|U_q-Q_X\|_1$. Thus $d_{\rm TV}(W_{q,X},Q_X)\le\|U_q-Q_X\|_1$, also for an empty sample. This proves the bound simultaneously at all ranks. [Davenport–Heilbronn mean, Theorem 1.2](https://arxiv.org/pdf/2107.12819#page=1) · [Weighted histogram inequality in Lean](LocalizedPrimeRanks.lean)

## A signed arithmetic comparison that can already be decided

For a split $q$, let $J_q(D)=3^{\dim(V_D/\langle v_q\rangle)}$, the number of residual classes killed by 3. Conditional on the same field, the uniform-mark mean is $(T_D+2)/3$. Averaging over the fields split at $q$, the actual prime gives a **strictly smaller** mean for every $5\le q\le X^{1/6-\delta}$ once $X$ is sufficiently large, for each fixed $0<\delta<1/6$.

Indeed $J_q=T_D/3+(2T_D/3){\bf1}_{v_q=0}$. Let $\beta>0$ be the absolute secondary coefficient in $\mathbb E_D(T_D-1)=1-\beta X^{-1/6}+O_\eta(X^{-1/3+\eta})$. For $t=q^{-1/3}$ put $b_q=t(1+t)/(2((1+t)(1+t^2)+t^3(1+t)^2))$. The one-prime character identity and the uniform local counting error give

$$
\mathbb E_D {\bf1}_{q\ {\rm split}}\left(J_q(D)-\frac{T_D+2}{3}\right)
=-\frac{2\beta}{3}\, b_q X^{-1/6}
  +O_\eta(X^{-1/3+\eta}q^{2/3}).
$$

The left side equals $4/(3N)$ times the sum of $z_q(F)$ over the cubic fields. The primary signed local mass vanishes. In the secondary local table, subtracting half the inert mass from the fully split mass yields numerator $t(1+t)/2$. Dividing by the local mass excluding total ramification gives $b_q$. It satisfies $b_q\asymp q^{-1/3}$. The ratio of the error bound to the magnitude of the main term is $O_\eta(X^{-1/6+\eta}q)$, which tends uniformly to zero in the claimed range when $\eta<\delta$. Dividing by the positive split proportion preserves the sign. This determines the direction of the finite-cutoff bias for an unbounded statistic. Its size tends to zero, consistent with the limiting rank test. [Cubic local factors](https://arxiv.org/pdf/2107.12819#page=3) · [Single-prime character identity](ThreePrimeClassDistribution.md)

## The remaining rank comparison in terms of cubic fields

At a split $q$, count the cubic fields of discriminant $D$ in which $q$ splits completely. Call that count $b_q(D)$. An index-three subgroup contributes exactly when it contains $v_q$. Counting the hyperplanes through $v_q$ gives $1+2b_q(D)=3^{\dim(V_D/\langle v_q\rangle)}$. Thus $W_{q,X}$ can be computed using discriminants and cubic splitting alone. Keep the split quadratic discriminants with $b_q(D)=0$ because they supply the rank-zero bin.

Let $C_X$ be the ordinary probability distribution of the 3-class rank among all complex cubic fields of fundamental discriminant through $X$, counting each field once. For any growing set $S_X$ of primes in the stated range, the **3-rank part of the registered conjecture** holds if and only if

$$
\frac1{|S_X|}\sum_{q\in S_X}d_{\rm TV}(W_{q,X},C_X)\longrightarrow0.
$$

The absolute difference between the left side and $d_{\rm TV}(Q_X,C_X)$ is $O_\delta(|S_X|^{-1/2})$. To check the equivalence, let $P_s$ be the quadratic 3-rank frequencies and $N_3$ the total cubic count. Hasse and Gerth give $L_s=(2N_3/N)C_X(s)=(3^{s+1}-1)P_{s+1}$, with $2N_3/N\to1$. Subtraction of the two terms making up $Q_s$ gives

$$
 L_s-Q_s=\frac{(3^{s+1}-1)^2}{3^{s+1}}
 \left(P_{s+1}-\frac{3P_s}{(3^{s+1}-1)^2}\right).
$$

The adjacent comparisons determine the normalized rank law because Davenport–Heilbronn controls its tail. Conversely, under that rank law $Q_X$ converges to the rank law after one mark, a probability distribution. The difference identity gives the same coordinate limits for $C_X$. Convergence to a probability distribution on the nonnegative integers implies convergence in total variation. Proving the cubic comparison above is the remaining arithmetic task at the rank level. [Adjacent-rank criterion](AdjacentRankBalances.md) · [Gerth, Theorem 3.4](https://bibliotekanauki.pl/articles/1393414.pdf) · [Exact difference checked in Lean](UniformClassQuotients.lean)

### A sharp bound for the error in the original rank law

The size of the comparison error controls the distance from the predicted quadratic rank law at **each finite cutoff**. This gives an error bar before either histogram has reached a limit.

For any odd prime $p$ let $\pi$ be the Cohen–Lenstra rank law, so $\pi_0=\prod_{j\ge1}(1-p^{-j})$ and $\pi_{k+1}/\pi_k=a_k=p/(p^{k+1}-1)^2$. For an observed rank law $P$, let $Q$ be the rank law after one uniform mark and put $L_k=(p^{k+1}-1)P_{k+1}$. Then

$$
d_{\rm TV}(P,\pi)\le(1-\pi_0)\sum_{k\ge0}|L_k-Q_k|.
$$

The coefficient $1-\pi_0$ is best possible. At $p=3$, $L=(2N_3/N)C_X$ for the actual cubic fields. In particular the bound is at most $(1-\pi_0)(|2N_3/N-1|+2d_{\rm TV}(C_X,Q_X))$. The preceding prime estimate allows the second distance to be estimated from any growing set of small primes.

To check the bound, set $q=p^{k+1}$, $u_k=q/(q-1)^2$ and $d_k=P_{k+1}-a_k P_k$. The identity $d_k=u_k(L_k-Q_k)$ follows from the two possible ranks after a uniform mark. Divide the recurrence by $\pi_{k+1}$ and telescope. Write $H_{k+1}=\sum_{j>k}\pi_j/\pi_{k+1}$. After summing the resulting formula over $j$ to eliminate the unknown initial value $P_0$, one gets the signed measure identity

$$
P-\pi=\sum_{k\ge0}d_k H_{k+1}\big(\pi(\,\cdot\mid j>k)-\pi\big).
$$

Indeed the coordinate formula before eliminating $P_0$ is $P_j=(P_0/\pi_0)\pi_j+\sum_{k<j} d_k\pi_j/\pi_{k+1}$. Absolute convergence follows because $\sum|d_k|\le1+a_0$ and $H_{k+1}$ is bounded because the adjacent model ratios decrease. The distance from $\pi$ to its own conditional tail law is exactly $\pi([0,k])$. Thus the coefficient on $|L_k-Q_k|$ is at most $u_k H_{k+1}\pi([0,k])$. At $k=0$ this equals $1-\pi_0$, since $u_0=a_0$. For $k\ge1$, $u_k<2/p^2$ and $H_{k+1}\le4/3$ because all subsequent model ratios are below $1/4$. The coefficient is less than $8/(3p^2)<1/p\le1-\pi_0$. Equality holds for $P$ concentrated at zero, and also for every mixture of that law with $\pi$. [Rank normalization](RankWeightNormalization.lean) · [Scaling and finite telescoping in Lean](LocalizedPrimeRanks.lean)

| Discriminant cutoff | Measured $d_{\rm TV}(C_X,Q_X)$ | Actual $d_{\rm TV}(P,\pi)$ | Upper bound from the signed comparison |
| ---: | ---: | ---: | ---: |
| 10,000 | 0.08920043 | 0.09777731 | 0.132843949 |
| 40,000 | 0.06480802 | 0.07581142 | 0.104397709 |
| $2^{40}$ | 0.00419556 | 0.00363134 | 0.005908304 |

The last row uses Mosunov and Jacobson's census of **334,211,458,670** fields with $|D|<2^{40}$, together with Mosunov's rank-summary table. In this family $2N_3/N=164861196876/167105729335$. The rank-two summary count is 6,260,628,955 in both the thesis summary and the paper. The last column rounds upward. At this cutoff it bounds the error of **any collection of 3-ranks** by 0.591 percentage points. This is a finite population result. The script uses rational bounds on $\pi_0$ and also checks the recurrence on 765 finite distributions. [Published census, Tables 7–9](https://arxiv.org/pdf/1502.07953#page=17) · [Thesis and rank totals](LargeRankCensus.md) · [Exact reproduction](check-cubic-rank-stability.py)

### One direction of comparison suffices at 3

There is a smaller arithmetic obligation. It suffices to show, for every fixed $k$, that $\liminf_{X\to\infty}(L_k-Q_k)\ge0$. Here $L_k$ is the doubled count of cubic fields of rank $k$ per quadratic field. A pointwise lower comparison of those counts already forces the entire rank law.

More precisely put $\lambda=\sum L_k$ and let $R\ge1$. The positive part of a real number $x$ is $x_+=\max(x,0)$. The finite-cutoff certificate is

$$
d_{\rm TV}(P,\pi)\ \le\ (1-\pi_0)
\left[\lambda-1+2\sum_{k<R}(Q_k-L_k)_+
                  +\frac{2\lambda}{p(p^R-1)}\right].
$$

Indeed $\sum|L_k-Q_k|=\lambda-1+2\sum(Q_k-L_k)_+$. The missing tail is at most $Q([R,\infty))$. Under one uniform mark the residual mean of $p^k-1$ is exactly $\lambda/p$, by counting the nontrivial maps to $C_p$ that kill the mark. Markov's inequality gives the final term. At $p=3$, Davenport–Heilbronn gives $\lambda\to1$. First let $X$ grow for each fixed $R$, then increase $R$. This proves sufficiency. The rank law also implies the pointwise comparisons by the adjacent-rank identity. The certificate and the exact marked mean are checked on all 765 finite test laws. [Marked mean identity](UniformClassQuotients.md) · [Exact checks](check-cubic-rank-stability.py)

The direction matters. For an abstract law put mass $1/(p^m-1)$ at rank $m$ and the rest at zero. Its value of $\lambda$ is exactly one. For every fixed $k$, it satisfies $\limsup_{m\to\infty}(L_k-Q_k)\le0$. Its source distribution tends to a point mass at zero. This exhibits the information lost when only the opposite pointwise comparison is known.

## A test for the exact group at any odd prime

Fix an odd prime $p$ and a finite abelian $p$-group $B$. Write $Q_X(B)$ for the probability that the $p$-class group modulo a uniform element is isomorphic to $B$. Write $W_{q,X}(B)$ for the corresponding frequency in the fields split at $q$, using a prime ideal above $q$. This is the $p$-part of the class group of the ring obtained by allowing denominators at $q$. Take $q$ uniformly from the primes in $(Y,2Y]$, for example $Y=X^{1/10}$. Then unconditionally

$$
\mathbb E_q |W_{q,X}(B)-Q_X(B)|^2\longrightarrow0 .
$$

Here the test sees the lengths of cyclic factors. To prove it, let $s$ be the rank of $B$ and choose $n\ge1$ with $p^{n-1}B=0$. A group $G$ satisfies $G/p^nG\simeq B$ exactly when $G\simeq B$ because any cyclic factor of order at least $p^n$ would survive truncation with order $p^n$. Killing one element drops the rank by at most one. Hence only fields whose $p$-class group $A$ has rank at most $s+1$ can contribute. In each such field the test factors through $A/p^nA$, of size at most $p^{n(s+1)}$. There are only finitely many possible types of this quotient, regardless of how large the original class number is.

Group these fields by quotient type. For a type $G$, the corresponding unramified extension has Galois group $G\rtimes C_2$ over $\mathbf Q$, with inversion as the involution. Use the conjugacy-invariant indicator of rotations $v$ with $G/\langle v\rangle\simeq B$. Set the indicator to zero on reflections and at ramification. The uniform group mean is half the uniform-element probability. The pair-of-fields estimate for each family of $N_G>0$ fields bounds the squared error of its prime average across fields, averaged over $q$, by $O_{G,\eta}(e^{-c\sqrt{\log Y}}+X^\eta/N_G)$. This holds once $Y$ exceeds a fixed power of $\log X$. Multiply by $(N_G/N)^2$, sum the finitely many types, and take $\eta=1/2$. The total error tends to zero. Apply the same argument to the quadratic splitting indicator on all fields. Its sample proportion tends to $1/2$ in mean square over primes. Dividing on the event where this proportion is at least $1/4$, and bounding the complementary event by its probability, proves the displayed claim. [Pair-of-fields estimate and exceptional subfield count](TypicalPrimeQuotients.md) · [Lemke Oliver and Smith, Theorem 1.9 and Proposition 1.10](https://arxiv.org/html/2405.08383v1)

The uniform-class inverse criterion therefore gives an equivalent form of the **exact conjecture at $p$**. For every $B$, the mean of $W_{q,X}(B)$ over $X^{1/10}<q\le2X^{1/10}$ must tend to

$$
\frac{\prod_{j\ge2}(1-p^{-j})}{|B|\,|\operatorname{Aut} B|}.
$$

Convergence of the same frequencies in prime probability to this constant is equivalent as well. The exponent $1/10$ is a convenient common choice. The prime-averaged frequencies themselves still need to be evaluated. [Proof of the inverse criterion](UniformClassQuotients.md) · [Wood's moment uniqueness theorem](https://arxiv.org/pdf/1504.04391#page=9)

## Independent finite checks

| Absolute discriminant cutoff | Quadratic fields | Cubic fields | Split pairs $(D,q)$ verified | Sum of squared prime TV distances |
| ---: | ---: | ---: | ---: | ---: |
| 10,000 | 3,043 | 1,062 | 33,705 | 0.0226053 |
| 40,000 | 12,160 | 4,637 | 134,475 | 0.0120509 |

Both runs use the 23 primes from 5 through 97 to check the finite identities. The largest primes in both runs exceed the asymptotic range at these cutoffs. The computation compares the cubic splitting count with the actual ideal-class coordinates in each split pair. It also reconstructs all 529 entries of the prime Gram matrix independently from quadratic ideal classes and tests the covariance inequality over the rationals. At $X=40{,}000$, $q=5$ splits in 5,073 fields. Their residual ranks $0,1,2$ occur 4,603, 468 and 2 times. The uniform-mark rank-zero probability is $31913/36480$. The rank-zero proportion of cubic fields is $4357/4637$. These numbers measure different distributions at the same cutoff. [Runnable PARI/GP calculation](check-localized-prime-ranks.gp)

At the same cutoff the actual mean residual 3-torsion for $q=5$ is $(4603+3\cdot468+9\cdot2)/5073=6025/5073$. It lies below the uniform-class mean on those same 5,073 fields by $1046/(3\cdot5073)$. Summing twice the integer cubic traces $2z_q(F)$ independently gives the signed numerator $-1046$. This comparison keeps the underlying fields fixed.

For the full group test, the program certifies all 3,650 quadratic class groups through 12,000. For each split pair at $q=5,11,17,31$ it computes the quotient by Smith normal form and independently counts classes modulo $p^j$, allowing for the order of the prime class at each level. The results agree on 100,395 tests of five target types at $p=3,5,7$, including noncyclic targets. [Full group computation](check-localized-prime-ranks.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex, supplied the transpose argument for these field-dependent tests, the simultaneous rank estimate, the sharp reconstruction bound, the uniform signed comparison and the truncation argument for the full group. The counting, class-field and uniqueness inputs and the large census are due to the authors credited above. The Lean file verifies the two finite inequalities and the two rank reconstruction identities. The applications to number fields and the sharp constant are written deductions.
