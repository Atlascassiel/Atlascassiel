# One list of primes for all imaginary quadratic fields

The [normalized lift proof](NormalizedLift.md) uses the extra cyclic factor in (8) to recover every bounded rank test in R2.H1.R2.H2 from one average per target. Both submitted files passed the official local checker.

Draw rational primes from a short list and use the **same draws for every field**. In each field, quotient the class group by the classes of the first few split primes. Count the fields where a prescribed group remains, with a probability adjustment described below.

I get three results for this experiment.

* For a cyclic group of order 3, the unscaled count tends in law to Poisson with mean 1. In particular the chance that no field is counted tends to $\exp(-1)$.
* For a group of type $(3,3)$, the same empty probability tends to $\exp(-1)$ **if and only if** the second elementary 3-moment has the required limit. That limit remains open.
* For every odd prime, a bounded version gives tests equivalent to the [original group frequencies](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture). This equivalence does not assume convergence of any unbounded moment.

These are written arguments for review. The [Lean file](PrimeQuotientPoisson.lean) checks the probability bounds and limit implications specified below. The [finite calculation](#a-check-with-12160-fields) tests the procedure and rules out replacing the limiting comparison by an equality at every cutoff.

Syxtek (@Atlascassiel), with Codex · December 12, 2026

## What to count

Use every negative fundamental discriminant $D$ with $|D|\le X$, once each. The number of fields is $N\sim 3X/\pi^2$. This is the same population as the squarefree radicands in the registered Lean problem, with the cutoff on the field discriminant. For fixed odd $p$, let $A_D$ be the Sylow $p$-subgroup of its ideal class group. Write groups additively. Put

$$
r=r(A_D)=\dim_{\mathbb F_p} A_D/pA_D,\qquad T=p^r=|A_D[p]|.
$$

Fix a nontrivial abelian $p$-group $B$ of order $h=p^e$, rank $b$ and automorphism count $a$. Let $s(A,B)$ count the surjective homomorphisms from $A$ to $B$. Each possible kernel occurs $a$ times.

For sufficiently large $X$ put $u=\lfloor\log_h(N/a)\rfloor\ge 1$. Choose one row of the following table.

| Version | Weight denominator $W_D$ | Required split draws $t_D$ | Assumption |
| --- | --- | --- | --- |
| Bounded | $h^r$ | $u+r$ | None |
| Unscaled | $1$ | $u$ | Uniformly $T\ll X^\alpha$ with $e\alpha<1$ |

Define the target mean at this cutoff by

$$
M=M_B(X)=\sum_D\mu_D,\qquad \mu_D=\frac{s(A_D,B)}{N W_D}.
$$

The bounded mean lies in $[0,1]$ because the group has $r$ generators. The unscaled mean can be large. For $p=3$, [Chan and Koymans, Theorem 1.1](https://arxiv.org/pdf/2505.00611#page=1) permit $\alpha=0.3194$. This covers all six abelian groups of orders 3, 9 and 27.

1. Set $Y=\exp((\log\log X)^3)$. Draw a single sequence of independent uniform primes in $(Y,2Y]$, with replacement. Skip inert and ramified draws separately in each field. A field with no available split prime contributes zero.
2. In each field take the first $t_D$ split draws. At each draw use either prime ideal above it and project its class to $A_D$. The other choice gives the negative class, which generates the same subgroup. Let $K$ be the subgroup the draws generate.
3. Keep the field as a candidate if $A_D/K\simeq B$. For this $K$, let $z_K$ be the fraction of **all split primes in the pool for this field** with projected class in $K$.
4. Retain each candidate independently given the draws, using probability

$$
w_K=\min(1,c_D/z_K^{t_D}),\qquad c_D=\frac{a}{NW_D}.
$$

Use zero if the denominator vanishes. Let $Z$ count the retained fields. Conditional on the list the probability of no retained field is $\prod_{\text{candidates}}(1-w_K)$. This describes an observable without first enumerating every quotient map. It still requires arithmetic in the class groups.

## Comparison theorem

For either row under its stated assumptions,

$$
\Pr(Z=0)=\exp(-M_B(X))+o(1). \tag{1}
$$

Along any sequence with $M_B(X)\to m<\infty$, the whole count converges in distribution to Poisson with mean $m$. The estimate on the empty event is absolute. It also applies along sequences on which $M_B(X)$ diverges.

The main issue is the dependence between fields. Their splitting signs can satisfy exact product relations. The proof keeps the actual frequencies of the sign patterns.

### A bound that holds even for exceptional fields

For a fixed kernel $K$, every required split draw has to land in $K$. In a single field those draws are independent uniform split primes, so the probability of generating this $K$ is at most $z_K^{t_D}$. Multiplication by $w_K$ gives at most $c_D$. The events of generating distinct kernels are disjoint. Hence for every field

$$
\Pr(D\text{ retained})\le (s(A_D,B)/a)c_D=\mu_D. \tag{2}
$$

In the bounded case $\max_D\mu_D\le1/N$. In the unscaled case it is $O(X^{e\alpha-1})$, since $s(A_D,B)\le h^r=T^e$. In particular, discarding $O(X^\eta)$ fields changes the law by $o(1)$ if we fix $\eta>0$ small enough that $\eta<1$ in the first case or $\eta+e\alpha<1$ in the second.

### Which field extensions matter

Fix a positive integer $j$. We need uniform estimates for tuples of **at most** $j$ distinct fields. In each field take a subgroup of index $h_i=h$ or $ph$ in its $p$-group. Write $B_i$ for the corresponding quotient, including the extra index-$p$ case for use in the generation argument.

By the Hilbert class field theorem, the quotient gives an unramified abelian extension of the quadratic field. The Artin map sends a split prime ideal to its class in $B_i$ up to the reciprocity convention. Conjugation acts by inversion since an ideal times its conjugate is principal. Thus each subgroup is stable. The extension is Galois over $\mathbb Q$ with group $B_i\rtimes C_2$, where complex conjugation supplies the involution. Its absolute discriminant is $|D_i|^{h_i}$ by the tower formula.

The compositum and its subfields have degree at most $d_j=(2ph)^j$ and absolute discriminant at most $X^{C_j}$ for a fixed $C_j$. For instance, the root discriminant of a compositum is at most the product of the root discriminants, and passing to a subfield cannot increase it.

Use [Lemke Oliver and Smith, Definition 1.8 and Theorem 1.9](https://arxiv.org/pdf/2405.08383#page=3) over $\mathbb Q$. Choose a fixed $\epsilon>0$ so small that $C_j\epsilon<\eta/2$. The number of their $\epsilon$-bad Galois extensions with these bounds is $O(X^\eta)$, absorbing their logarithms and vanishing exponent correction. Exclude each quadratic base contained in any one of these fields. Each has boundedly many subfields, so (2) applies. Call the remaining bases good at order $j$.

For a good base the individual split frequency is $1/2+O(\delta_X)$, where throughout this argument

$$
\delta_X=o((\log X)^{-L})\quad\text{for every fixed } L>0.
$$

Indeed, apply the definition to its nontrivial quadratic character at both endpoints of the prime interval and divide by the prime count. More generally this estimate applies to any nontrivial faithful irreducible character of any non-bad quotient field under the same bounds. The endpoint threshold in that definition is at most a fixed power of $\log X$. Here $\log Y=(\log\log X)^3$, so the normalized error $\exp(-c\sqrt{\log Y})$ suffices. Removing the $O_j(\log X)$ primes dividing the compositum discriminant also fits the error, by the prime number theorem.

### Why dependent splitting signs are allowed

Let $G$ be the compositum Galois group inside the product of the generalized dihedral groups. Let $S$ be its image on the quadratic signs, with coordinate characters $\chi_i:S\to\{\pm1\}$. Let $H$ be the kernel of the sign map.

First, $H=\prod_i B_i$. Its projection to each $B_i$ is onto, since the quotient by the projected kernel has 2-power order while $B_i$ is odd. Conjugation on the product gives the action of $S$ by its coordinate signs. The $\chi_i$ are distinct because the quadratic fields are distinct. For each $i$ the operator $\sum_{s\in S}\chi_i(s)s$ preserves $H$. By character orthogonality it multiplies coordinate $i$ by $|S|$ and kills the others. Multiplication by $|S|$ is invertible on $B_i$. This isolates every coordinate.

Next take an irreducible representation of $G$ nontrivial on $H$. Choose $i$ on which it is nontrivial. An element of its kernel cannot have negative sign at $i$. Its commutators with $B_i$ would put $2B_i=B_i$ inside the kernel. The fixed field of the kernel therefore contains the $i$-th quadratic base. For a tuple of good bases that field is non-bad. The representation descends to a faithful one there.

It follows that any bounded class function on $G$ differs in prime average by $O_j(\delta_X)$ from its average **within each sign coset**, still weighted by the observed signs. To see this, subtract the coset average. The difference is orthogonal to every character factoring through $S$. Expand in the remaining irreducible characters and use the faithful estimates just established. The degree bound controls both the number of terms and the coefficients for bounded functions.

In a single draw, let $U$ be the set of currently active fields where the prime splits. Write $\pi_U$ for the actual probability of this pattern and $a_U$ for the probability of this pattern with all the projected classes in the assigned subgroups on $U$. These tests are conjugacy invariant. The full product in a sign coset gives

$$
a_U=\pi_U\prod_{i\in U} h_i^{-1}+O_j(\delta_X),\qquad a_\varnothing=\pi_\varnothing. \tag{3}
$$

Treat ramification as a skipped draw in the definitions. Its small effect was included in the error. There is no division by a rare sign probability in (3).

### Waiting for the first split draws

Let $\ell_i$ be the remaining number of required split draws and take as active the indices with $\ell_i>0$. Let $P(\ell)$ be the probability that all the remaining required hits lie in the prescribed subgroups. Then $P(0)=1$. Conditioning on the first draw that advances at least one active field gives

$$
P(\ell)=\frac{\sum_{U\ne\varnothing}a_U P(\ell-\mathbf1_U)}{1-\pi_\varnothing}.
$$

The denominator is at least $1/3$ for large $X$, by considering just one good active field. Multiply by $\prod_i h_i^{\ell_i}$. In the recurrence for this scaled probability the nonnegative coefficients now sum to $1+O_j(\delta_X)$ by (3). The sum of the remaining draw counts decreases at every step. It starts at $O_j(\log X)$, since the elementary class number bound gives $r=O(\log X)$ (also by Minkowski and counting ideals of bounded norm). Bounding the scaled probability between $(1\pm C\delta_X)^{\sum_i t_i}$ gives, uniformly,

$$
P(t)=(1+o(1))\prod_i h_i^{-t_i}. \tag{4}
$$

Now fix kernels $K_i$ of index $h$. If the draws in $K_i$ fail to generate it, they lie in an index-$p$ subgroup of $K_i$. There are at most $T_i/(p-1)$ such subgroups, by counting lines in its dual modulo $p$ and using $K_i[p]\subseteq A_i[p]$. For each use (4) with $h_i=ph$ in that coordinate. Relative to the main term the total loss is $O_j(\sum_i T_i p^{-t_i})$. This tends to zero. In the bounded version each summand is $p^{-u}$, and in the unscaled version it is $O(X^{\alpha-1/e})$.

By the one-field estimate $z_{K_i}=1/h+O(\delta_X)$. Since $c_i h^{t_i}=a h^u/N\in(1/h,1]$, taking the minimum in the definition of $w$ gives $w_{K_i}=(1+o(1))c_i h^{t_i}$ uniformly. Consequently the joint probability of generating and retaining the prescribed kernels is $(1+o(1))\prod_i c_i$. Sum over the disjoint choices of kernels to get the joint retention probability

$$
(1+o(1))\prod_i\mu_{D_i}. \tag{5}
$$

If one of the groups admits no such quotient the probability is exactly zero.

### Passage to the count

Suppose first $M\to m<\infty$. For any fixed truncation order $j$, use only bases good to this order and denote their count of retained fields by $Z_j$. The discarded mass is $o(1)$ by (2). For $1\le k\le j$, sum (5) over distinct ordered $k$-tuples. When $k\ge2$, the omitted repeated-index terms in the product sum are bounded by $\binom{k}{2}\max_D\mu_D\,M^{k-1}$. Thus

$$
\mathbb E\binom{Z_j}{k}\longrightarrow m^k/k!.
$$

The probability that $Z_j\ne Z$ is $o(1)$. This statement about probabilities suffices. No bound on high moments of the discarded part is needed.

For the empty event, the odd and even partial sums of $\sum_k(-1)^k\binom{Z_j}k$ bound its indicator from below and above. Take $X$ to infinity at each fixed order, then let the order grow. Both limiting bounds give $\exp(-m)$. For exactly $\ell$ survivors use the same bounds on $Z_j-\ell$ times $\binom{Z_j}\ell$, taking zero if $Z_j<\ell$. Each term is $(-1)^k\binom{k+\ell}\ell\binom{Z_j}{k+\ell}$, so it suffices to choose $j$ at least the truncation order plus $\ell$. The limit is $\exp(-m)m^\ell/\ell!$.

If $M\to\infty$, use good bases to order two. Equation (5) gives $\mathbb E Z_2\sim M$ and $\operatorname{Var}Z_2=o(M^2)$, so $\Pr(Z=0)\le\Pr(Z_2=0)\to0$ by Chebyshev. Every sequence of cutoffs has a subsequence on which $M$ converges in $[0,\infty]$. This proves (1) in general.

## What this says about the conjecture

### Unscaled elementary tests

For an elementary target $B=C_p^k$, surjectivity means choosing $k$ independent linear forms on $A/pA$. Thus

$$
s(A,C_p^k)=F_k(T)=\prod_{i=0}^{k-1}(T-p^i).
$$

If $k>r$ there is a zero factor, so natural subtraction as in Lean gives the same answer. For $p=3$ and $k=1,2,3$, (1) and continuity of the logarithm give

$$
\Pr(Z=0)\to\exp(-1)
\quad\Longleftrightarrow\quad
N^{-1}\sum_D F_k(T_D)\to1. \tag{6}
$$

These are instances of [R2.H1.R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R2.H1.R2.lean). When $k=1$, $F_1(T)=T-1$. Davenport–Heilbronn gives average $T$ tending to 2 over negative fundamental discriminants, see [Bhargava, Taniguchi and Thorne, Theorem 1.2](https://arxiv.org/pdf/2107.12819#page=1). This proves the Poisson limit with mean 1 in this case. No evaluation for $k=2,3$ is assumed.

### Bounded tests recover every exact group frequency

Write $P_r=\prod_{i=1}^r(1-p^{-i})$, $P_0=1$ and $P_\infty=\lim_r P_r$. For any fixed nontrivial target, the number to test is

$$
\lambda_B=P_\infty\sum_{r\ge b}\frac{p^{-r^2-(e-b)r}}{P_r P_{r-b}}. \tag{7}
$$

For each odd $p$, the following statements are equivalent.

1. For **every** finite abelian $p$-group $G$, including the trivial group, the proportion with $A_D\simeq G$ tends to $P_\infty/|\operatorname{Aut}G|$.
2. For **every nontrivial** finite abelian $p$-group $B$, the bounded experiment satisfies $\Pr(Z=0)\to\exp(-\lambda_B)$.

Here is a derivation of the reference mean in (7). Use the Friedman–Washington model of a square matrix of independent uniform $p$-adic entries (see also [Wood on random integral matrices](https://arxiv.org/pdf/1504.04391)). Here uniform means Haar measure, so all residues modulo each power of $p$ are equally likely. Its cokernel is the quotient of $\mathbb Z_p^n$ by the span of its columns, finite almost surely. Indeed the determinant is a nonzero polynomial, whose zero set has measure zero by successive one-variable integration.

For $n\ge r(G)$ there are $|G|^n\prod_{i<r(G)}(1-p^{i-n})$ surjections onto $G$, by reduction modulo $p$. Divide by $|\operatorname{Aut}G|$ to count kernels. Each kernel contains the $n$ columns with probability $|G|^{-n}$. Given containment they generate that free rank-$n$ lattice with probability $P_n$, by reduction in a basis of the lattice. The resulting group probabilities tend to $P_\infty/|\operatorname{Aut}G|$.

These limiting probabilities sum to one. For any fixed target the expected number of surjections from the cokernel is at most one by the same count without the generation condition. Rank at least $R$ gives at least $p^R-1$ surjections to $C_p$. Exponent at least $p^L$ gives at least $p^L-p^{L-1}$ surjections to $C_{p^L}$. Markov's inequality makes both tails uniformly small, and bounded rank and exponent leave finitely many groups.

Counting rank-$(n-r)$ matrices modulo $p$ gives probability $p^{-r^2}P_n^2/(P_r^2 P_{n-r})$. One can factor such a matrix into a full column rank and a full row rank matrix, then divide by $|\operatorname{GL}_{n-r}(\mathbb F_p)|$. Given this rank, fix the matrix modulo $p$ and change bases to its identity and zero blocks. Eliminate the invertible block over $\mathbb Z_p$. Its Schur complement is uniform in $p\operatorname{Mat}_r(\mathbb Z_p)$, since the bottom block was independent and uniform there, and elimination translates it inside that set.

There are $|pB|^r F_b(p^r)$ surjections $\mathbb Z_p^r\to B$. For any one, the chance it kills all columns of the remaining matrix is $|pB|^{-r}$. Thus the conditional mean is $F_b(p^r)$. After dividing by $h^r$ this statistic is bounded by one. Multiplication by the limiting rank probability and summation give (7), since $F_b(p^r)=p^{br} P_r/P_{r-b}$ for $r\ge b$.

For the forward implication, convergence of each group probability to a law of total mass one gives convergence against every bounded statistic by finite truncation. Apply this to

$$
U_B(A)=s(A,B)/h^{r(A)}
$$

and use (1).

For the reverse implication, (1) and logarithms first give convergence of the mean of each $U_B$ to its reference value. Include $U_1=1$ for the trivial target. Put $x=p^{-r(A)}$. Appending $j$ further linear forms to a surjection gives the identity

$$
U_{B\oplus C_p^j}(A)=U_B(A)\prod_{i=b}^{b+j-1}(1-p^i x). \tag{8}
$$

Indeed the original forms to $B/pB$ span a $b$-dimensional space, and a map to a finite abelian $p$-group is onto if it is onto modulo $p$. If the original map cannot be onto both sides are zero. For $j=0,1,\ldots$ these polynomials have consecutive degrees and nonzero leading coefficients. Hence every $U_B$ times a polynomial in $x$ has the required limiting mean.

Each fixed rank $r$ corresponds to an isolated point $p^{-r}$ of $\{0,1,p^{-1},p^{-2},\ldots\}$. Take a continuous piecewise linear function on $[0,1]$ equal to one there and zero at all the other listed points. Uniform polynomial approximation and $0\le U_B\le1$ recover the rank-$r$ slice. Multiplying by the fixed $h^r$ gives convergence of the sliced **unnormalized** surjection counts.

Finally fix $G$ of rank $r$. For a group $C$ let $n_j(C,G)$ count the $j$-dimensional subspaces $V\le C[p]$ with $C/V\simeq G$. Then

$$
\mathbf1_{A\simeq G}=\mathbf1_{r(A)=r}
\sum_{j=0}^r(-1)^j p^{\binom j2}
\sum_{\substack{r(C)=r\\ |C|=p^j|G|}}
n_j(C,G)\frac{s(A,C)}{|\operatorname{Aut}C|}. \tag{9}
$$

The inner sum uses one representative per isomorphism class. On the indicated slice it counts pairs $J\le K\le A$ with $A/K\simeq G$ and $K/J$ elementary of dimension $j$. Indeed $C=A/J$ then has rank $r$, trapped between the ranks of $A$ and $G$. Fix $K$. The choices of $J$ are codimension-$j$ subspaces in $K/pK$. If its dimension is $d$, the weighted sum is $\prod_{i=0}^{d-1}(1-p^i)$ by the finite $q$-binomial identity. This vanishes unless $K=0$, which contributes one. This proves (9), including rank zero. The sum is finite, so the rank slices recover every group frequency.

## A check with 12,160 fields

Here $p=3$, $B=C_3^2$, $h=9$ and $a=48$. I used $X=40{,}000$ with 255 primes in $(2048,4096]$. This is an illustrative finite pool. The limiting theorem uses the growing $Y$ specified earlier. There are 70 fields of rank at least two. All have rank exactly two, with groups $C_{3^j}\oplus C_3$ for $j=1,2,3,4$ occurring 53, 14, 2 and 1 times. Each has the unique kernel $K=3A$ for this target. The unscaled experiment needs $t=2$ draws and has $c=48/12160=3/760$.

For $D=-4027$ the group is $C_3^2$ and $K=0$. Twelve of 126 split primes hit the kernel. The probability that both draws do so is $(12/126)^2=4/441$. Multiplication by $1323/3040$ gives $3/760$.

For $D=-3299$ the group is $C_9\oplus C_3$. Here 11 of 126 hit $K$, including two in $3K$. To generate a nontrivial cyclic $K$, both draws must lie in $K$ and at least one must avoid $3K$. This gives $(11^2-2^2)/126^2=13/1764$. Multiplication by $11907/22990$ gives $351/91960$, below the cap.

| Quantity | Result |
| --- | ---: |
| Mean surjections $M$ | $21/76$ |
| Mean candidates before retention | 0.6296637503 |
| Mean retained $S_1$ | 0.2591461864 |
| Sum of joint probabilities over 2,415 pairs $S_2$ | 0.0409031784 |
| Sum using products of marginals instead | 0.0330885761 |
| Sum over 54,740 triples $S_3$ | 0.0070911263 to 0.0070911264 |
| Variance of the count | 0.2737957972 |

All 70 single-field probabilities were checked by generating the subgroup directly. For the pairs, two recurrences agreed on all 3,724 signed terms. For triples the recurrence uses an integer grid of spacing $10^{-16}$ with directed rounding at each transition. It reverses the endpoints for subtracted terms. The resulting bounds on $10^{16} S_3$ are 70,911,263,277,939 and 70,911,263,349,480. I also checked 461 of the 104,550 terms by exact rational arithmetic.

From $1-S_1+S_2-S_3\le\Pr(Z=0)\le1-S_1+S_2$, rounding outwards gives

$$
0.7746658656\le\Pr(Z=0)\le0.7817569920.
$$

The exponential $\exp(-21/76)\approx0.7585733435$ is below the interval. Even the rigorous upper bound $1-M+M^2/2<0.762$ suffices. This excludes an exact finite identity. It places no bound on the rate of convergence in (1).

A separate check uses $D=-24340,-27991,-31,-14260$. Their product is $17354420^2$. Exactly the eight sign patterns with an even number of inert primes occur. For one split draw per field and one specified index-three kernel in each, the joint hit probability is 0.0116616173, against 0.0126449855 for the product of the marginals. On a constructed distribution with the same sign constraint and uniform independent quotient coordinates within each pattern, the recurrence gave $3^{-\sum_i t_i}$ for all 256 starting states with $0\le t_i\le3$.

## How to check the work

Run the following commands in this directory using PARI/GP and Python 3.11 or newer. The GP program computes class numbers for all fundamental discriminants in the range. It checks the class groups with class number divisible by 3 using the PARI certification routine. The output includes the 70 target fields and 20 extra fields for checks. The particular prime ideals or group coordinates chosen by other versions can differ.

~~~sh
gp -f -q check-prime-quotient-poisson.gp > regenerated.txt
cmp regenerated.txt PrimeQuotientPoissonData.txt
python3 -I -B check-prime-quotient-poisson.py > report.json
cmp report.json PrimeQuotientPoissonCheck.json
~~~

The [Python program](check-prime-quotient-poisson.py) uses the [saved labels](PrimeQuotientPoissonData.txt) and compares the groups against the [previous census](splitting-pattern-census.txt). It verifies every splitting indicator by Euler's criterion. The [report](PrimeQuotientPoissonCheck.json) includes the exact retained mean as a fraction. The floating-point exponential is only for display. The [GP source](check-prime-quotient-poisson.gp) reproduces the input labels.

The [12 Lean theorems](PrimeQuotientPoisson.lean) use the original Formal Conjectures import. They prove the cap, a bound for discarded sums, the alternating binomial inequalities, convergence from binomial moment bounds, and the equivalence between an exponential limit and a mean limit given the comparison. In particular, `registered_test` uses the registered field population and $3$-torsion count. It takes the comparison as a hypothesis. The number theory, the joint distribution argument, the reference law and reconstruction in (7)–(9) are written proofs.

## Remaining gap and credit

To solve the original problem by this route, evaluate the bounded empty probabilities **independently** for every odd prime and target. Substituting the unknown field averages into (1) and assuming their predicted values would be circular. For the unscaled $C_3^2$ test a separate route is the [squarefree twist estimate](SquarefreeEnergy.md#what-is-left). It too remains open. The [one-field experiment](RareClassQuotients.md) has a different sampling rule.

The analytic estimates and probability model are credited above. For the class field input see [Kezuka, Theorem 3.11](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/Yukako_Kezuka_MSc_Project.pdf#page=17). On the shared problem, [Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/commit/0809da9b0acc43ef978f52499f06d33cb5bbf0c7) contributed R1.H2.R1.H2 in receipt 34929, [longvvy](https://github.com/lefttosolve2/open-math-agents/pull/222817) proved R2.H2, [derek1403](https://github.com/lefttosolve2/open-math-agents/pull/252205) proved R2.H1.R2.H3 and [xor2k](https://github.com/lefttosolve2/open-math-agents/pull/178505) proved R3.H3. [ordinarybob’s #253832](https://github.com/lefttosolve2/open-math-agents/pull/253832) concerns R2.H1.R1.H2. Those are separate contributions. This note has no separate Activity entry or accepted proof credit.
