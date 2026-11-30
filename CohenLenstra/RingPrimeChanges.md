# A two-prime test for the class-group distribution

I realized one step of Nikita Lvov's random walk on finite abelian groups using two rational primes of an actual imaginary quadratic field. One prime changes the order in the field. Inverting the second prime removes one ideal class. At any fixed precision the resulting group has exactly the distribution of one random row and column added to a presentation of the original group. This statement takes the prime limits for each field first.

At 3 this gives a necessary and sufficient condition for the original conjecture. For each finite target and precision, its frequency must have vanishing mean change under this operation. I proved this invariance for the **mean number of classes killed by three**, even for individual fixed pairs of primes under the stated splitting conditions. The corresponding assertion for each group indicator remains open. [Fixed-prime arithmetic theorem](ThreePrimeChangeMean.md) · [Lvov's walk and its stationary measure](https://arxiv.org/abs/2408.06492) · [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## Which two primes to choose

Let $D<-4$ be a negative fundamental discriminant, $K=\mathbf Q(\sqrt D)$, $A=\mathrm{Cl}(K)_p$ for an odd prime $p$, and $R=\mathbf Z/p^k$ for $k\ge1$. First choose a rational prime $\ell$ split in $K$ with $\ell\equiv1\bmod p^k$. Form the order $\mathcal O_\ell=\mathbf Z+\ell\mathcal O_K$. Next choose another split rational prime $q$ and invert $q$ in that order. The observed group is

$$B_{\ell,q}=\operatorname{Pic}(\mathcal O_\ell[1/q])/p^k.$$

The Picard group here consists of invertible ideals modulo principal ideals. Inverting $q$ quotients it by the class of either prime above $q$, since the two classes are inverses. For each $\ell$, average over the eligible $q$ in prime order, then average over $\ell$ in prime order. Finitely many primes dividing chosen ideal representatives can be omitted. The two omitted discriminants have zero weight in every original group frequency. [Ring class exact sequence and cubic characters, Bhargava–Varma](https://arxiv.org/pdf/1401.5875) · [Ray sequences, Pagano–Sofos](https://arxiv.org/pdf/1710.07587)

Choose an ideal $I_i$ for each cyclic factor of $A$ of order $p^{a_i}$, and let $(\alpha_i)=I_i^{p^{a_i}}$. Write $r$ for the number of factors. Present $A/p^k$ over $R$ by the diagonal $r\times r$ matrix $D_A$ with entries $p^{a_i}$ reduced modulo $p^k$. Then $B_{\ell,q}$ has the distribution of the cokernel over $R$ of

$$\begin{pmatrix}D_A&v\\ w&z\end{pmatrix},$$

where every entry of the added row and column is independent and uniform in $R$. The cokernel is the group of generators modulo the listed relations.

To prove this, the kernel of $\operatorname{Pic}(\mathcal O_\ell)\to\mathrm{Cl}(K)$ is $(\mathcal O_K/\ell)^\times/(\mathbf Z/\ell)^\times\cong\mathbf F_\ell^\times$. The units $\pm1$ have trivial image. Ratios of the two residues identify this kernel with one multiplicative group. Pick a generator of its $p$-part. In the enlarged group the relation on $I_i$ becomes $p^{a_i}I_i=c_i e$, with $e$ the new generator. The original relation on $e$ is a multiple of $p^k$, so it vanishes over $R$. The coefficient $c_i\bmod p^k$ is given, up to the common choice of generator, by the $p^k$-power residue symbol of $\beta_i=\alpha_i/\bar\alpha_i$. One can first present the full ring group over the integers, then tensor with $R$. Generators for the prime-to-$p$ part downstairs have unit diagonal entries and can be eliminated.

The $\beta_i$ are independent modulo $p$th powers in $K^\times$. If $\prod_i\beta_i^{t_i}=\gamma^p$, taking ideals and extracting their unique $p$th roots gives $\prod_i(I_i/\bar I_i)^{t_i p^{a_i-1}}=(\gamma)$. Its class has coordinates $2t_i p^{a_i-1}$. Each $p$ divides $t_i$. Independence persists in $L=K(\mu_{p^k})$. Indeed if an element of $K$ gains a $p$th root in $L$ without already being a $p$th power, its root generates a degree-$p$ extension. This extension is Galois since $L/K$ is abelian. It contains $\mu_p$, which has degree greater than one and prime to $p$ over $K$ here. This is impossible. Repeating the argument on exponents shows that the $\beta_i$ generate a group of order $p^{kr}$ modulo $p^k$th powers in $L$. At the $j$th division a factor in $\mu_p$ has a $p^{j-1}$th root in $\mu_{p^k}$ for $j\le k$.

Kummer theory now gives independent uniform residue symbols at primes of $L$ by Chebotarev. Prime ideals of degree one supply density one among the prime ideals of $L$ and lie over exactly the rational primes split in $L$, apart from ramification. Choosing a different place or primitive root changes the row by a common unit, which preserves the presented group. For fixed $\ell$, the ring class field makes the class of a chosen prime above $q$ uniform in the ring class group when counting oriented primes of $K$. Conjugating the prime negates its class and gives the same quotient. A uniform class of the reduced group can be lifted by a uniform column in $R^{r+1}$. This proves the claimed distribution. Lvov established the random-border description and stationarity over $\mathbf Z_p$. Here the conductor prime and the inverted prime realize his two operations to each finite precision. [Lvov, Theorems 1.4 and 2.6](https://arxiv.org/pdf/2408.06492)

## Returning to the original field question

For a fixed target $G$ choose $p^k$ strictly larger than its exponent. Equality $A/p^k A\cong G$ is equivalent to $A\cong G$. If the rank of $A$ is bounded in probability across the fields, the original law is equivalent to the following condition for every $k$ and every finite abelian $R$-module $J$:

$$\mathbb E_D\left[\Pr_{\ell,q}(B_{\ell,q}\cong J)-\mathbf1_{A/p^k A\cong J}\right]\ \longrightarrow\ 0.$$

Bounded in probability means that the upper limiting fraction of ranks above $m$ tends to zero as $m$ grows. This holds unconditionally at $p=3$ because $\mathbb E_D 3^r\to2$. With bounded rank, there are only finitely many types at fixed precision. Subsequence limits of the field frequencies therefore have full mass. The displayed balances make each such limit stationary for the border operation. Conversely, convergence of the original group frequencies to a law of mass one implies convergence on every bounded statistic, and the Cohen–Lenstra law is stationary.

Here is a proof of uniqueness that gives a uniform alternative at every odd prime. Take $m$ independent conductor primes and invert $m$ independent split primes. Average the localizing primes after fixing the conductor. The kernel of the ring class map is the product of the $m$ local kernels, by the Chinese remainder theorem. The same proof gives an enlarged matrix with original corner $D_A$ and uniform independent entries everywhere else. This has the same distribution as $m$ successive random borders. Deleting invertible factors of a presentation after each step preserves the process by invertible row and column operations and uniformity of the next entries.

With probability at least $1-(p^r-1)/((p-1)p^m)$, the new $m\times r$ block has independent columns modulo $p$. To obtain the bound, sum the probability $p^{-m}$ over the $(p^r-1)/(p-1)$ lines in its possible kernel. On this event the $r$ old relations generate a free direct summand of rank $r$ over $R$. The quotient is free of rank $m$, and the $m$ remaining independent relations in it are uniform. Its cokernel has exactly the law of a uniform square matrix of size $m$ over $R$.

For a target $G$ of rank $s\le m$ and exponent less than $p^k$, that law assigns probability

$$\frac{\eta_m}{|\operatorname{Aut}G|}\prod_{i=0}^{s-1}(1-p^{i-m}),\qquad
\eta_m=\prod_{j=1}^m(1-p^{-j}).$$

Indeed lift the matrix to $\mathbf Z_p$. The number of sublattices with quotient $G$ is the number of surjections divided by $|\operatorname{Aut}G|$. For each such sublattice, the probability all $m$ columns lie in it is $|G|^{-m}$. Conditional on this, their reductions generate it with probability $\eta_m$. The reduction modulo $p^k$ distinguishes $G$ exactly. For target modules that have factors of order $p^k$, convergence to the truncated Cohen–Lenstra law follows by projecting the full limiting probability law of mass one. This proves uniqueness by letting $m$ grow from each starting group and then integrating against any stationary probability. [Friedman–Washington's law and finite matrix counts](https://arxiv.org/abs/2201.08777)

For a field cutoff $X$ one may take $m=\lceil2\log_p(X+2)\rceil$. The elementary bound $p^r\le h(D)\ll\sqrt X\log(2X)$ implies $p^r\le X$ for sufficiently large $X$. The resulting probability for each fixed target is within $O_{p,G}(X^{-1})$ of its Cohen–Lenstra mass, uniformly in the original field. Thus, at every odd prime, the conjecture is equivalent to asymptotic equality of the original and these modified frequencies. The prime averages in this statement are taken first, with the field and number of primes fixed. This proof gives no uniform upper bound on the auxiliary primes needed for a finite sample.

## A bounded test of the first rank at three

Over $\mathbf F_p$, the old minimal diagonal is zero. A rank $r$ increases by one only when the new row, column and final entry are all zero. It decreases by one when the row and column are both nonzero. The two probabilities are $u_r=p^{-2r-1}$ and $d_r=(1-p^{-r})^2$. The rank otherwise stays fixed. For the frequency $P_r$ of rank $r$, the net mass crossing from ranks at most $r$ to ranks above $r$ is $u_rP_r-d_{r+1}P_{r+1}$.

Suppose these differences tend to zero at the first $m$ boundaries. Then $P_j=a_jP_0+o(1)$ for $j\le m$, where $a_0=1$ and $a_j/a_{j-1}=p/(p^j-1)^2$. At $p=3$ the known mean of $3^r$ and the bound $3^r\ge3^{m+1}$ on the remaining ranks give

$$\frac{3^{m+1}-2}{\sum_{j=0}^m a_j(3^{m+1}-3^j)}
\ \le\ \liminf P_0\ \le\ \limsup P_0\ \le\ \frac1{\sum_{j=0}^m a_j}.$$

One boundary would give $14/25\le\liminf P_0\le\limsup P_0\le4/7$. Two would give $3200/5713$ and $256/457$, an interval of width below $0.000050$. Three would make the width smaller than $0.000000023$. These are implications of the specified bounded balance tests. The first boundary already asks whether rank-one fields have frequency $3/4$ times that of rank-zero fields asymptotically. The mean of $3^r$ alone does not settle it. [Exact interval and exhaustive matrix checks](check-prime-change-law.py)

## The ordinary surjection moments

Fix a target $G$ killed by $p^k$. Write $S(A,G)$ for the number of surjections. The same matrix calculation gives the exact conditional first moment

$$\mathbb E_{\ell,q} S(B_{\ell,q},G)=\frac{1}{|G|}\sum_{g\in G}S(A,G/\langle g\rangle).$$

To see this, prescribe the image $g$ of the new generator. Each surjection from $A$ to $G/\langle g\rangle$ gives $|\langle g\rangle|^r$ ways to lift the old generator images. Each of the $r$ independent new row coefficients satisfies its relation with probability $1/|\langle g\rangle|$. The new final column maps to a uniform element of $G$ since the chosen images generate $G$. It maps to zero with probability $1/|G|$. Summing gives the identity. This agrees with the quotient-count operator in Lvov's walk.

Consequently the ordinary moment hypothesis R2.H1 is equivalent to the mean change tending to zero for every such surjection count. The forward direction follows from the formula. In the reverse direction isolate the term $g=0$ and induct on $|G|$. Every other quotient is smaller, so their means tending to one forces the mean for $G$ to tend to one as well. R2.H1 suffices for the exact conjecture. For $G=C_3$ the drift in the torsion size $T=3^r$ is exactly $(2/3)(2-T)$, whose field mean tends to zero by Davenport–Heilbronn. For $G=C_3^2$ the remaining estimate concerns pairs of independent cubic characters. [Lean induction and drift](PrimeChangeMoments.lean) · [R2 and its finite-group proof](ExactOrdinaryCriterion.lean) · [Degree-nine field count for the missing second moment](NonicSecondMoment.md)

## Checks in actual orders

Lean also checks the equivalence with R2.H1 on the site's exact sample of quadratic fields and its implication to the original declaration. The arithmetic input in that theorem is the limiting balance for the quotient counts above. [Exact statement in Lean](QuadraticPrimeChanges.lean)

At $D=-4027$, changing the conductor to 19 gives a ring group modulo nine of type $C_9\times C_3$. Inverting 13 then gives $C_3$. The original group was $C_3^2$. I computed 170 conductor presentations and 2,540 localized groups using both ideal-generator relations and independent ray class groups. The examples include powers of 3 and 5 and cyclic and noncyclic original groups. A separate exhaustive program checked 121,982 matrix borders against the rank law and seven target quotient counts per corner. [Exact PARI checks](check-ring-prime-changes.gp) · [Exhaustive arithmetic over finite rings](check-prime-change-law.py)

Syxtek (GitHub **Atlascassiel**), with Codex. The random-matrix law is due to Friedman and Washington and the random walk to Lvov. I use them to compare explicitly modified and unmodified ideal class groups. The missing arithmetic is the balance of group-type frequencies over the original imaginary quadratic fields.
