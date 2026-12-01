# The smallest set of quotient counts that identifies one Sylow group at a fixed rank

Among imaginary quadratic fields of 3-rank two, four quotient counts recover the exact number with 3-Sylow group $C_9\times C_3$. This works at every discriminant cutoff. For a general group $G$, let $m_j$ count its cyclic factors of order $p^j$. At its rank, the exact indicator needs precisely $\prod_{j\ge1}(m_j+1)$ different quotient-count functions in a linear formula. The number is independent of the gaps between the exponents. The limiting arithmetic estimates for those counts and the rank frequencies remain open. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Rank-slice reduction](RankSliceMoments.md)

## Moving the test to the subgroup of multiples

Fix a prime $p$. Write $A$ for a field's Sylow $p$-subgroup, $pA=\{pa:a\in A\}$, and $s(A,B)$ for the number of homomorphisms onto $B$. Write $r$ for the rank of $A$, the number of cyclic factors. If $C$ has $b$ factors, let $C^+$ increase the exponent of each factor by one, so a factor of order $p^j$ becomes one of order $p^{j+1}$. For the trivial group its lift is trivial. Then

$$s(A,C^+)=p^{rb}s(pA,C). \tag{1}$$

Indeed, raising group elements to their $p$-th powers maps $A[pn]$ onto $(pA)[n]$, with kernel $A[p]$ of size $p^r$. In the sorted character product for $s(A,C^+)$, both torsion counts in each factor gain $p^r$. Multiply the $b$ factors. Prime-to-$p$ factors in a full class group do not affect a map onto a $p$-group. [Lean proof of both identities](PowerSubgroupMoments.lean) · [Sorted character count](OrderedQuotientCounts.lean)

Set $u_r(X)=\#\{D:r(A_D)=r\}/N_X$, where $N_X$ is the whole field sample. Define $M_{r,C}(X)$ as the sum of $s(pA_D,C)$ over that rank divided by **the same $N_X$**. The rank-slice arithmetic hypothesis is equivalent to

$$M_{r,C}(X)-u_r(X)q_{r,b}\longrightarrow0,\qquad
q_{r,b}=\prod_{i=0}^{b-1}(1-p^{i-r}). \tag{2}$$

For $b>r$ the product vanishes. Subtract consecutive cutoffs in the bounded-rank hypothesis to isolate a rank, then apply (1) to $C^+$. Conversely an arbitrary target is $C^+\times C_p^k$. At rank $r$ the $k$ extra coordinates multiply its quotient count by $\prod_{i=b}^{b+k-1}(p^r-p^i)$ whenever $r\ge b$. Below $b$ both counts are zero. Sum the finitely many single-rank comparisons below the cutoff. This argument also works when a rank occurs zero times. [Elementary-factor proof](ElementaryQuotients.lean)

## The exact finite indicator

For a specified $G$ of rank $r$ put $T=pG$. On that rank, $pA\simeq T$ characterizes $A\simeq G$: restore one power of $p$ to every factor of $T$ and add $r-\operatorname{rank}T$ factors of order $p$. Define

$$a(C,T)=\frac{1}{|\operatorname{Aut} C|}
 \sum_{\substack{U\le C[p]\\ C/U\simeq T}}(-1)^k p^{k(k-1)/2},
 \qquad k=\dim_{\mathbf F_p}U.$$

Only types $C$ of rank at most $r$ are needed. On every finite source of rank $r$ one has

$$\mathbf 1_{A\simeq G}=\sum_C a(C,T)s(pA,C). \tag{3}$$

To check (3), put $S=pA$. Dividing an onto-map count by $|\operatorname{Aut} C|$ counts kernels with quotient isomorphic to $C$. Expanding the right side counts nested subgroups $V\le K\le S$ with $S/K\simeq T$, weighted by the subgroup-lattice Möbius value $\mu(V,K)$. For each $K$ the sum over $V$ is zero unless $K=0$, when it is one. On an elementary quotient of dimension $k$ the Möbius value is $(-1)^kp^{k(k-1)/2}$, and on every other nontrivial $p$-group quotient it is zero. The first formula follows from the finite Gaussian binomial identity. For the second, induct on the group order and use the proper subgroup of elements killed by $p$, which contains every elementary subgroup. This is Hall's subgroup-lattice inversion in a bounded-rank family. [Yoshida on Hall inversion](https://doi.org/10.18910/3977) · [Earlier unrestricted kernel sieve](OrdinaryQuotientProof.md)

Write $c_j,t_j$ for the numbers of factors of $C,T$ of order at least $p^j$. The coefficient in (3) is nonzero exactly when $r\ge c_1$ and $c_j\ge t_j\ge c_{j+1}$ for every $j$. To see this, intersect $U$ with $V_j=C[p]\cap p^{j-1}C$, of dimension $c_j$. Write $u_j=\dim(U\cap V_j)$ and $k_j=u_j-u_{j+1}$. Taking successive sizes of $p^{j-1}(C/U)$ gives $t_j=c_j-k_j$. At step $j$, choose a $k_j$-dimensional space in $V_j/V_{j+1}$, then a linear map into $V_{j+1}/(U\cap V_{j+1})$. Thus the number of kernels is

$$\prod_j {c_j-c_{j+1}\brack k_j}_p\,p^{k_j(c_{j+1}-u_{j+1})},\qquad
u_j=\sum_{i\ge j}k_i.$$

Here the Gaussian coefficient counts subspaces of the indicated dimension. All the kernels in one coefficient have the same dimension, so there is no cancellation. Independently choose $c_1$ in $[t_1,r]$ and each $c_{j+1}$ in $[t_{j+1},t_j]$. The resulting number of nonzero coefficients is exactly $\prod_j(m_j+1)$. Every target occurs with a nonzero coefficient. A finite list of distinct functions $s(S,C)$ is linearly independent on all groups $S$ of rank at most $r$ when each target also has rank at most $r$. Evaluate on those same types in increasing order of group size. The matrix is triangular with positive diagonal $|\operatorname{Aut} C|$. Every such $S$ occurs as $pA$ at the prescribed rank. This proves minimality among finite linear formulas in these quotient counts; nonlinear tests and additional inputs, such as the class number, are different questions. [Checked triangular uniqueness](PowerSubgroupMoments.lean)

## From the finite test to the predicted mass

Equation (3) gives an exact error formula. If $\rho_r(T)=\eta_r^2/(\eta_{r-\operatorname{rank}T}|\operatorname{Aut}T|)$, with $\eta_i=\prod_{j=1}^i(1-p^{-j})$, then

$$\Pr_X(A\simeq G)-u_r(X)\rho_r(T)=
 \sum_C a(C,T)\big[M_{r,C}(X)-u_r(X)q_{r,\operatorname{rank}C}\big]. \tag{4}$$

For the constant, take the cokernel of a uniform square $r$-by-$r$ matrix over the $p$-adic integers. Its mean quotient count to $C$ is $q_{r,b}$: the images of $r$ generators span with probability $q_{r,b}$, and each of $r$ random relations has probability $1/|C|$ to map to zero. The number of sublattices of $\mathbf Z_p^r$ giving quotient $T$ is $|T|^r q_{r,\operatorname{rank}T}/|\operatorname{Aut}T|$. The columns fall into each such lattice with probability $|T|^{-r}$, then generate it with probability $\eta_r$. This gives $\rho_r(T)$ and proves (4) by taking expectations in (3). The construction is the finite-size random matrix model of Friedman and Washington. [Cheong and Kaplan on the fixed-size law](https://arxiv.org/abs/2201.08777) · [Fulman and Kaplan on partitions](https://arxiv.org/abs/1803.03722)

If the first-rank frequency tends to $\eta_\infty/(p^{r^2}\eta_r^2)$, the reference term in (4) tends to $\eta_\infty/|\operatorname{Aut}G|$. Indeed $|\operatorname{Aut}G|=p^{r^2}\eta_{r-\operatorname{rank}T}|\operatorname{Aut}T|$. For this one $G$, a single signed arithmetic estimate in (4) suffices. No passage to arbitrarily large exponents or ranks occurs in that estimate. The individual estimates in (2) are sufficient and can cancel in (4). [Automorphism formula in the rank notation](RankTransitionProof.md)

## Two field checks

For $G=C_9\times C_3$, let $S=3A$ on the rank-two fields. The four terms in (3) give

$$\mathbf 1_{A\simeq C_9\times C_3}
=\frac{s(S,C_3)}2-\frac{s(S,C_9)}6
-\frac{s(S,C_3^2)}{12}+\frac{s(S,C_9\times C_3)}{36}.$$

The predicted share within rank two is $64/243$. Through absolute discriminant 100,000 the four sums are $116,60,0,0$. They give $58-10=48$ fields of this type among 214 rank-two fields. PARI certified the groups whenever the class number was divisible by nine. An independent reduced-form enumeration checked all 30,392 field class numbers. [Checked four-term identity](PowerSubgroupMoments.lean) · [PARI generator](check-sylow-drift.gp)

In the published census through $2^{40}$ the formula recovers 228 noncyclic type counts. Examples include 6,451,209 fields with group $C_9\times C_3^2$ and 126,279,353 with group $C_{25}\times C_5$. For $C_{25}^3$ four terms distinguish the exact group even from groups with order-125 factors. Their sums on $5A$ are $1{,}488{,}000,0,0,0$. The first sum equals $|\mathrm{GL}_3(\mathbf F_5)|$, so exactly one field has the specified group. The source tables differ by ten at 3-rank two, so those rows are excluded from the large check. Two PDF readers agreed on the rows used. These reconstructions use the measured group tables and test the identities at a finite cutoff. [Mosunov's original tables](https://ucalgary.scholaris.ca/handle/11023/1651) · [Mosunov and Jacobson](https://arxiv.org/abs/1502.07953) · [Source discrepancy and exceptional discriminant](LargeRankCensus.md)

The accompanying program also tested 7,785 exact indicators, 16,497 instances of (1) including elementary factors, and 105 predicted masses. Direct enumeration of cosets of 330 subspaces in 32 small groups checked the coefficient formula independently. Four Lean declarations passed the pinned kernel's axiom check. The general subgroup inversion, minimal support count, and arithmetic equivalences above are written proofs. [Exact Python checks](check-power-subgroup-moments.py) · [Lean source](PowerSubgroupMoments.lean)

Syxtek (GitHub **Atlascassiel**), with Codex. Cohen and Lenstra proposed the field distribution. The inversion uses Philip Hall's Möbius function and the random matrix calculation uses Friedman and Washington's model. The field census is due to Anton Mosunov and Michael Jacobson Jr.
