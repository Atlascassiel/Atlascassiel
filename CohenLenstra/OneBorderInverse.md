# Recovering the class group distribution after one pair of prime changes

I recovered the distribution of the original quadratic class groups modulo nine from pooled counts after a single random matrix change. For 36,472 fields the recovered counts include **201** groups $C_3^2$ and **75** groups $C_9\times C_3$ modulo nine. The inverse works at every odd prime and every finite precision. At three it gives two signed asymptotic identities for order-nine character counts in actual quadratic fields. The separate limiting means remain open. [Exact reconstruction](check-border-inverse.py) · [Prime changes realizing the matrix operation](RingPrimeChanges.md)

For each negative fundamental discriminant $D<-4$, replace the integers of $K=\mathbf Q(\sqrt D)$ by the order of conductor $\ell$, where $\ell$ splits in $K$ and $\ell\equiv1\pmod {p^k}$. Then invert a second split prime $q$ in that order. Use the resulting Picard group modulo $p^k$. Average first over $q$ for each $\ell$, then over $\ell$, then over $D$ up to the chosen cutoff. In this order, the changed group has the law of the cokernel of a presentation of the original group modulo $p^k$ with one uniform random row and column added. All new entries are independent, and the shared corner is drawn once. A cokernel here is the module of generators modulo the matrix's relations. Lvov studied this matrix operation and its stationary Cohen–Lenstra law. [Field argument and order of averaging](RingPrimeChanges.md) · [Lvov](https://arxiv.org/pdf/2408.06492)

## The inverse formula

For a finite abelian $p$-group $H$ killed by $p^k$, write $f(H)$ and $g(H)$ for the mean numbers of surjections onto $H$ before and after the change. A surjection is an onto homomorphism. For finite input mixtures these numbers are finite. Prescribing the image $h$ of the new generator gives the forward relation $|H|g(H)=\sum_{h\in H} f(H/\langle h\rangle)$. I obtained the explicit inverse
$$
\boxed{f(H)=\sum_{K\le H}|H/K|\left(\prod_{i=1}^{r(K)}(1-p^i)\right)g(H/K),}
$$
where $r(K)$ is the $p$-rank of the subgroup $K$. The sum includes the trivial subgroup with its empty product. The right side involves only moments of the changed group. [Forward relation](RingPrimeChanges.md)

Define $(a*b)(H)=\sum_{K\le H}a(K)b(H/K)$. Associativity counts chains of two subgroups in either order. Put $u(H)=1$, $v(H)=|H|$, and let $t(H)$ count its cyclic generators, taking $t(H)=0$ for noncyclic groups and $t(1)=1$. Grouping elements by the subgroup they generate gives $t*u=v$. The inverse of $u$ is the subgroup-lattice Möbius function $\mu$. On $(C_p)^j$ its value is $(-1)^jp^{j(j-1)/2}$ by the finite $q$-binomial identity. It vanishes on a non-elementary group by induction, since all elementary subgroups lie in the proper nonzero subgroup $H[p]$, where their Möbius sum already vanishes.

Subgroup and quotient orders multiply, so $v^{-1}(H)=|H|\mu(H)$. Consequently $t^{-1}=u*v^{-1}$. On $K$ this is a sum over elementary quotients of $K$. The number of quotient kernels of codimension $j$ in $K/pK$ is the Gaussian binomial coefficient with parameters $r(K),j,p$. The finite $q$-binomial identity at $p$ gives $t^{-1}(K)=\prod_{i=1}^{r(K)}(1-p^i)$. Apply it to $t*f=|H|g(H)$ to obtain the displayed inverse. [Finite subgroup and moment calculations](FiniteBoundsSubmission.lean)

For $C_{p^n}$ the inverse takes the form
$$
f_n=p^ng_n-(p-1)\sum_{j=0}^{n-1}p^jg_j,\qquad
f_{n+1}-f_n=p^{n+1}(g_{n+1}-g_n).
$$
Here $f_0=g_0=1$. Thus $f(C_9)=9g(C_9)-6g(C_3)-2$ at three. If every nontrivial cyclic moment through level $n\ge1$ has absolute error at most $\epsilon$, the recovered $f_n$ has error at most $(2p^n-p)\epsilon$. [Cyclic identities in Lean](CyclicBorderInversion.lean)

## Two unconditional order-nine comparisons

Put $\Delta_X=2-\mathbb E|\mathrm{Cl}(K)[3]|$ on the specified sample. Then $f(C_3)=1-\Delta_X$. For $C_9$, two elements generate a subgroup of order three and six generate the full target. In $C_3^2$, all eight nonzero elements generate a line. The forward identity gives exactly
$$
9g(C_9)-f(C_9)=8-2\Delta_X,\qquad
9g(C_3^2)-f(C_3^2)=8-8\Delta_X.
$$
Bhargava, Taniguchi and Thorne give $\Delta_X=bX^{-1/6}+O_\epsilon(X^{-1/3+\epsilon})$ with $b>0$. Omitting the two exceptional unit fields changes the mean by $O(1/X)$. Subtract the second comparison from the first to get **$6bX^{-1/6}+O_\epsilon(X^{-1/3+\epsilon})$**. At 120,000 the difference is $10647/9118$, and the observed deficit is $3549/18236$. This cancellation supplies a signed arithmetic result while both individual original order-nine character means remain unknown. [Arithmetic input, Theorem 1.2](https://arxiv.org/pdf/2107.12819) · [Discriminant normalization](SecondaryRankDeficit.md)

## Why one changed group suffices

At fixed precision write $P_X$ for the original distribution modulo $p^k$, $T$ for the one-border transition, and $W_k$ for the Cohen–Lenstra distribution modulo $p^k$. I obtain the equivalence
$$
P_X\longrightarrow W_k\quad\Longleftrightarrow\quad P_XT\longrightarrow W_k.
$$
Here convergence means convergence of every group probability to a law of total mass one. On a countable space this implies convergence in total variation. The forward implication follows from stationarity and contraction under a random transition. Stationarity also follows from uniform square matrices: bordering one gives the next uniform square matrix. [Lvov's walk](https://arxiv.org/abs/2408.06492) · [Wood, Corollary 3.3](https://arxiv.org/pdf/1504.04391)

For the converse, adding a row and column changes the nullity modulo $p$ by at most one. Tightness of the output ranks therefore supplies tightness of the input ranks. At precision $p^k$ only finitely many group types have bounded rank. Every input subsequence has a further subsequence converging in total variation to a probability law $P$. Its output limit satisfies $PT=W_k$.

Every surjection moment of $W_k$ is one, by Wood's Lemma 3.2 with $u=0$. Apply the forward identity to $P$ using nonnegative summation. The term for $h=0$ gives $f_P(H)\le |H|$. The inverse therefore applies to every target. The same identity holds for $W_k$ as input by stationarity. Since the outputs coincide, every moment of $P$ equals the corresponding moment of $W_k$. Wood's Theorem 3.1 applied to constant sequences at exponent $p^k$ gives $P=W_k$. This argument takes limits of bounded group probabilities before computing the moments of the limiting law. It requires no uniform control of the unbounded moments of the original field samples. [Moment uniqueness and the model moments](https://arxiv.org/pdf/1504.04391)

The converse iterates for **any fixed number** of changes. If their number grows without bound, even a trivial starting group gives the Cohen–Lenstra limit by accumulating a full uniform square matrix. Taking the fixed-precision equivalence at every $k$ gives the exact original question. For a group of exponent less than $p^k$, its occurrence is determined exactly modulo $p^k$. The remaining arithmetic problem is the distribution of the changed Picard groups over the actual quadratic fields after **one** pair of prime changes at each fixed precision.

## Reproduction

Run `python check-border-inverse.py --gp gp --bound 120000`. The script pools all 119,565 possible border choices for the distinct input types at precision nine, weighted by their actual field frequencies. It uses the pooled output moments alone for the inverse. It detects zero rank-three surjections and then recovers all possible input types. It checks the answer against the original field census.

| Original group modulo nine | Recovered fields |
| --- | ---: |
| Trivial group | 22,613 |
| $C_3$ | 9,314 |
| $C_3^2$ | 201 |
| $C_9$ | 4,269 |
| $C_9\times C_3$ | 75 |
| $C_9^2$ | 0 |

The experiment enumerates matrix borders. The identification with a prime average uses the field argument above. A group labeled $C_9$ modulo nine may have larger exponent before reduction. I derived the inverse formula, the converse, and the order-nine comparisons as Syxtek, GitHub handle Atlascassiel, working with Codex. [Exact enumeration](check-border-inverse.py) · [Source field census](check-sylow-drift.py)
