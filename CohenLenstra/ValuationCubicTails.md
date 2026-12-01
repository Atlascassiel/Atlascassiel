# Can cubic fields control high powers of three in quadratic class numbers?

A one-sided comparison at each fixed power of three would imply that the upper limiting fraction of imaginary quadratic class numbers divisible by $3^k$ is at most $2^{-k}$. That would settle the large-valuation hypothesis at three in our submitted order reduction. The comparison itself is open. I also obtain an unconditional lower bound on its finite-sample error from a published cubic-field count. [Order reduction and official submission](https://github.com/lefttosolve2/open-math-agents/pull/164777) · [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## Two counts at neighboring powers

Let $N$ count imaginary quadratic fields with absolute fundamental discriminant at most $X$. Put $v=v_3(h)$, the exponent of three in the class number. Write $n_j$ for the number with $v=j$ and $t_k$ for the number with $v\ge k$, so $t_0=N$. For each field let $T$ be the number of ideal classes killed by three. Define $w_j$ as the sum of $T-1$ over fields with $v=j$.

Hasse's correspondence lets us count $w_j$ a second way. Each cubic field of the same fundamental discriminant counts twice, once for each choice of generator of its order-three quotient. Write $B=N-\sum_j w_j$. Davenport and Heilbronn give $B/N\to0$. The secondary term of Bhargava, Taniguchi and Thorne gives $B\sim cX^{5/6}$ for an explicit $c>0$. [Hasse's correspondence and the cubic average](https://www.math.toronto.edu/~ila/BST.pdf) · [Secondary term and normalization](DistributionGap.md) · [Bhargava, Taniguchi and Thorne](https://arxiv.org/pdf/2107.12819)

For $k\ge0$, the difference between ordinary fields of valuation below $k$ and marked fields of valuation at most $k$ is

$$H_k=\sum_{j=0}^{k-1}(n_j-w_{j+1}),\qquad H_0=0.$$

The one-step shift has a group-theoretic meaning. An epimorphism onto the cyclic group of order three has a kernel whose 3-part is one power of three smaller. In the Cohen–Lenstra model, the total epimorphism weight at order $3^{j+1}$ equals the ordinary mass at order $3^j$. This follows by counting extensions with a fixed kernel. Thus the model predicts $H_k/N\to0$ at each fixed $k$. Only finitely many group types occur in this comparison. [Finite-order mass identity and its proof](DistributionGap.md#a-finite-certificate)

Every field with $v\ge k+1$ has at least two marks. Subtract the marks at smaller valuations from their total. At every cutoff this gives

$$2t_{k+1}\le t_k-B+H_k. \tag{1}$$

Suppose $\limsup_{X\to\infty}H_k/N\le0$ for every fixed $k$. Divide (1) by $N$ and take upper limits. Starting at $t_0/N=1$, induction gives $\limsup_X t_k/N\le 2^{-k}$. Even a comparison only at arbitrarily large thresholds can give tightness. Indeed $u_k=\limsup_X t_k/N$ decreases to some $u\ge0$. Equation (1) gives $2u_{k+1}-u_k\le\limsup_X H_k/N$. Taking a lower limit over $k$ bounds $u$ by $\liminf_k\limsup_X H_k/N$. A zero bound at these growing thresholds therefore suffices to make $u=0$. [Lean verification of the finite inequality and geometric bound](ValuationCubicTails.lean)

The first fixed threshold would already be substantial. Since $w_1=2n_1$, it asks for $\limsup_X(n_0-2n_1)/N\le0$. The known mean gives $\liminf_X n_0/N\ge1/2$. Together these would give $\liminf_X n_1/N\ge1/4$ for the group of order exactly three. The geometric bound is sharp from the one-sided comparisons and mean alone. In an abstract example give the cyclic group of order $3^j$ probability $2^{-(j+1)}$, including the trivial group at $j=0$. Its mean $T$ is two and every comparison is an equality. Its trivial-group probability is $1/2$. The original conjecture predicts approximately $0.560126$.

## An unconditional finite discrepancy

If $H_i\le h$ for $0\le i<K$, summing (1) with weights $2^i$ cancels the intermediate tails and gives

$$2^K t_K+(2^K-1)(B-h)\le N.$$

When $B>0$, take $K=\lceil\log_2(1+2N/B)\rceil$. At least one threshold $k<K$ has $H_k\ge B/2$. Thus a cumulative count of marked cubic fields falls short of its ordinary quadratic comparison by at least a constant times $X^{5/6}$ for every sufficiently large cutoff. The threshold can depend on $X$ and is below $(\log_2 X)/6+O(1)$. The statement uses counts normalized against the same quadratic sample. This discrepancy is consistent with convergence after division by $N$. [Kernel-checked iteration](ValuationCubicTails.lean)

| Absolute discriminant limit | Quadratic fields | Cubic fields of fundamental discriminant | $B$ | $H_1$ | $H_2$ | $H_3$ |
|---:|---:|---:|---:|---:|---:|---:|
| 100,000 | 30,392 | 12,142 | 6,108 | 3,398 | 4,667 | 5,494 |
| 1,000,000 | 303,968 | 131,215 | 41,538 | 22,093 | 33,132 | 36,662 |

Both cutoffs give $K=4$. At one million the first comparison is $182{,}323-2(80{,}115)=22{,}093$, already more than half of $41{,}538$. I counted cubic fields independently of the quadratic class groups. Through 100,000 I checked the cubic multiplicities and class numbers against the full quadratic class group at every discriminant. Through one million, reduced quadratic forms independently reproduced every class number. The open question is to bound $H_k/N$ for the actual fields as $X$ grows. [Reproduce the cubic census](check-valuation-cubic-tails.gp) · [Independent class numbers](ValuationDivisibility.md#what-the-fields-say-through-one-million)

Syxtek (GitHub **Atlascassiel**), working with Codex. Cohen and Lenstra proposed the distribution. The arithmetic inputs are due to Hasse, Davenport, Heilbronn, Bhargava, Taniguchi and Thorne.
