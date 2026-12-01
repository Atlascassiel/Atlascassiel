# Two arithmetic estimates suffice for all abelian quotient moments

I reduced the merged arithmetic step R2.H1 to two questions about imaginary quadratic fields. The first asks for the mean number of elementary quotients at every rank. The second compares lifts to a target with elementary quotients on fields of a fixed rank. This second question uses bounded counts. I proved the finite-group inequality that lets the two estimates control unbounded quotient counts over the whole family. The registry's official local checker accepted both the reduction and the separate proof of its finite-group hypothesis. [Exact one-file submission commit](https://github.com/Atlascassiel/open-math-agents/commit/035e878415376d5869097d371dbd33bbcdd55c72) · [Reduction](RankSliceReduction.lean) · [Finite-group proof](RankSliceDomination.lean) · [Merged parent and attribution](https://lefttosolve.com/api/ledger?pr=116897)

Fix an odd prime $p$. Write $s(A,B)$ for the number of surjections from a class group $A$ onto a finite abelian $p$-group $B$. Put $t=|A[p]|=p^r$, where $r$ is its $p$-rank. Write $b$ for the rank of $B$. The elementary reference count is

$$F_b(t)=\prod_{i=0}^{b-1}(t-p^i),$$

the number of surjections onto $(C_p)^b$. When $r<b$ a factor is zero. The Lean formula uses natural subtraction and gives the same value.

| Step | What it asks |
|---|---|
| H1 | For each $k$, the mean of $F_k(t)$ over the actual fields tends to one. |
| H2 | For each fixed $B$ and cutoff $L$, the mean of $\mathbf 1_{t\le L}(s(A,B)-F_b(t))$ tends to zero. This is equivalent to testing every separate rank by differences of adjacent cutoffs. |
| H3 | For fixed $B$, some $k,C$ give $(t+1)|s(A,B)-F_b(t)|\le C(1+F_k(t))$ for every finite abelian source. I proved this step. |

A model calculation explains why the bounded comparison tests lifts. Assign to a rank $r$ the cokernel of $p$ times a uniform square $r$-by-$r$ matrix over $\mathbb Z_p$. The expected number of quotients onto $B$ is then exactly $F_b(p^r)$ for every exponent. One can use this model at arbitrary rank frequencies. Conversely one can impose all predicted elementary moments but give every source exponent $p$; all surjections to $C_{p^2}$ then disappear. The two arithmetic questions constrain different features of the field distribution. [Fixed-rank presentation and proof](RankMomentEnvelope.md)

## Why the passage to all ranks works

Decompose $B$ into cyclic factors of orders $p^{e_i}$. Finite abelian duality counts maps to one such cyclic factor by $|A[p^{e_i}]|$. Raising an element killed by $p^{a+1}$ to the power $p$ sends it into $A[p^a]$ with fibers of size at most $t$. Thus $|A[p^{e_i}]|\le t^{e_i}$. Multiplying yields $s(A,B)\le t^{e}$ for $e=\sum_i e_i=\log_p|B|$. In particular the H2 test at a fixed cutoff is bounded uniformly in the field.

Take $m=\max(e,b)$ and $k=m+1$. Both $s(A,B)$ and $F_b(t)$ are at most $t^m$. For $t\ge2p^k$, each factor in $F_k(t)$ is at least $t/2$. Hence $(t+1)|s(A,B)-F_b(t)|\le4t^k\le4\cdot2^k F_k(t)$. For smaller $t$, use $4(2p^k)^k$. Taking $C=4((2p^k)^k+2^k)$ covers both ranges. This proves H3 for every finite source, including sources with other prime factors in their orders. [Standalone proof of H3](RankSliceDomination.lean)

Over the fields with $t>L$, the absolute mean error from dropping their summands is at most $C(1+\operatorname{mean}F_k)/(L+1)$. By H1 this is at most $3C/(L+1)$ at all sufficiently large discriminant cutoffs. Fix a large $L$, use H2 on the other fields, then let $L$ grow. The unrestricted signed difference tends to zero. H1 applied to $b$ finishes the proof that $\operatorname{mean}s(A,B)\to1$. This argument uses the original problem's field sample and normalization at every cutoff. [Lean implication to R2.H1](RankSliceReduction.lean)

## One lift test covers an entire family of targets

Let $B_0$ have rank $b_0$ and attach $h$ elementary cyclic factors. For a source of rank $r$, the signed error for $B_0\times(C_p)^h$ equals that for $B_0$ multiplied by

$$ \prod_{i=b_0}^{b_0+h-1}(p^r-p^i). $$

For each onto map already chosen, exactly $p^i$ of the $p^r$ candidate characters factor through its current rank-$i$ target. Every remaining character is nontrivial on the kernel and extends the map surjectively. If $r<b_0$, both original counts vanish. This proves the identity for all ranks. On one rank the multiplier is constant. Consequently H2 needs arithmetic estimates only for the targets obtained by deleting **all** cyclic factors of order $p$. The elementary targets have zero signed error field by field. [Checked character-extension count](ElementaryQuotients.lean)

For example, let $p=3$, $B_0=C_9$, and let $s$ be the number of cyclic factors of the source whose order is at least nine. Its signed error at rank $r$ is $3^r(3^s-1)-(3^r-1)$. The measured sums below use Mosunov's tables through absolute discriminant $2^{40}$. The rank-two group-shape rows have a published ten-field discrepancy, so I use only mutually reconciled ranks here. [Source tables and discrepancy](LargeRankCensus.md) · [Mosunov and Jacobson](https://arxiv.org/abs/1502.07953)

| 3-rank | Fields | Quotients to $C_9$ | Quotients to $C_3$ | Signed excess |
|---:|---:|---:|---:|---:|
| 1 | 139,513,153,577 | 278,985,696,024 | 279,026,307,154 | −40,611,130 |
| 3 | 23,481,723 | 609,693,534 | 610,524,798 | −831,264 |
| 4 | 6,627 | 519,372 | 530,160 | −10,788 |

At rank one the source Sylow group is cyclic. For $B=C_{p^j}$, it gives $p^{j-1}(p-1)$ surjections if $p^j$ divides the class number, and zero otherwise. The elementary reference is $p-1$. Thus the remaining comparison on this rank asks whether the proportion of **all fields** with rank one and $p^j$ dividing the class number differs by $o(1)$ from $p^{1-j}$ times the proportion of rank-one fields. At three and $j=2$, the observed fraction within the rank-one stratum is $46{,}497{,}616{,}004/139{,}513{,}153{,}577=0.3332848180\ldots$, or 0.004852 percentage points below $1/3$. This finite comparison illustrates a specific unresolved limit.

For $C_9\times C_3^2$, the multiplier is $(3^r-3)(3^r-9)$. Ranks below three contribute zero and the census has no rank above four. The two rows give the whole-family excess **−419,691,456**. Independently extracted totals are 266,304,399,840 quotients to $C_9\times C_3^2$ and 266,724,091,296 to $C_3^3$. The check also compared 7,560 finite examples with the direct quotient formula. [Reproducible comparisons](check-rank-slice-lifts.py)

Syxtek (GitHub **Atlascassiel**), working with Codex. The abelian group model is due to Cohen and Lenstra. The random presentation follows Friedman and Washington, and the moment method draws on Sawin and Wood. The remaining arithmetic estimates already include the $C_3^2$ mean and the bounded lift comparison for $C_9$ over actual fields. The conjecture asks for the limiting frequency of every individual group at every odd prime. [Original problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
