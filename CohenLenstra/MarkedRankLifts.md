# Which ideal classes lift to the next power of a prime?

I reduced each positive-rank transition in my third Cohen–Lenstra reduction to finitely many averages over the actual quadratic fields. If the current rank is $r$, there are $r$ tests. The first counts nonzero classes that lift. The second counts ordered pairs of independent classes that both lift. This continues up to a basis of $r$ classes. I also checked every odd-primary class group of rank at least three below absolute discriminant $2^{30}$ against quadratic forms and computed the corresponding quotient counts over **all 326,378,404 fields**. The limiting averages for positive ranks remain open. [Rank-transition reduction, hypothesis H2](RankTransitions.lean) · [Finite group proof for the reduction](RankTransitionProof.md)

## A map between actual ideal classes

Fix a prime $p$. Write the finite class group $A$ additively. At depth $n\ge1$, put $B_n=p^{n-1}A$ and $V_n=B_n[p]$. The latter means the elements of $B_n$ killed by $p$. Its dimension $r_n$ counts the cyclic factors of the $p$-part whose order is at least $p^n$. Consider the natural map

$$J_n:V_n\longrightarrow B_n/pB_n,\qquad x\longmapsto x+pB_n.$$

Both spaces have dimension $r_n$. The first is the kernel of multiplication by $p$ on $B_n$. The second is the quotient by its image and has the same size. A marked class $x$ is in the kernel of $J_n$ precisely when $x=p^n a$ for some $a\in A$. Consequently $\ker J_n=V_{n+1}$ as subgroups of $A$. For example, in $C_9\times C_3\times C_3$, the first map at three has a one-dimensional kernel. Just two of the 26 nonzero classes killed by three lift. Vogel describes the first map in his treatment of the Bockstein map. [Lean proof of the layer and size identities](MarkedRankLifts.lean) · [Vogel, Lemma 2.16 and §5.4](https://arxiv.org/pdf/2608.17072)

Fix a finite rank history $H=(r_1,\ldots,r_n)$ ending at $r$. Let $f_X(H)$ be its proportion among all imaginary quadratic fields through absolute discriminant $X$. Write $K_r(s)$ for the probability that a uniformly chosen $r$-by-$r$ matrix over $\mathbf F_p$ has kernel dimension $s$. The transition in H2 asks for $f_X(H,s)-f_X(H)K_r(s)\to0$ for every $s$. A history ending at zero always extends by zero. Its two field counts are equal at every cutoff. I proved this case of H2 for the exact quadratic-field sample in Lean. [Zero-rank transition](RankZeroTransition.lean)

Put $m_k(p^s)=\prod_{i=0}^{k-1}(p^s-p^i)$, with $m_0=1$. This counts independent ordered $k$-tuples. A uniform matrix kills each fixed such tuple with probability $p^{-rk}$, since its images impose $rk$ independent scalar conditions. The transition is equivalent to the following limit for each $1\le k\le r$.

$$\frac1{\#\{D\}}\sum_{|D|\le X}
 {\boldsymbol 1}_H(D)\left[m_k\bigl(|\ker J_n(D)|\bigr)-p^{-rk}m_k(p^r)\right]\longrightarrow0.$$

Here the sum and denominator use negative fundamental discriminants only. To prove the reverse implication, include $k=0$, whose discrepancy is identically zero. The matrix $m_k(p^s)$ vanishes for $s<k$ and has strictly positive diagonal. Invert it one row at a time, starting with $k=r$. This reasoning also covers histories of zero frequency. [Lean proof of the triangular equivalence](MarkedRankLifts.lean)

## A bounded character test for each rank

There is an exact formula for the error at any cutoff. It uses the Fourier transform on the additive group of square matrices over $\mathbf F_p$. Give the source and target of $J_n$ independent uniform bases. Conditional on nullity $s$, its matrix is then uniform among matrices of rank $r-s$. Write $N_k=m_k(p^r)^2/m_k(p^k)$ for the number of matrices of rank $k$. In particular $K_r(s)=N_{r-s}/p^{r^2}$. [Delsarte's character theory of bilinear forms](https://doi.org/10.1016/0097-3165%2878%2990015-8)

For a map $J$ of nullity $s$, average $\exp(2\pi i\sum_{j=1}^k v_j(Ju_j)/p)$ over independent ordered input vectors $u_j$ and independent ordered linear functionals $v_j$ on the output. Call the answer $\Phi_k(s)$. Its absolute value is at most one. The rank-$k$ test matrices occur equally often in this factorization. In the first layer the functionals are unramified characters of the class group, so evaluating them on ideal classes is an Artin-symbol test.

Write $\binom{k}{i}_p=m_i(p^k)/m_i(p^i)$. The exact value is

$$\Phi_k(s)=\frac1{m_k(p^r)}
  \sum_{i=0}^k \binom{k}{i}_p(-1)^{k-i}p^{\binom{k-i}{2}}\,
    p^{ri}\frac{m_i(p^s)}{m_i(p^r)}.$$

For the formula, impose independence of the functionals by inclusion and exclusion on subspaces of relations among them. A relation space of dimension $k-i$ has Möbius coefficient $(-1)^{k-i}p^{\binom{k-i}{2}}$. Summing the character over all functionals satisfying those relations gives $p^{ri}$ if $J$ kills the corresponding $i$-dimensional span of inputs, and zero otherwise. Among independent input tuples the required probability is $m_i(p^s)/m_i(p^r)$. Summing over relation spaces gives the formula.

Define $a_k(X)=\sum_s f_X(H,s)\Phi_k(s)$. Plancherel's identity gives

$$\sum_{s=0}^r\frac{(f_X(H,s)-f_X(H)K_r(s))^2}{K_r(s)}
    =\sum_{k=1}^r N_k |a_k(X)|^2.$$

Indeed, spread the mass $f_X(H,s)$ evenly over its orbit of $N_{r-s}$ matrices. Subtract the constant mass $f_X(H)/p^{r^2}$ at each matrix. The Fourier coefficient at zero vanishes, and every test matrix of rank $k>0$ has coefficient $a_k(X)$. This gives an exact measure of the error and a bounded arithmetic cancellation problem. I checked the formula by explicitly enumerating the matrices at sizes $2^9,3^9,5^4,7^4$, and checked both sides of the identity in dimensions zero through eight. [Independent matrix enumeration and rational checks](rankfourier.py)

## Results below absolute discriminant $2^{30}$

Denis Vogel identifies all fields of odd-primary rank at least three in this range using the unconditional tables of Anton Mosunov and Michael Jacobson, Jr. His first transition at three gives the four counts in the first row below. I used his three discriminant lists and his separate rank-four field. I recomputed the group orders with Shanks's method and the $p$-part generators with PARI. For every entry I enumerated all $p^r$ products of its order-$p$ witnesses as reduced binary quadratic forms and verified that they were distinct. This proves independence of the proposed cyclic factors. Their orders already account for the entire $p$-part of the independent class number. PARI documents its Shanks result as unconditional throughout this range. I rely on the published enumeration for completeness. [Vogel, §§5.4–5.5](https://arxiv.org/pdf/2608.17072) · [Pinned discriminant lists](https://github.com/fosterfarrell9/mild-class-towers/tree/503760be6df5c27ac0a42dc2a4292dbc1f8a9b40/census) · [Mosunov and Jacobson](https://arxiv.org/abs/1502.07953) · [PARI class-number algorithm](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#qfbclassno)

| Prime | Fields of initial rank 3 | Next rank 0 | Next rank 1 | Next rank 2 | Next rank 3 |
|---:|---:|---:|---:|---:|---:|
| 3 | 12,749 | 7,345 | 5,183 | 220 | 1 |
| 5 | 204 | 162 | 42 | 0 | 0 |
| 7 | 3 | 2 | 1 | 0 | 0 |

Of the 220 fields starting with ranks $(3,2)$ at three, the third rank is zero for 127, one for 90, and two for three. Of the 5,183 fields starting with $(3,1)$, another lift occurs in 1,691. For the first transition the observed conditional means for one, two and three marked classes are $12152/12749$, $11184/12749$ and $11232/12749$. The square-matrix predictions are $26/27$, $208/243$ and $416/729$. The last observed mean comes entirely from the field of discriminant $-364435991$. Vogel singled it out through his Bockstein calculation. The binary quadratic forms give its full 3-part as $C_9^3$. The additional field of rank four has discriminant $-653329427$ and 3-part $C_3^4$.

Every surjection to an odd $p$-group target of rank at least three comes from one of these entries. Counting these maps therefore gives the full-family total at this cutoff. The program counts maps by successive cyclic coordinates and independently checks each number by the subgroup formula.

| Target | Surjections from all 326,378,404 class groups |
|---|---:|
| $C_3^3$ | 143,646,048 |
| $C_9\times C_3^2$ | 141,740,928 |
| $C_9^2\times C_3$ | 146,756,448 |
| $C_9^3$ | 221,079,456 |
| $C_3^4$ | 24,261,120 |
| $C_5^3$ | 303,552,000 |
| $C_7^3$ | 101,352,384 |

For instance $|\mathrm{GL}_3(\mathbf Z/9)|=3^9|\mathrm{GL}_3(\mathbf F_3)|=221079456$. The unique $C_9^3$ field accounts for that whole row. Across all odd primes, precisely 21 primary target types of rank at least three have a nonzero total at this cutoff. The ordinary-moment reduction would use limiting mean one for each fixed target. A large number of maps from a single field explains why these means and the frequency of each group ask different questions. [Lean surjection counts](OrderedQuotientCounts.lean) · [Implication from all ordinary moments](ExactOrdinaryCriterion.lean)

To reproduce the arithmetic, put the three pinned files named `p3-discriminants.txt`, `p5-discriminants.txt` and `p7-discriminants.txt` in one directory. Run `python3 check-marked-rank-census.py DIRECTORY` with PARI/GP on the path. The program checks all three SHA-256 hashes, recomputes the exact denominator by squarefree inclusion and exclusion, and prints every nonzero quotient count of rank at least three. Run `python3 rankfourier.py` for the matrix calculations. [Census and quotient counts](check-marked-rank-census.py) · [Quadratic-form certificates](check-marked-rank-forms.gp)

I also recomputed the 62 rank-four fields below absolute discriminant 20 billion listed by Vogel. In 34 cases the group is $C_3^4$. In 21 cases one factor has order nine, in three it has order 27, in two it has order 81, and in two it has order 243. All other factors have order three. The optional `--rank-four-manifest FILE` argument reads the published manifest, checks its digest, and applies the stated strict cutoff. The 63rd row lies above 20 billion. [Pinned rank-four manifest](https://github.com/fosterfarrell9/mild-class-towers/blob/503760be6df5c27ac0a42dc2a4292dbc1f8a9b40/records/p3/rank-four-census/manifest.tsv) · [Comparison through $2^{40}$](LargeRankCensus.md)

Syxtek (GitHub **Atlascassiel**), working with Codex. The arithmetic estimates still needed in the rank-transition route are the initial rank distribution and the cancellation above for each positive-rank history.
