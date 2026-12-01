# How many nontrivial 3-Sylow groups come from a rank jump?

For all sufficiently large $X$, more than two thirds of the imaginary quadratic fields with $|D|\le X$ and class number divisible by three have a larger 3-rank than their real quadratic mirror. The excess over two thirds is at least a positive constant times $X^{5/6}$ **in the count of fields**. I give an exact finite identity for that excess. It also gives a direct arithmetic test for the trivial-group case of the Cohen–Lenstra conjecture. [Original problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Lean identities](ScholzMomentBalances.lean)

## Count one field at a time

The 3-rank is the number of independent elements of order three. For a negative fundamental discriminant $D$, its real mirror has discriminant $D^*=-3D$ if $3\nmid D$ and $D^*=-D/3$ otherwise. Write $T=3^{r_-}$ and $U=3^{r_+}$ for the sizes of the subgroups killed by three. Use $U=1$ at $D=-3$. Let $m=(T-1)/2$ and $n=(U-1)/2$. Hasse identifies these as the numbers of cubic fields of discriminants $D$ and $D^*$, respectively. Scholz shows that $T=3U$ (a **jump**) or $T=U$ (equal ranks). [Reflection and cubic fields](https://www.math.u-bordeaux.fr/~kbelabas/research/mean3-99.pdf)

In any finite sample let $N$ count all fields, $V$ count those with $T>1$, $J$ count jumps, and put $M=\sum m$, $P=\sum n$. Define $L=2\sum_{\rm equal,\ n>0}(n-1)$. Then

$$3J-2V=M-3P+L,\qquad L\ge0. \tag{1}$$

On a jump, $m=3n+1$ and both sides contribute one. At equal ranks with $n=0$ both contributions vanish. At equal ranks with $n>0$ both contributions are $-2$. This proves (1) with each field counted once. For each of the ramified and unramified families at three, the cubic counting theorem gives $M-3P=c_iX^{5/6}+O_\epsilon(X^{2/3+\epsilon})$ with $c_i>0$. On $(X,2X]$ the leading coefficient becomes $(2^{5/6}-1)c_i$. This proves the two-thirds bound in each family and each such interval. [Coefficients, cutoffs and sign proof](ScholzRankJumps.md) · [Bhargava, Taniguchi and Thorne, Theorem 1.3 and Table 1](https://arxiv.org/pdf/2107.12819)

## A check on the conjectured trivial-group frequency

Put $\gamma_3=\prod_{i\ge1}(1-3^{-i})=0.5601260779\ldots$. Because $(M-3P)/N\to0$, equation (1) gives an equivalence with the original denominator:

$$\frac{N-V}{N}\longrightarrow\gamma_3
\quad\Longleftrightarrow\quad
\frac{3J-L}{N}\longrightarrow 2(1-\gamma_3). \tag{2}$$

On a jump $m-n=2n+1$. At equal ranks $m-n=0$. Thus $J\le M-P$, and $(M-P)/N\to1/3$ by the same cubic main terms. The trivial-group prediction alone forces

$$0.2932492814\ldots=\tfrac23(1-\gamma_3)
 \ \le\ \liminf J/N\ \le\ \limsup J/N\ \le\ 1/3. \tag{3}$$

These endpoints are sharp from the predicted **entire imaginary group law**, the mirror rank inequality and the two unconditional first means alone. To check this, draw an imaginary group from the Cohen–Lenstra law and let $p_0=\gamma_3$, $p_1=3\gamma_3/4$ be its rank-zero and rank-one probabilities. The law has $\mathbb E T=2$. Mark a group of positive rank as a jump with a probability depending on its rank, and set $U=T/3$ if marked and $U=T$ otherwise. The real first mean $\mathbb E U=4/3$ requires $\mathbb E[T\,1_{\rm jump}]=1$. For the upper endpoint mark only rank one, with probability $1/(3p_1)$. For the lower endpoint mark every rank at least two and mark rank one with probability $(p_0+3p_1-1)/(3p_1)$. Both probabilities lie in $[0,1]$ because $1/2<\gamma_3<2/3$. Substitution gives the two endpoints in (3), and mixing the two choices fills the interval. These are abstract joint laws. Determining where the actual fields lie requires arithmetic information on the rank jumps. [Cohen–Lenstra rank probabilities and elementary moments](RankMomentEnvelope.md)

## Disjoint field pairs with opposite 3-Sylow answers

Siyun Lee, Yoonjin Lee and Jinjoo Yoo proved $V(X)\gg X^{17/18}$ with the absolute discriminant cutoff. Equation (1) transfers this bound to $J(X)$. In the subfamily with $3\mid D$ there is also the separate input $V(X)\gg_\epsilon X^{9/10-\epsilon}$. Heath-Brown's conditions (1)–(3) count distinct positive squarefree $d$ with $3\mid d$ and $3\mid h(-d)$. Taking $d\le X/4$ ensures $|D|\le X$. His corrigendum addresses the real quadratic argument. These two estimates concern the cumulative count through $X$. [Lee, Lee and Yoo](https://doi.org/10.1142/S1793042123500306) · [Heath-Brown's paper, including the congruences](https://www.researchgate.net/publication/254388033_Quadratic_Class_Numbers_Divisible_by_3) · [Heath-Brown's corrigendum](https://arxiv.org/pdf/1009.4630)

Fix a squarefree $Q$ coprime to 6. In every cell $\tau$ with specified splitting or ramification at each prime of $6Q$, pair jump fields with fields of trivial 3-Sylow group. Write $Z_\tau$ for the number of trivial fields. Since $J_\tau\le M_\tau-P_\tau$ and $Z_\tau\ge N_\tau-M_\tau$, the number of jumps left without a partner satisfies

$$(J_\tau-Z_\tau)_+\le (2M_\tau-P_\tau-N_\tau)_+,\qquad y_+=\max(0,y).$$

In each cell the main terms of $M_\tau$ and $P_\tau$ are $1/2$ and $1/6$ times the quadratic main term $N_\tau^{(0)}$. The expression inside the positive part thus has a nonpositive main term $-N_\tau^{(0)}/6$. The absolute cubic secondary coefficients sum to $O(1)$ over the cells since their relative local masses sum to one. Summing the uniform cubic and quadratic errors shows that at most

$$O_\epsilon\!\left(X^{5/6}
 +3^{\omega(Q)}(Q^{2/3}X^{2/3+\epsilon}+Q\sqrt X)\right) \tag{4}$$

jumps lack a partner. Here $\omega(Q)$ counts distinct prime factors. The same estimate holds after restricting both fields to $3\mid D$. [Local mass calculation and quadratic sieve](ScholzRankJumps.md#opposite-answers-with-the-same-small-prime-data) · [Uniform cubic counting theorem](https://arxiv.org/pdf/2107.12819)

For $Q\le X^{5/12-\delta}$, the cubic error exponent is below $17/18$ since $2/3+(2/3)(5/12)=17/18$. The quadratic error exponent is at most $11/12-\delta$, and $3^{\omega(Q)}=X^{o(1)}$ uniformly. Thus at least $cX^{17/18}$ disjoint pairs through $X$ share every status at $6Q$ and disagree on whether the 3-Sylow group is trivial. The prime number theorem permits all primes up to $(5/12-\delta)\log X$ with a slightly smaller margin in the product bound. For the 3-ramified subfamily the same proof gives $\gg_{\epsilon,\delta} X^{9/10-\epsilon}$ pairs for $Q\le X^{7/20-\delta}$. Use the Heath-Brown exponent loss smaller than both $\epsilon$ and the saving in (4). These bounds count pairs across all patterns together. Individual prescribed patterns have the separate estimates in the earlier note. [Dyadic and individual-pattern bounds](ScholzRankJumps.md)

## The next arithmetic moment

The number of surjections to $C_3^2$ is $B(T)=(T-1)(T-3)$. Let $S_-=\sum B(T)$, $S_+=\sum B(U)$, $S_{+,J}=\sum_{\rm jump}B(U)$ and $P_J=\sum_{\rm jump}n$. Expanding $B(3U)$ on the jump fields gives

$$S_-=S_+ +8S_{+,J}+48P_J,\qquad 2P_J=M-P-J.$$

The two-generator hypothesis in the registered moment problem, $S_-/N\to1$, is therefore equivalent to $(S_+ +8S_{+,J}-24J)/N\to-7$, since $24(M-P)/N\to8$. This isolates a real-mirror second moment with a mark for rank jumps. The original prediction for each individual group does not control an unbounded moment without a tail estimate. [Registered arithmetic reduction](RankSliceMoments.md)

PARI enumerated the cubic fields and independently computed the two quadratic class groups through $|D|=100{,}000$. The census gives $N=30{,}392$, $V=11{,}500$, $J=8{,}391$, $M=12{,}142$, $P=3{,}337$, $L=42$. Equation (1) reads $2{,}173=2{,}131+42$. The second-moment identity reads $10{,}272=336+8\cdot0+48\cdot207$. Four Lean declarations verify the two finite identities and the inequalities used above. The limiting relation (2), the second-moment limit, and the original odd-prime conjecture remain open. [Reproducible field check](check-scholz-rank-jumps.gp) · [Lean proof](ScholzMomentBalances.lean)

Syxtek (GitHub **Atlascassiel**), with Codex. The arithmetic inputs are due to Scholz, Hasse, Bhargava, Taniguchi, Thorne, Heath-Brown, Lee, Lee and Yoo.
