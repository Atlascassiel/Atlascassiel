# A secondary term for 3-torsion in imaginary quadratic mirror pairs

Order imaginary quadratic fields by absolute fundamental discriminant. Pair each field with its real quadratic mirror. Give the imaginary field one unit of weight for each ideal class killed by 3. The weight coming from pairs with equal 3-ranks eventually **exceeds** the weight coming from pairs whose imaginary 3-rank is larger. The difference divided by $X^{5/6}$ tends to a positive constant of approximately $0.126$. Each weight separately is asymptotic to the number of fields.

I derived this from Scholz's reflection theorem, Hasse's cubic correspondence, and the local cubic-field counts of Bhargava, Taniguchi and Thorne. Belabas previously studied a weighted reflection law using the *real* field's discriminant and 3-torsion. His corrigendum, prompted by Dongho Byeon, gives $1/4$ for the larger-imaginary-rank case in that convention. The weight and cutoff used here both come from the imaginary field in the Left to Solve statement. [Belabas’s corrigendum](https://doi.org/10.1112/S0010437X04000430) · [Bhargava, Taniguchi and Thorne, Theorems 1.2–1.3 and Table 1](https://arxiv.org/pdf/2107.12819)

## The exact finite count

For a negative fundamental discriminant $D$, set $D^*=-3D$ if $3\nmid D$ and $D^*=-D/3$ otherwise. The number $D^*$ is the fundamental discriminant of the real mirror. At $D=-3$ use the trivial class group for $D^*=1$. Write $T$ and $U$ for the sizes of the respective imaginary and real groups of classes killed by 3. Scholz’s theorem gives $T=U$ or $T=3U$. The 3-rank is $\log_3 T$ for the imaginary field and $\log_3 U$ for its mirror. [Scholz’s theorem and the mirror discriminant](https://www.math.u-bordeaux.fr/~kbelabas/research/mean3-99.pdf)

Let $N$ count the imaginary fields through $X$. Let $M$ count the cubic fields of negative fundamental discriminant in the same range. Let $P$ count the cubic fields at the mirror discriminants. Write $W_{\rm equal}$ and $W_{\rm jump}$ for the imaginary torsion weights in the two cases. Hasse's correspondence associates $(T-1)/2$ cubic fields to $D$ and $(U-1)/2$ to $D^*$. In the larger-rank case $T=3(T-U)/2$. In the equal-rank case $T-U=0$. Summing gives

$$W_{\rm jump}=3(M-P),\qquad W_{\rm equal} = N-M+3P,\qquad W_{\rm equal}-W_{\rm jump} = N-4M+6P.$$

The mirror map identifies the cubic count $P$ with the sum of two real cubic counts. Take positive fundamental discriminants divisible by 3 through $3X$, and positive fundamental discriminants coprime to 3 through $X/3$. The two cutoffs matter for the secondary term. [Finite counting identities](ReflectionWeights.lean)

## The coefficient

Put $a=1/(2\pi^2)$. Let $b>0$ be the absolute value of the secondary coefficient for **positive** fundamental cubic discriminants in equation (3) of Bhargava, Taniguchi and Thorne. Explicitly,

$$b=\frac{-4\zeta(1/3)}{5\Gamma(2/3)^3}\prod_{p\ \mathrm{prime}}\left(1-\frac{p^{1/3}+1}{p(p+1)}\right).$$

Here $\zeta$ is the Riemann zeta function and $\Gamma$ is the gamma function. The Euler product converges to a positive number, and $\zeta(1/3)<0$. For the negative count the two coefficients are $3a$ and $-\sqrt3\,b$. The number of negative fundamental discriminants satisfies $N=6aX+O(\sqrt X)$. [Cubic counts, equations (2)–(4)](https://arxiv.org/pdf/2107.12819) · [Quadratic discriminant count](https://www.math.u-bordeaux.fr/~kbelabas/research/mean3-99.pdf)

To obtain $P$, exclude totally ramified cubic algebras at every prime, as required for fundamental cubic discriminants. At 3 the remaining main-term masses split as $1/4$ ramified and $3/4$ unramified. After rescaling the two cutoffs, $3/4+(3/4)/3=1$, so the leading term of $P$ is $aX$.

For the secondary masses let $t=3^{-1/3}$. After removing the common factor in Table 1, the three unramified rows sum to

$$U_3=(1+t)^3/6+(1+t)(1+t^2)/2+(1+t^3)/3=(1+t)(1+t^2).$$

The partially ramified row has mass $R_3=t^3(1+t)^2$. Thus the ratio of the mirror secondary coefficient to the unrestricted positive one is

$$L=\frac{3^{5/6}R_3+3^{-5/6}U_3}{R_3+U_3}
  =\sqrt t\,\frac{1+t+t^2+t^4}{1+t^2+t^3+t^4}
  =0.97926477\ldots.$$

It follows that $M=3aX-\sqrt3\,bX^{5/6}+O_\epsilon(X^{2/3+\epsilon})$ and $P=aX-bLX^{5/6}+O_\epsilon(X^{2/3+\epsilon})$. Substitution gives

$$W_{\rm equal}-W_{\rm jump} = 2b(2\sqrt3-3L)X^{5/6}+O_\epsilon(X^{2/3+\epsilon}).$$

To check the sign, put $H=1+t^2+t^3+t^4$. Multiplying $2\sqrt3-3L$ by $t^{3/2}H>0$ gives $2H-3t^2(1+t+t^2+t^4)=(1-t)(4+3t)/3>0$. Taking $0<\epsilon<1/6$ proves the eventual strict inequality. Both leading weights are $6aX$. The ratio $W_{\rm jump}/(W_{\rm equal}+W_{\rm jump})$ therefore approaches $1/2$ from below. This ratio weights ideal classes. The unweighted frequency of each entire Sylow type in the original conjecture remains open. [Local mass table](https://arxiv.org/pdf/2107.12819) · [Exact sign calculation](ReflectionWeights.lean)

## A consequence for the number of fields

There is also a direct one-sided result for the original target $p=3$, $G$ trivial. Let $N_0(X)$ count fields with trivial 3-Sylow subgroup. Every field with nontrivial 3-torsion contributes at least one cubic field to $M$. Thus $N_0\ge N-M$. In the notation above this gives

$$\liminf_{X\to\infty}\frac{N_0(X)-N(X)/2}{X^{5/6}}\ \ge\ \sqrt3\,b.$$

In particular the count exceeds half the fields for all sufficiently large $X$. The leading lower bound $1/2$ falls short of the conjectured limiting proportion $\prod_{j\ge1}(1-3^{-j})$. The gap in the inequality is exactly half the sum of $T(D)-3$ over fields of 3-rank at least two. [Finite torsion identity](TorsionCounts.lean) · [Fundamental cubic-field asymptotic](https://arxiv.org/pdf/2107.12819)

Let $J(X)$ count fields whose imaginary rank is larger. Each such field contributes at least three to $W_{\rm jump}$. Thus $J(X)\le W_{\rm jump}/3$. Also Cauchy–Schwarz gives $W_{\rm jump}^2\le J(X)\sum_{|D|\le X}T(D)^2$. Heath-Brown and Pierce bound the last sum by $O_\epsilon(X^{23/18+\epsilon})$. Their squarefree-radicand cutoff covers these fundamental discriminants because the absolute radicand is at most $|D|$. Since $W_{\rm jump}\sim 6aX$, this proves $J(X)\gg_\epsilon X^{13/18-\epsilon}$. The limiting unweighted fraction is still undetermined. [Heath-Brown and Pierce, Corollary 1.4](https://arxiv.org/pdf/1409.3177)

## Numerical checks

| Absolute discriminant limit | Imaginary fields | Equal-rank weight | Larger-rank weight | Difference | Difference divided by $X^{5/6}$ |
|---:|---:|---:|---:|---:|---:|
| 100,000 | 30,392 | 28,261 | 26,415 | 1,846 | 0.12577 |
| 400,000 | 121,592 | 114,804 | 109,110 | 5,694 | 0.12219 |

Separate real and imaginary class-group computations agreed with the cubic counts at each discriminant in both rows. At the larger cutoff the negative, positive 3-ramified, and positive 3-unramified cubic counts were 51,161, 11,319 and 3,472. These reproduce both weights. To run the larger comparison, change the final function call to `mirror_weights(400000,1)`. The script estimates the coefficient with primes through one million. The omitted factors lie between $1-3P^{-2/3}$ and $1$ at prime cutoff $P$, by summing $2n^{-5/3}$ for $n>P$. [Reproduce the counts and coefficient](check-reflection-weights.gp)

The same comparison fails at order nine. At $D=-3387$ the class groups in the pair are $C_{12}$ and $C_9$. The imaginary field has zero cyclic factors divisible by nine and its real mirror has one. At $D=-208084$ the groups are $C_{18}\times C_9$ and $C_6$, so the difference goes the other way and is two. PARI certified all four class groups. These examples rule out carrying the two-case rank argument over to the next layer. [Certified mirror examples](check-reflection-weights.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex.
