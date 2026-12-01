# How much of the class-group rank do quotient counts determine?

Even if the predicted mean holds for **every cyclic 3-group**, a group probability model can have trivial-group probability as low as $1/2$ or arbitrarily close to one. Adding **every** abelian 3-group target with at most two generators narrows the sharp range to $(1/2,9/16]$. With three generators it becomes $[233/416,9/16)$. These statements cover targets of arbitrarily large exponent. The conjectured value for the actual imaginary quadratic fields is $0.5601260779\ldots$. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Merged moment reduction](https://lefttosolve.com/api/ledger?pr=116897)

I obtained these ranges by describing every possible rank distribution with the prescribed means. I also derived bounds using the measured means of the actual fields. Below $2^{40}$ the first four bounds miss the true count of trivial 3-groups by 19,063,925,994, 636,332,598, 4,831,083 and zero fields. The signs alternate. The last equality uses the absence of rank five in that finite census. There are infinitely many fields of rank at least five overall. [Census and source tables](LargeRankCensus.md) · [Levin, Yan and Wiljanen](https://arxiv.org/abs/1910.12276)

## Sharp bounds at every rank

Fix an odd prime $p$. The rank $r$ of a finite abelian $p$-group $A$ is the dimension of $A/pA$ over $\mathbb F_p$, or equivalently the least number of generators. A surjection is a homomorphism onto the entire target. Put $x_r=p^r$ and write

$$
 F_i(x)=\prod_{h=0}^{i-1}(x-p^h),\qquad
 g_i=F_i(p^i)=|\operatorname{GL}_i(\mathbb F_p)|,\qquad
 D_i=\prod_{h=1}^i(p^h-1).
$$

Empty products are one. There are $F_i(x_r)$ surjections onto $(C_p)^i$, since one chooses $i$ independent linear forms on $A/pA$. Write $m_i=\mathbb E F_i(x_r)$, with $m_0=1$. For $0\le j\le K$ set

$$
 a_{j,K}(m)=\frac1{g_j}\sum_{h=0}^{K-j}
       \frac{(-1)^h m_{j+h}}{p^{jh}D_h}. \tag{1}
$$

When the argument is omitted, all means equal one. Set $a_{K,K-1}(m)=0$. For any law with finite $m_K$, the probability of rank $j\le K$ lies between $a_{j,K}(m)$ and $a_{j,K-1}(m)$. The degree-$K$ expression is uppermost when $K-j$ is even. At rank zero with predicted means the endpoints are

$$ S_K=\sum_{h=0}^K(-1)^h/D_h,\qquad S_{K-1}.$$

Their distance is exactly $1/D_K$. The first is attained. The second can be approached arbitrarily closely; reaching it would force $m_K=0$. For $p=3$ the widths for $K=1,2,3,4$ are $1/2,1/16,1/416,1/33{,}280$. They enclose the Euler product $\prod_{i\ge1}(1-p^{-i})$. [Euler product verification](EulerMass.lean)

To prove (1), interpolate the rank-$j$ indicator at $x_0,\ldots,x_K$ by its Lagrange polynomial $L_{j,K}$. Its sign at higher ranks is $(-1)^{K-j}$ because exactly $K-j$ denominator factors are negative. For a law supported on the nodes, $m_i/g_i=\sum_r {r\brack i}_p\Pr(r)$, where the Gaussian coefficient counts $i$-dimensional subspaces. The inverse coefficients are $(-1)^{i-j}p^{\binom{i-j}{2}}{i\brack j}_p$. To verify the inverse, count nested subspaces in either order and use $\sum_h(-1)^hp^{\binom h2}{n\brack h}_p=\prod_{t=0}^{n-1}(1-p^t)$. This finite identity follows by expanding $\prod_{t=0}^{n-1}(1+zp^t)$ and taking $z=-1$. Substitution of $\,{j+h\brack j}_p/g_{j+h}=1/(g_jg_hp^{jh})$ gives (1). The two degree-$K$ polynomials agree on $K+1$ nodes, so $\mathbb E L_{j,K}(x_r)=a_{j,K}(m)$ for every law with finite $m_K$. The sign proves the bounds. [Lean proofs of interpolation and tail sign](RankMomentEnvelope.lean)

## All distributions that attain or approach the bounds

Assume $m_1=\cdots=m_K=1$, with $K\ge1$. For each $R\ge K$, there is one law $\nu_R$ on $0,\ldots,K-1,R$ with these means. Its mass at $R$ is $1/F_K(x_R)$. For $j<K$ put $Q_j=\prod_{0\le i<K,\,i\ne j}(x_j-x_i)$. Its other masses are

$$ \nu_R(j)=a_{j,K-1}-\frac1{(x_R-x_j)Q_j}. \tag{2} $$

Indeed, off the first $K$ nodes, $L_{j,K-1}(x)/F_K(x)=1/[(x-x_j)Q_j]$. Subtracting the contribution of rank $R$ from the interpolation equations gives (2) and all required moments, including total mass. At $R=K$ the masses are $a_{j,K}$. As $R\to\infty$ the low masses tend to $a_{j,K-1}$. Both lists are strictly positive on their supports, since the alternating sums in (1) start at one and their terms strictly decrease in absolute value for $p\ge3$. Each low coordinate in (2) is monotone between these two values. This proves sharpness for all $j$ at once. The limiting law on $0,\ldots,K-1$ loses its $K$th moment.

In fact **every** law $\mu$ with these means is the unique mixture $\sum_{R\ge K}\lambda_R\nu_R$, where $\lambda_R=F_K(x_R)\mu(R)$. These coefficients are nonnegative and sum to $m_K=1$. The mixture reproduces $\mu$ at ranks $\ge K$. Inverting the triangular system on $0,\ldots,K-1$ recovers every other mass. Thus the laws in (2) are precisely the extreme points. [Rational elimination and mixture checks](check-rank-moment-envelope.py)

Total variation distance $d_{\rm TV}$ is half the sum of absolute probability differences, or the largest probability difference on any set of ranks. Its exact supremum between two rank laws with the first $K$ predicted means is

$$
 \frac{W_K}{2},\qquad W_i=\frac{\prod_{s=0}^{i-1}(1+p^s)}{g_i}. \tag{3}
$$

By convexity it suffices to compare two extreme laws. For $K\le R<T$, the positive differences $\nu_R-\nu_T$ consist of the whole atom at $R$ and the differences at $j<K$ with $Q_j<0$. The atom decreases with $R$. Each positive low-rank difference is bounded by the difference between $R=K$ and $T\to\infty$ in (2). This limiting pair gives the supremum. Its sum of absolute differences equals the sum of the absolute coefficients of $m_K$ in (1), including $j=K$. The finite Gaussian product identity at $z=1$ evaluates that sum to $W_K$. At three the first three total-variation diameters are $1/2$, $1/12$ and $5/1404$.

## Why the bounds hold even with all higher exponents

At each rank $r$ I assign a random finite abelian group $A_r=\mathbb Z_p^r/pM\mathbb Z_p^r$. The entries of the square matrix $M$ are independent uniform $p$-adic integers, meaning they are uniform modulo each power of $p$. Each column lies outside the proper $\mathbb Q_p$-span of its predecessors almost surely, so the determinant is nonzero with probability one. The rank of $A_r$ is exactly $r$. Take $A_0$ trivial. This construction uses the random matrix model of Friedman and Washington. [Wood on random integral matrices](https://arxiv.org/abs/1504.04391) · [Fulman and Kaplan on successive ranks](https://arxiv.org/abs/1803.03722)

For each finite abelian $p$-group target $B$ of rank $b$,

$$ \mathbb E\,\#\operatorname{Sur}(A_r,B)=F_b(p^r). \tag{4} $$

Choose the images in $B$ of the $r$ free generators. They generate precisely when their reductions span $B/pB$. Each such spanning tuple has $|pB|^r$ lifts. For the resulting map $f$, the image under $f$ of a random column of $pM$ is uniform on $pB$. All $r$ columns map to zero with probability $|pB|^{-r}$. The factors cancel. The same random group construction works for all $B$. Therefore one can lift **any** rank law with $m_i=1$ for $i\le K$ to a group law with mean one for *every* target having at most $K$ generators. Conversely those target requirements include the elementary targets. This proves that (1)–(3) remain sharp with the infinite collection of target tests. [Finite matrix and quotient checks](check-rank-moment-envelope.py) · [Sawin and Wood on determining groups from moments](https://arxiv.org/abs/2210.06279)

At three the same extremal rank probabilities can coexist, exactly or arbitrarily closely as above, with the genuine first two terms in every fixed cubic discriminant progression and the leading major-arc Fourier mass. The previous cell construction applies to finite **rank** laws with mean cubic mark count $1/2$ and positive mass at ranks zero and one. If a law omits rank one, mix in an arbitrarily small amount of $\nu_K$ first. Independently choose $A_r$ at each field site of the assigned rank. Cubic mark counts depend only on $r$. For a fixed $B$, the number of surjections is at most $|B|^R$ when $R$ is the largest rank used. The independent centered counts satisfy the strong law, and intersecting over countably many targets preserves probability one. This produces alternative group assignments on genuine discriminants. Determining the true assignment's limiting frequencies is the remaining arithmetic problem. [Cell construction and progression error](ProgressionRearrangements.md)

## What the bounds say about the actual fields

Let $\mu_X$ be the measured rank distribution in a finite field sample and let $\pi_p$ be the rank law of the Cohen–Lenstra probability model. The sample means $m_i(X)$ give the bound

$$
 d_{\rm TV}(\mu_X,\pi_p)\ \le\ \frac12
       \left(W_K+\sum_{i=1}^{K}W_i|m_i(X)-1|\right). \tag{5}
$$

To prove it, set $\lambda_R=F_K(x_R)\mu_X(R)/m_K(X)$ and $\widetilde\mu=\sum\lambda_R\nu_R$. If $m_K(X)=0$, use $\lambda_K=1$. The interpolation equations give each low-rank mass as $a_{j,K-1}(m)$ minus $m_K(X)\sum_R\lambda_R/[(x_R-x_j)Q_j]$. Subtract the corresponding equations for $\widetilde\mu$. For each $i<K$ the sum of absolute coefficients of $m_i-1$ is $W_i$ by the same Gaussian identity. For $m_K-1$, the absolute low-rank coefficients and the high-rank atom $1/F_K(x_R)$ decrease with $R$. Their sum is at most its value $W_K$ at $R=K$. This bounds $d_{\rm TV}(\mu_X,\widetilde\mu)$ by the weighted error in (5). The model has the predicted moments, so (3) bounds the remaining distance. The argument applies to any law with the required finite moments.

The weights decay on the scale $p^{-K(K+1)/2}$ because $W_K=2\prod_{s=1}^{K-1}(1+p^{-s})/D_K$. For the 334,211,458,670 fields below $2^{40}$, the first four measured means alone certify a rank-distribution distance below **0.012245**. The measured individual rank frequencies permit a closer comparison. [Mosunov and Jacobson](https://arxiv.org/abs/1502.07953) · [Census sources and the ten-field discrepancy in group shapes](LargeRankCensus.md)

The measured bound at rank zero also has an exact arithmetic remainder. For $r>K$, factoring the defining product gives $|L_{0,K}(p^r)|=p^{K(K+1)/2}{r-1\brack K}_p$. It vanishes on ranks $1,\ldots,K$. Thus, with $N_r(X)$ the true rank-$r$ count and $N(X)$ the number of fields,

$$
 (-1)^K\big(a_{0,K}(m(X))-\mu_X(0)\big)
 =\frac{p^{K(K+1)/2}}{N(X)}
       \sum_{r>K}{r-1\brack K}_p N_r(X). \tag{6}
$$

At three and $K=1$, each rank-two field contributes three whole fields to the difference before division by $N(X)$. Through absolute discriminant $X$, Lee, Lee and Yoo give $\gg X^{2/3}$ fields of rank at least two. The lower bound formed with the measured first moment therefore misses the true proportion by $\gg X^{-1/3}$. For $K=2,3,4$, the rank-five family of Levin, Yan and Wiljanen gives a difference in the indicated direction of $\gg_K X^{-29/30}/\log X$ for every sufficiently large cumulative cutoff. Both lower estimates tend to zero and allow the proposed limit. [Lee, Lee and Yoo](https://pure.ewha.ac.kr/en/publications/infinite-families-of-class-groups-of-quadratic-fields-with-3-rank/) · [Levin, Yan and Wiljanen](https://arxiv.org/abs/1910.12276)

In $65{,}536<|D|\le131{,}072$ there are 19,905 fields. Exactly 12,108 have rank zero, 7,630 rank one and 167 rank two. The first measured bound counts 11,607 trivial groups. The difference is $501=3\cdot167$. The second bound gives exactly 12,108. Binary cubic coefficient enumeration and reduced quadratic form composition agreed field by field on 26,446 fields over four intervals. The script also checks 128 extremal moment systems by rational elimination, 1,152 total-variation comparisons and 70 quotient averages over 26,921 finite relation matrices. Seven finite identities passed Lean. The probability, extremality and field-count arguments are written proofs. [Lean source](RankMomentEnvelope.lean) · [Verification program](check-rank-moment-envelope.py) · [Independent PARI input](check-cubic-fourier-classes.gp)

~~~sh
gp -qf check-cubic-fourier-classes.gp > fourier-classes.txt
python3 -B check-rank-moment-envelope.py fourier-classes.txt
~~~

Syxtek (GitHub **Atlascassiel**), working with Codex. Cohen and Lenstra proposed the distribution. Already at three the missing estimate includes the mean of surjections to $C_3^2$, which counts pairs of independent characters of the **same field**. The full conjecture covers every odd prime and every individual group. [Arithmetic step R2.H1](https://lefttosolve.com/api/problems/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R2.H1) · [Equivalent degree-nine counting problem](NonicSecondMoment.md)
