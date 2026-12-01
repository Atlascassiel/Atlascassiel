# What the Fourier frequencies determine about 3-rank

I isolated a computable part of the second moment over **all** imaginary quadratic fields in a discriminant interval. Frequencies close to small rationals contribute $3X/(4\pi^2)+o(X)$ to the Fourier energy of the cubic-field counts. The prediction for the remaining frequencies is $3X/(2\pi^2)+o(X)$. I can also recover the exact 3-rank from those remaining frequencies for all but $O_\epsilon(X^{63/64+\epsilon})$ fields. Their limiting rank distribution and the predicted second moment remain open. [Registered conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier calculation at nearby discriminants](CubicCollisionFactors.md)

## Counts and frequencies

Take an integer $X$ and count $X<d\le 2X$. Put $f_d=1$ when $-d$ is a fundamental discriminant and $f_d=0$ otherwise. At a field, let $r_d$ be the dimension of its class group's 3-torsion over $\mathbb F_3$. Put $m_d=(3^{r_d}-1)/2$ there and $m_d=0$ elsewhere. Hasse's correspondence identifies $m_d$ with the number of cubic fields of discriminant $-d$. Write $N_X=\sum f_d$ and $P_X=\sum m_d(m_d-1)$. This last sum counts ordered pairs of distinct order-three lines **in the same field**. The first moment gives $\sum m_d=N_X/2+O_\epsilon(X^{5/6+\epsilon})$, and squarefree counting gives $N_X=3X/\pi^2+O(\sqrt X)$. [Taniguchi and Thorne, §§6.1 and 6.6](https://arxiv.org/pdf/1102.2914)

Define $e(t)=\exp(2\pi i t)$. For $j\bmod X$ take the finite Fourier transforms $M_j=\sum_dm_d e(-jd/X)$ and $F_j=\sum_df_d e(-jd/X)$. Write $G_j=M_j-F_j/2$. For a frequency set $S$, its energy is $E_S(H)=X^{-1}\sum_{j\in S}|H_j|^2$. The interval has exactly one representative of each residue modulo $X$, so Parseval's identity gives $E_{\rm all}(F)=N_X$.

Set $Q=\lfloor X^{1/32}\rfloor$ and $B=X^{1/64}$. Put $j$ in the **major arcs** $\mathcal A$ when the distance modulo one from $j/X$ to some reduced $a/q$ with $1\le q\le Q$ is at most $B/X$. The **minor arcs** $\mathcal I$ are the remaining mesh points. I obtain, for every $\epsilon>0$,

$$
\begin{aligned}
 E_{\mathcal A}(G)+E_{\mathcal I}(F)&\ll_\epsilon X^{63/64+\epsilon},\\
 E_{\mathcal A}(M)&=N_X/4+O_\epsilon(X^{127/128+\epsilon}),\\
 E_{\mathcal I}(M)&=P_X+N_X/4+O_\epsilon(X^{127/128+\epsilon}).
\end{aligned} \tag{1}
$$

Thus the predicted mean number of surjections to $C_3^2$ is one exactly when $E_{\mathcal I}(M)/N_X\to 1/2$. Each ordered pair of distinct lines contributes four surjections. The unconditional lower bound from (1) is $\liminf E_{\mathcal I}(M)/N_X\ge 1/4$.

## Why centering cancels the main term near small rationals

Fix $q$ and complete it to $s=64q\,\mathrm{rad}(q)\ll q^2$, where $\mathrm{rad}(1)=1$. A class $h\bmod s$ is admissible if $h\bmod16$ lies in $\{3,4,7,8,11,15\}$ and $p^2\nmid h$ for each odd $p\mid s$. Both counts vanish on all other classes. For each admissible class I use

$$
 \sum_{\substack{d\le Y\\ d\equiv h\bmod s}}(m_d-f_d/2)
 =k_{s,h}Y^{5/6}
 +O_\epsilon\!\left(Y^{18/23+\epsilon}s^{20/23+\epsilon}+\sqrt Y\right),
 \qquad |k_{s,h}|\ll_\epsilon s^{2/3+\epsilon}. \tag{2}
$$

Here the counts apply to all positive $d$ up to $Y$. To see the primary cancellation, first group the admissible residues by the squareclass of the signed discriminant in each $\mathbb Q_p$, $p\mid s$. These squareclasses fix the local quadratic algebras. Within each such family, Bhargava and Varma's Corollary 4 gives mean 3-torsion size two, hence mean $m_d=1/2$. The leading cubic-form density is uniform among residues in the same family. Indeed the change $F(uU,V)/u$ with $u$ a local unit preserves coefficient measure and the local cubic algebra, and multiplies the discriminant by $u^2$. Unit squares act transitively within each residue orbit of the given valuation and squareclass, including at two. The completion contains $64$ and the square of every odd prime dividing $q$, so each admissible residue fixes those squareclasses. The field density is uniform within the same orbit by additive measure, or by the following elementary count. [Bhargava and Varma, Corollary 4 and the twisted action (4)](https://arxiv.org/pdf/1401.5875) · [Taniguchi and Thorne, local main terms and (6.27)](https://arxiv.org/pdf/1102.2914)

Explicitly put $\delta(s)=(3/8)\prod_{p>2,\ p\mid s}(1-p^{-2})$. On one admissible residue the field sum equals $3Y/(\pi^2s\delta(s))+O(\sqrt Y)$. Expand the squarefree condition at primes outside $s$ by Möbius inversion. Each square $n^2$ with $(n,s)=1$ contributes $Y/(sn^2)+O(1)$ up to $n=\sqrt Y$. The omitted tail of the absolutely convergent main term is $O(\sqrt Y/s)$.

For the uniform error in the marked count, apply Taniguchi and Thorne's Theorem 6.5. Put $r=(h,s)$ and impose the corresponding local valuations. Detect the unit residue of $d/r\bmod s/r$ by character orthogonality, as in their (6.27). For a primitive character contributing to the resulting sum, its local conductor exponent $f_p$ satisfies $f_p+v_p(r)\le v_p(s)$. At $p>3$ the local cubic types on the fundamental locus are either unramified, detectable modulo $p$, or have discriminant valuation one. The latter give a linear factor and a ramified quadratic factor distinguished by a unit squareclass modulo $p$, detectable modulo $p^2$. The finitely many types at two and three cost bounded extra factors. The conductor in Theorem 6.5 is therefore $O(s)$. At most $O_\epsilon(s^\epsilon)$ local specifications occur. The character orthogonality sum is divided by its number of characters. This gives the error in (2), with one combined secondary coefficient. To bound that coefficient, evaluate the expansion at $Y=s^4$. The total marked count is $O(Y)$. Dividing the resulting bounds by $Y^{5/6}$ gives $O_\epsilon(s^{2/3+\epsilon})$. [Taniguchi and Thorne, §§6.4–6.6](https://arxiv.org/pdf/1102.2914)

Now write $j/X=a/q+\beta$ modulo one on a major arc. The rational phase is constant on each residue modulo $s$. Partial summation over $X<d\le2X$ costs $O(1+X|\beta|)=O(B)$. Summing (2) over at most $s$ classes gives

$$
 |G_j|\ll_\epsilon B\left(X^{5/6+\epsilon}Q^{10/3+\epsilon}
                +X^{18/23+\epsilon}Q^{86/23+\epsilon}\right).
$$

There are $O(Q^2(B+1))$ mesh points in the union. Squaring and dividing by $X$ bounds $E_{\mathcal A}(G)$ by

$$
 O_\epsilon\!\left(X^{2/3+\epsilon}Q^{26/3}B^3+
                     X^{13/23+\epsilon}Q^{218/23}B^3\right).
$$

With the stated $Q,B$ the first exponent of $X$ is $63/64$ and the second is smaller, apart from the arbitrary $\epsilon$.

## Why the fundamental discriminants have little minor-arc energy

Let $S=\{3,4,7,8,11,15\}\bmod16$. Then $f_d=1_S(d)\sum_{h\ {\rm odd},\,h^2\mid d}\mu(h)$. Truncate at $K=\lfloor\sqrt{Q/16}\rfloor$ for large $X$. At most $O(X/K+\sqrt X)=O(X/K)$ integers in the interval have a square divisor $h^2$ with $h>K$. The squared truncation error in the original coordinates is $O_\epsilon(X^{1+\epsilon}/K)$, by the divisor bound.

For each remaining $h$, the summand is supported on at most six progressions modulo $r=16h^2\le Q$. Its transform on one progression is a geometric sum bounded by $O(1/\|rj/X\|)$ on $\mathcal I$, where $\|t\|$ is distance to the nearest integer. There $\|rj/X\|>rB/X$, since the nearest fraction with denominator $r$ reduces to one of the allowed denominators. With $g=(r,X)$, the residues $rj\bmod X$ run through the multiples of $g$ exactly $g$ times. Summing the reciprocal squares beyond $rB/g$ gives $E_{\mathcal I}\ll X/(rB)$ for one progression. Apply the triangle inequality to the Fourier norm and sum $1/h$ up to $K$. The resulting energy bound is $O(X\log^2 X/B)$. Add the truncation error using Parseval. Both terms are $O_\epsilon(X^{63/64+\epsilon})$.

It now follows that $E_{\mathcal A}(F)=N_X+O_\epsilon(X^{63/64+\epsilon})$. In $M=F/2+G$ on $\mathcal A$, Cauchy–Schwarz bounds the cross term by $O_\epsilon(X^{127/128+\epsilon})$. This gives the second line of (1). Subtract it from $E_{\rm all}(M)=P_X+\sum m_d$ to get the third. For the centered transform one has the stronger exact identity

$$
 E_{\mathcal I}(G)=P_X+N_X/4-E_{\mathcal A}(G).
$$

It follows from $(m-1/2)^2=m(m-1)+1/4$ on fields and the zero weights at other integers. This explains how a nonnegative pair count can survive after the primary term has canceled.

## Recovering a rank or testing the trivial group

Reconstruct only the minor frequencies by setting $R(d)=X^{-1}\sum_{j\in\mathcal I}M_je(jd/X)$. The set is symmetric under $j\mapsto-j$, hence $R(d)$ is real. The reconstruction error has the exact identity

$$
 \sum_{X<d\le2X}|R(d)-(m_d-f_d/2)|^2
       = E_{\mathcal A}(G)+\tfrac14 E_{\mathcal I}(F).
$$

The two terms come from the two disjoint frequency sets. By (1), at most $O_\epsilon(X^{63/64+\epsilon})$ fields can have an error of $1/2$ or larger. On every other field, round $R(d)+1/2$ to obtain $m_d$ and then recover $r_d$ from $2m_d+1=3^{r_d}$. The simpler test $R(d)<0$ detects the trivial 3-Sylow group on that same set. Thus the discrepancy between the true and reconstructed frequency of **any** set of ranks is $O_\epsilon(X^{-1/64+\epsilon})$, uniformly in the set. [Lean proof of the projection identity and sign criterion](CubicFourierEnergy.lean)

For the trivial group at $p=3$, the registered conjecture is equivalent to the negative-sign fraction on fields tending to $\prod_{i\ge1}(1-3^{-i})$. Limits in the dyadic intervals used here and in cumulative discriminant order agree when either exists. This follows by taking differences in one direction and summing geometrically decreasing intervals in the other. Rounding integer endpoints affects bounded counts by $O(1)$ at each level. The transform is computed from the cubic counts themselves. Predicting its signs is an arithmetic problem that the reconstruction identity leaves open. Groups with the same 3-rank can also have different exponents.

## A smooth test for every rank threshold

The minor frequencies also give a bounded trigonometric sum for the rank distribution. Its evaluation runs over **all integers** in the interval and needs neither a field test nor a rounding decision. For $L\ge1$ define the normalized Fejér kernel

$$
 K_L(t)=\left|\frac1L\sum_{j=0}^{L-1}e(jt/L)\right|^2,\qquad
 S_k(X)=\frac1X\sum_{X<d\le2X}K_{3^k}\big(2R(d)+2\big),\quad k\ge1.
$$

Write $N_{\ge k}$ for the number of fields in the interval of 3-rank at least $k$. Uniformly for **every** $k\ge1$, including $k$ growing with $X$,

$$
 \left|S_k(X)-\frac{N_{\ge k}}{X}\right|
 \le \frac{4\pi^2}{3X}\left(E_{\mathcal A}(G)+\tfrac14E_{\mathcal I}(F)\right)
 \ll_\epsilon X^{-1/64+\epsilon}. \tag{3}
$$

To see why, first take an integer $n$. The finite geometric sum gives $K_L(n)=1$ if $L\mid n$ and zero otherwise. Every integer is an extremum since $0\le K_L\le1$. Thus $K'_L(n)=0$. Twice differentiating the finite cosine sum bounds the curvature everywhere by

$$
 |K_L''(t)|\le\frac{4\pi^2}{L^4}\sum_{a,b=0}^{L-1}(a-b)^2
     =\frac{2\pi^2}{3}(1-L^{-2}).
$$

Taylor's theorem now gives $|K_L(n+h)-1_{L\mid n}|\le(\pi^2/3)h^2$, independently of $n,L,h$. At a field the exact input $2(m_d-f_d/2)+2$ is $3^{r_d}$. At every other integer it is 2. Consequently $3^k$ divides this input exactly at the desired fields. Sum the Taylor bound and apply the exact reconstruction error identity. This proves (3). The ordinary cubic first moment also implies $N_{\ge k}/X\ll 3^{-k}$, since each of these fields contributes at least $(3^k-1)/2$ lines. In particular $S_{k(X)}(X)\to0$ unconditionally whenever $k(X)\to\infty$. [Lean proofs of the root-of-unity filter and the rank divisibility test](CubicFourierEnergy.lean)

For $k=1$, there are only two cosines to average. With $t=2R(d)+2$ the summand is $1/3+(4/9)\cos(2\pi t/3)+(2/9)\cos(4\pi t/3)$. The original trivial-group prediction at three is equivalent to

$$
 S_1(X)\longrightarrow \frac{3}{\pi^2}\left(1-\prod_{i\ge1}(1-3^{-i})\right).
$$

For example, the $X=65{,}536$ interval has 7,797 fields of positive rank and 167 of rank at least two. The corresponding filter means over all 65,536 integers are 0.124517 and 0.014201. These are approximations at this finite cutoff. Equation (3) controls their absolute error asymptotically. The claimed limiting value for $S_1$ is still open.

There is a precise limit to using bounded rank tests for the second moment. Replacing every rank $r$ by $\min(r,K)$ makes the ordered-pair count, divided by $X$, equal to $\sum_{k=1}^K 2\cdot 3^{k-1}(3^{k-1}-1)N_{\ge k}/X$. This follows by differencing $m_r(m_r-1)$ at successive ranks. Replacing the tail frequencies by the $S_k$ incurs $O_\epsilon(9^K X^{-1/64+\epsilon})$. For fixed $\eta>0$ with $\eta<1/128$ this tends to zero even for $3^K\le X^{1/128-\eta}$. The contribution above that range can carry large pair weights. Controlling it would require additional arithmetic information.

## Independent finite checks

I compared counts from reduced cubic coefficient data with counts from composition of reduced binary quadratic forms in PARI/GP. The comparison covered every integer in each listed interval. The table uses larger illustrative cutoffs than the asymptotic powers above. Energies are divided by the actual field count. The field at $d=5703$, for example, has four lines, so rank two and twelve ordered pairs. At $d=4115$ there are zero lines and the reconstruction has negative sign. [Coefficient enumeration](check-cubic-collision-windows.py) · [Independent Gauss composition](check-cubic-fourier-classes.gp) · [Certified Fourier calculations](check-cubic-fourier-energy.py)

| $X$ | $Q,B$ | Major frequencies | Fields | Ordered pairs | Incorrect ranks | Major energy/field | Minor energy/field |
| ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 | 4, 1 | 16 | 313 | 0 | 0 | 0.078871 | 0.240618 |
| 4,096 | 8, 1 | 52 | 1,244 | 24 | 0 | 0.097139 | 0.285498 |
| 16,384 | 14, 2 | 264 | 4,984 | 480 | 0 | 0.119858 | 0.367903 |
| 65,536 | 24, 3 | 1,096 | 19,905 | 2,004 | 0 | 0.157671 | 0.359888 |

The reconstruction recovered all 26,446 ranks and triviality signs. As a negative control at $X=4096$, choosing $Q=32,B=3$ removed 1,928 of the 4,096 frequencies. It produced 115 wrong ranks and two line counts that cannot occur at any rank. There were 115 wrong signs. Every rounding decision and sign in both tests had a strict certified margin. The fast Fourier calculation uses 128 fractional bits, integer square-root enclosures for the roots of unity, and an error radius below $2^{-60}$ on each reconstructed entry.

The code also checks (3) for $L=3,9,27$ in all four intervals and the negative control. It uses interval enclosures for linear interpolation on a 65,536-point cosine grid. In each of these 15 tests the entire error enclosure lay below three times the lower bound for the mean squared error in the shifted input. This is stricter than the theoretical coefficient $\pi^2/3$.

With Python 3 and PARI/GP installed, run the following from this directory. The Python check also runs without the optional reference file. Eleven finite Fourier and arithmetic declarations passed the Lean 4.33.1 build and axiom audit. David Loeffler contributed Mathlib's finite Fourier transform on $\mathbb Z/N\mathbb Z$. The arithmetic error estimates above are written proofs using the cited research. An upstream checker verdict on the registered conjecture would require a proof of the exact target. [Mathlib Fourier source](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/ZMod.html)

~~~sh
gp -qf check-cubic-fourier-classes.gp > fourier-classes.txt
python3 -B check-cubic-fourier-energy.py fourier-classes.txt
~~~
