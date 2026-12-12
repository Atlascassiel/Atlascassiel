# The error at three in the largest odd and even differences

I next [computed the local transform when the determinant has one factor of 3](TernaryMark.md#the-table-at-three) and [proved a restriction at odd prime squares](TernaryMark.md#a-cubic-condition-at-odd-prime-squares).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I can recover the error under study from a signed sum over rare large observations.** The measurements are translated lattice counts. Compare the odd translates with the even translates, with the weights below. Use only the first and last $O(\sqrt B)$ sample positions out of about $B^{4/5}$ positions. There is no measurement at zero.

The average of the full comparison tends to zero. Keeping just the differences of absolute value **greater than $B^{2/5}$** and reversing their signs recovers the original error up to a power saving. These large differences can be analyzed using one direction at a time. Contributions where two independent directions simultaneously approach the relevant half-integer are negligible in the weighted average. I give [an example](#why-the-signs-still-matter) of why the result about the full average alone cannot settle the question.

**I still need cancellation in this signed tail.** These are written estimates for review, conditional on the earlier counting arguments. [Nine Lean results](ParityTails.lean) cover finite algebra and integer inequalities. The predicted second moment 6 at 3 and the [full odd-prime distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open. I use the parametrization of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf).

## The comparison

Keep [the counts and cuts from the paired grids](PairedGrids.md#the-paired-grids). Fix the real test and $L,u,\delta,H$ before taking $B$ large. Here $B$ is the fourth root of the discriminant scale. Each primary tuple $q=(v,a,b,c)$ has $abc-v^3=sr$ with $r\asymp B^3$. For one pattern of actual lines $\mathcal L$, let $\Lambda$ be its lattice. Use
$$
A(t)=\sum_{n\in\Lambda}P_q(n) f_{q/B}\left(\frac{n-Krt e_3}{B^2}\right),
\quad M=\frac{B^6}{r^2}\overline P_q\int f_{q/B},
\quad X=A(0)-M.
$$
Here $P_q$ is the mark of period $K$ and $e_3=(0,0,1)$. Write $\langle Y\rangle=B^{-4}\sum_{q,\mathcal L}Y$. Thus the original signed error is $\langle X\rangle$.

Let $P$ range uniformly over the integers $Q\le P<2Q$, and set
$$
Q=B^{4/5},\qquad R=2\lfloor B^{1/2}/2\rfloor,\qquad T=B^{2/5}.
$$
For each pattern form
$$
D=\sum_{h=1}^{R-1}(1-h/R)
 \begin{cases}1-2/R&h\ \text{odd},\\-1&h\ \text{even}\end{cases}
 \big(A(h/P)+A(-h/P)\big).
\tag{1}
$$
The weights sum to zero. For large $B$, $2R<P$ and the closest shift to zero has physical distance $Kr/P\gg B^{11/5}$, larger than the support width $O(B^2)$. These shifts give consecutive points on each side of zero, as in [the sample positions within the rows](PairedGrids.md#a-check-within-each-row), with denominator $P$ here. Formula (1) uses the actual samples directly.

For some $\kappa>0$ at fixed cutoffs I get
$$
\begin{aligned}
 \left\langle\left|\mathbb E_P D\right|\right\rangle &\ll B^{-\kappa},\\
 \left\langle\left|X+\mathbb E_P\big[D\,\mathbf1_{|D|>T}\big]\right|\right\rangle &\ll B^{-\kappa},\\
 \mathbb E_P\left\langle\mathbf1_{|D|>T}\right\rangle &\ll B^{-2/5-\kappa}.
\end{aligned}
\tag{2}
$$
In the first two lines take the absolute value **after** the grid-size average and **before** adding up the patterns. In the second line apply the threshold to each $D$ separately. In the last line the count uses the same normalization $B^{-4}$.

## The frequency weight

Write $\mathrm e(t)=\exp(2\pi i t)$. On a given pattern the [marked Poisson formula](HesseFrequencies.md#frequency-formula-including-the-markings) gives
$$
A(t)-M=\sum_{0\ne w=(x,y,z)\in r\Lambda^*}b_w\,\mathrm e(-zt),\qquad
b_w=\frac{B^6}{r^2}\widehat f_{q/B}\left(\frac{B^2 w}{Kr}\right)\mathcal P_{q,r}(w).
$$
Here $\Lambda^*$ denotes the dual lattice. The line multiplicity is already in the sum over patterns. The terms at opposite $w$ are complex conjugates.

Use the Fejér kernel and its weighted translates
$$
F_n(t)=\frac1n\left|\sum_{i=0}^{n-1}\mathrm e(it)\right|^2,\qquad
K_R(t)=(1-1/R)F_R(t-1/2)+R^{-1}F_R(t).
$$
Then
$$
\boxed{\displaystyle D=X-\sum_{w\ne0} b_w K_R(z/P).}
\tag{3}
$$
For a direct proof expand $R^2 K_R(t)$ as a sum over $0\le i,j<R$. The coefficient at that pair is $(R-1)(-1)^i(-1)^j+1$. The diagonal gives $R^2$. For $|h|$ between 1 and $R-1$ there are $R-|h|$ pairs with $i-j=h$. Negating these terms and dividing by $R^2$ gives exactly (1). Also $K_R(0)=1$ since $R$ is even. This proves the assertion for constants, including any nonzero vector with $z=0$. See [balanced and multiplier](ParityTails.lean).

## Estimates used in the proof

Put $\sigma=10^{-14}$ and $\tau=10^{-30}$. The choices make the exponents explicit. They have no practical significance for finite heights. In bounds below $\kappa$ may decrease to a smaller positive constant.

**Frequency counts.** Write $\mathcal W=\{w\in r\Lambda^*:0<\|w\|_\infty\le B^{1+\tau}\}$, and $V=\sum_{w\ne0}|b_w|$ on a pattern. I use the following consequences of [the projection estimate (4)](ShiftedCounts.md#how-much-mass-can-one-coordinate-carry).

* $\langle V\rangle\le B^{o(1)}$. The sum over $\|w\|_\infty>B^{1+\tau}$ costs less than any fixed negative power, even multiplied by $R$. This follows from uniform smooth decay for any fixed $\tau>0$.
* The normalized sum of $V$ over any $O(B^{4-\xi})$ primary tuples saves a power for every fixed $\xi>0$. Use a smaller $\xi$ in the cited bound if necessary. In particular for any fixed $c>0$, $\langle V\mathbf1_{V>B^c}\rangle\ll B^{-\kappa}$. The first estimate gives at most $B^{4-c+o(1)}$ such patterns, thus at most that many primary tuples.
* We have $\langle\#\mathcal W\rangle\ll B^{16\tau+o(1)}$. For nonzero cubic levels use [the balanced count](FourProjections.md#four-steps-and-their-costs) with box size $B^{1+4\tau}$ since the level $j$ has size $O(B^{1+3\tau})$. For zero levels use [the exact-zero bound](HesseFrequencies.md#an-estimate-for-exact-zeros). The number of line choices is $B^{o(1)}$. The count applies even when the Fourier coefficient vanishes.
* We may discard all primary tuples having a pattern with either of the following properties, at a cost $O(B^{-\kappa})$ in normalized $V$:
  1. Some $w\in\mathcal W$ has $|z|<B^{1-\sigma}$.
  2. Some nonzero $w\in r\Lambda^*$ has $\|w\|_\infty\le B^{1+4\sigma}$ and $|z|\le B^{9/10}$.

Indeed the unweighted counts in the proof of the projection estimate give a power saving in the number of these tuples. For the first use $\xi=\sigma/2$, for the second $\xi=1/100$. The allowed excess in the exponent of the frequency height there is $\xi/10^{10}$, respectively larger than $\tau$ and $4\sigma$. The available sets of third coordinates have at most $B^{1-\xi}$ entries for large $B$. These estimates include the exact-zero case separately. Apply the sparse primary bound to the resulting tuples.

**The grid-size average.** Write $\|t\|_{\mathbb R/\mathbb Z}$ for distance to the nearest integer. If $Q/4\le |z|\le B^{1+\tau}$, then for any center $c$ and $0<d\le1/2$,
$$
\Pr_P\big(\|z/P-c\|_{\mathbb R/\mathbb Z}\le d\big)
 \ll d+B^{-3/5+\tau}.
\tag{4}
$$
In fact $z/P$ crosses $O(1+|z|/Q)$ candidate integer translates of the target interval. Each has a preimage containing $O(1+dQ^2/|z|)$ integers by monotonicity and the derivative bound. Multiply and divide by the number of grid sizes. For $|z|<Q/4$ there is no hit within $d<1/4$ of the half-integer.

The geometric progression gives
$$
0\le F_R(t)\le\min(R,1/(4R\|t\|_{\mathbb R/\mathbb Z}^2))
$$
using only the first bound at integers. The estimate follows from $|\sin(\pi t)|\ge2\|t\|_{\mathbb R/\mathbb Z}$. Split into distances at most $1/R$ and successive doubled intervals starting there. By (4), at either center $c=0,1/2$ for $|z|\ge Q/4$ within our truncation,
$$
\mathbb E_P F_R(z/P-c)\ll 1,\qquad
\mathbb E_P\big[F_R(z/P-c)\mathbf1_{\|z/P-c\|_{\mathbb R/\mathbb Z}>\Delta}\big]\ll B^{-1/20},
\qquad \Delta=B^{-9/20}.
\tag{5}
$$
For example the second bound follows by summing $O((d+B^{-3/5+\tau})/(R d^2))$ over doubled distances from $\Delta$. For smaller $|z|$ the first kernel in $K_R$ is $O(1/R)$ and the second has coefficient $1/R$. Thus $\mathbb E_P K_R(z/P)\ll1$ on the entire truncation, also at $z=0$.

Finally for a nonzero integer $u_0$ with $|u_0|\le 4B^{3/2+\tau}$,
$$
\left|\mathbb E_P\,\mathrm e(u_0/P)\right|\ll Q/|u_0|.
\tag{6}
$$
The phase derivative is monotone of magnitude between $|u_0|/(4Q^2)$ and $|u_0|/Q^2<1/2$ for large $B$. Apply [the Kuzmin inequality in Noam Elkies, Exponential sums III, p. 1](https://people.math.harvard.edu/~elkies/M229.19/vdc.pdf#page=1) and divide by the number of grid sizes.

## Why only the large differences matter

For the first line of (2), take $w\in\mathcal W$ with $|z|>B^{9/10}$. On that mode the average of (1) costs at most
$$
O\left(\sum_{h=1}^{R-1}\frac Q{h|z|}\right)\ll B^{-1/10}\log B
$$
by (6). For the other modes in $\mathcal W$ use (3), the uniform average bound on $K_R$ and the sparse frequency count. The absolute tail and $\langle V\rangle$ prove the first line.

Call $w\in\mathcal W$ a hit when $\|z/P-1/2\|_{\mathbb R/\mathbb Z}\le\Delta$. Let $\mathcal H$ be the set of hits. Define
$$
J=\sum_{w\in\mathcal H}b_w F_R(z/P-1/2),\qquad
W=D-X+J.
$$
Each sum is real by symmetry. By (4) and the count of $\mathcal W$,
$$
\mathbb E_P\langle\mathbf1_{\mathcal H\ne\varnothing}\rangle
\ll B^{-9/20+16\tau+o(1)} .
\tag{7}
$$
Also $\mathbb E_P\langle |W|\rangle\ll B^{-\kappa}$. Indeed in (3) use (5) to remove the half-integer terms outside $\mathcal H$ and to replace $1-1/R$ by 1 on the hits. The integer-centered kernel costs $O(1/R)$ on average after applying its coefficient for $|z|\ge Q/4$. For smaller $|z|$ it costs at most one and the sparse count applies. The absolute tail handles the omitted frequencies.

With $D=X-J+W$ we have
$$
\left|D\mathbf1_{|D|>T}+J\right|
\le 2|W|+|X|\mathbf1_{2|X|>T}+2T\mathbf1_{J\ne0}.
\tag{8}
$$
When $J=0$ and $|D|>T$, either $|X|>T/2$ or $|W|>T/2$ and $|X|\le |W|$. When $J\ne0$, the left side is at most $|X|+|W|+T$ by the triangle inequality. This gives (8). See [tail_error](ParityTails.lean) for integers.

The right side has a power saving on averaging, by the bound on $W$, the large-$V$ estimate since $|X|\le V$, and (7) since $T=B^{2/5}$. Also $\langle|\mathbb E_P J-X|\rangle$ saves a power by the first line of (2) and the bound on $W$. This proves the second line of (2). For the last line, away from $\mathcal H\ne\varnothing$ a large difference requires $2|W|>T$ or $2|X|>T$. Apply the two bounds again and divide by $T/2$. This proves (2).

## A single direction suffices

In $J$, discard every observation unless the hits are nonempty and all are odd integer multiples, allowing both signs, of one shortest hit $w_*$. Call the result $J_1$. I get
$$
\boxed{\displaystyle
\mathbb E_P\left\langle |J-J_1|+
  \left|D\mathbf1_{|D|>T}+J_1\right|\right\rangle
\ll B^{-\kappa}.}
\tag{9}
$$
Here the shortest hit refers to membership in $r\Lambda^*$ and the distance test, regardless of a zero Fourier coefficient. In particular the vector need not be primitive in $\mathbb Z^3$.

Use the two exclusions in the frequency counts. Also remove primary tuples with a pattern having $\#\mathcal W>B^{\sigma/4}$. Their number saves a power by the bound on $\langle\#\mathcal W\rangle$. These exclusions cost a power saving in the average of $|J|$ by (5) and the sparse primary bound. It remains to consider the other tuples.

First suppose $w,w'\in\mathcal W$ are linearly independent. Denote their third coordinates by $z,z'$ and set $S=\lfloor B^\sigma\rfloor$. I claim
$$
\mathbb E_P\left[F_R(z/P-1/2)\mathbf1_{w'\in\mathcal H}\right]\ll B^{-\sigma}.
\tag{10}
$$
The indicator is at most $4 F_S(z'/P-1/2)/S$ for large $B$, since $S\Delta\to0$ and on the indicated interval the real part of every term in the length-$S$ geometric sum is at least $1/2$. Expand the product of kernels. Before the factor $4/S$, the coefficient for each pair $|h|<R,\ |l|<S$ has absolute value at most 1, and the constant index pair contributes 1.

For $|h|\le B^{3\sigma}$ and $(h,l)\ne(0,0)$, $hw+lw'$ is a nonzero vector of the same lattice $r\Lambda^*$ of height at most $B^{1+4\sigma}$. Hence $|hz+lz'|>B^{9/10}$ by the second exclusion. Formula (6) costs $O(B^{-1/10})$ for each such pair. After division by $S$ this part costs $O(B^{-1/10+3\sigma})$. For $|h|>B^{3\sigma}$ use $|z|\ge B^{1-\sigma}$ and $|z'|\le B^{1+\tau}$ to get
$$
|hz+lz'|\ge |h|B^{1-\sigma}/2.
$$
Thus summing (6) over these pairs and dividing by $S$ costs $O(B^{-1/5+\sigma}\log B)$. In both ranges $|hz+lz'|$ is within the upper limit of (6). Including the constant term proves (10).

When the hits span at least two directions, every hit has an independent partner among the hits. For each $w$ sum (10) over at most $B^{\sigma/4}$ choices of $w'$, then sum against $|b_w|$. This costs $O(B^{-3\sigma/4+o(1)})$ after normalization. This weighting is needed because the kernel can be as large as $R$.

Now take nonempty collinear hits. Choose a generator $w_0$ of the intersection of their real line with $r\Lambda^*$. Consider the positive multiples $mw_0$ that hit. Each $m$ is at most $B^{\sigma/4}$ because all smaller positive multiples are also in $\mathcal W$. Write $z_0$ for the third coordinate of $w_0$. There are odd integers $a_m$ with
$$
|2mz_0-Pa_m|\le2P\Delta .
$$
For any two such indices $m,n$, subtract $m$ times the second residual from $n$ times the first. The result is a multiple of $P$ of absolute value at most $2P\Delta(n+m)<P$. Hence $a_m/m=a_n/n$. See [common_center](ParityTails.lean).

Write that fraction as $b/d$ in lowest terms, $d>0$. Then $d\mid m$ and $a_m=(m/d)b$ is odd, so $m/d$ and $b$ are odd. Dividing the residual by $m/d$ shows $dw_0$ itself hits and is shortest. Negative multiples follow by symmetry. This proves the asserted restriction. Combining it with (8) proves (9).

## Two families of parallel planes

There is an equivalent real test for $J_1$. Whenever its one-direction condition holds, set
$$
\theta=z_*/P-1/2,\qquad \xi=\frac{B^2 w_*}{Kr}
$$
where $z_*$ is the third coordinate of the shortest hit. Either sign of the shortest hit works. Put
$$
J_2=\sum_{m\in\mathbb Z,\ m\ {\rm odd}} b_{m w_*} F_R(m\theta)
$$
and set $J_2=0$ when the condition fails. We have $\mathbb E_P\langle |J_2-J_1|\rangle\ll B^{-\kappa}$. Indeed for odd $m$, $m\theta$ agrees modulo one with $m z_*/P-1/2$. Every hit is included once. New terms inside $\mathcal W$ are off the indicated interval, so their absolute contribution saves a power by (5), or the $O(1/R)$ bound if $|m z_*|<Q/4$. Sum over all possible vectors to bound this even though $w_*$ depends on $P$. The omitted high frequencies again cost less than any fixed negative power.

Define two nonnegative period-one functions, using ordinary Euclidean area on the planes and Euclidean length in the denominator.
$$
\begin{aligned}
U_\xi(t)&=\frac{1}{|\xi|_2}\sum_{j\in\mathbb Z}
 \int_{\xi\cdot x=t+j} f_{q/B}(x)\,d{\rm area}(x),\\
G(t)&=\frac{B^6}{r^2K^3}\sum_{a_0\bmod K} P_q(a_0)
 U_\xi(t+w_*\cdot r^{-1}a_0/K).
\end{aligned}
$$
Here $a_0$ ranges over three-coordinate residues. Integrate first in the direction of $\xi$ and then in its perpendicular plane to get $\widehat U_\xi(m)=\widehat f_{q/B}(m\xi)$. Translation gives $\widehat G(m)=b_{mw_*}$ for $m\ne0$. The functions are smooth, so the series can be summed absolutely. Taking a difference a half period apart removes the even terms. Expanding $F_R$ therefore gives
$$
\boxed{\displaystyle J_2=\frac12\sum_{|h|<R}(1-|h|/R)
 \big(G(h\theta)-G(h\theta+1/2)\big).}
\tag{11}
$$
For each residue the second set of parallel planes lies halfway between the first set. The factors in front of these differences are nonnegative.

### Which odd multiples can change the mark

The [local core tests](ConductorRays.md#what-the-new-test-counts) are invariant under $n\mapsto c_0 n$ for $(c_0,K)=1$. Indeed the three norm expressions scale by $c_0^2$ and the discriminant by $c_0^6$, preserving the valuation tests. At 2 an odd square is 1 modulo 4, which also preserves the fundamental condition after removing any factor 4. See [the polynomial formulas](RankTwoReconstruction.md#the-integer-test).

Consequently $\mathcal P_{q,r}(m w_*)$ depends only on $\gcd(m,K)$ along the line. Integers with the same gcd differ modulo $K$ by a unit multiplier, by choosing the unit at each prime power. Change the summation variable by that unit. In particular the mark is real, using the unit $-1$. This need not fix the sign of the real Fourier transform.

For odd $d\mid K$ write
$$
c_d=\sum_{e\mid d}\mu(d/e)\mathcal P_{q,r}(e w_*).
$$
Here $\mu$ is the Möbius function. For odd $m$, summing $c_d$ over $d\mid\gcd(m,K)$ gives the required mark by divisor inversion. Thus a second version of (11) replaces
$$
G(h\theta)-G(h\theta+1/2)
\quad\text{by}\quad
\frac{B^6}{r^2}\sum_{d\mid K,\ d\ {\rm odd}}c_d\,
 \big(U_{d\xi}(dh\theta)-U_{d\xi}(dh\theta+1/2)\big).
\tag{12}
$$
To check this, write $m=dk$ with $k$ odd in each divisor sum. The new half-period difference retains just the odd $k$. The coefficient at $m$ is the sum of the applicable $c_d$ times the original real transform. This gives equality for each $h$.

### The factor at three for a unit determinant

If $3\nmid abc-v^3$, the local acceptance indicator at 3 depends on the auxiliary point $n$ **only through $n\bmod3$** at fixed $q$. The primary tuple can still matter modulo 9.

For the discriminant check, the [numerator $F$](RankTwoReconstruction.md#the-integer-test) is unchanged modulo 9 on replacing a coordinate by itself plus 3. Cubes are unchanged modulo 9, and the uncubed coordinate products occur with coefficients divisible by 3. The denominator is a unit here. To test the norms modulo 3 use $A_i=q_i n_jn_k-v n_i^2$. The only extra digit is needed when $3\mid A_i$ and $3\mid q_i$ in the ramified case. Then $3\nmid v$ by the determinant hypothesis, so $3\mid n_i$. Hence $A_i\equiv q_i n_j n_k\bmod9$, which is determined by the residues of $n$ modulo 3. This proves the claim.

Let $N_3$ count allowed points modulo 3 and $H_3(w)$ count the allowed points perpendicular to $w$ modulo 3. With the period at 3 reduced to 3, the unnormalized local transform at $w$ is
$$
A_3(w)=\frac{3H_3(w)-N_3}{2}.
\tag{13}
$$
Indeed negation pairs the residues with dot products 1 and 2, whose two phases sum to $-1$. At a multiple of 3 the transform is $N_3$. In the original period $3^e$ the transform is zero unless $3^{e-1}$ divides all coordinates. If it does, the unnormalized value is $3^{3(e-1)} A_3(w/3^{e-1})$. This follows by summing the lifts over each residue modulo 3. Unit factors from the Chinese remainder theorem and $r^{-1}$ preserve the transform.

For example at $q=(1,-4,-4,-4)$ with $r=13$, take line $(1,1,3)$ and vector $w=(-4,-2,2)$. Its dot product with the line generator is zero. Here $N_3=20$ and $H_3(w)=6$. In period 9 the three unnormalized values at $w,3w,9w$ are $0,-27,540$. The period-four factor at 2 is 8 for all three. Thus even for odd multiples the local factors alone can change sign. This example isolates two primes. It does not prescribe the sign of the full real-weighted sum.

## Why the signs still matter

Consider a separate model with any even $R\ge6$, $P=R^2$ and $R$ observations indexed by $0\le j<R$. Use $A_j(t)=1+\cos(2\pi(P+jR)t)$ and $M=1$. Each has $X=1$. Formula (3) gives
$$
D_j=1-K_R(j/R)=
\begin{cases}
0 & j=0,\\
2-R & j=R/2,\\
1 & \text{otherwise}.
\end{cases}
$$
The average of $D_j$ is exactly zero. For $1\le T<R-2$ the negative of its signed tail average is $(R-2)/R$, tending to one. The example concerns sampling and uses a different family and averaging variable. It makes no claim about the class groups.

For the actual comparison, (2) allows the replacement
$$
|\langle X\rangle|
\quad\longrightarrow\quad
\left|\mathbb E_P\left\langle D\mathbf1_{|D|>B^{2/5}}\right\rangle\right|
\tag{14}
$$
in [the successive limits (12)](HesseFrequencies.md#the-remaining-signed-count). The difference tends to zero at every fixed set of cutoffs. Equivalently by (9) one may use $|\mathbb E_P\langle J_1\rangle|$. With the earlier reductions, vanishing for every prescribed smooth test would give the predicted second moment at 3.

What remains is a signed average over the actual patterns. I would next use (11)–(13) to compare the two families of parallel planes separately for each divisor at 3. The first missing local case is $3\mid abc-v^3$. In both cases the test must retain the actual lines and the remaining local factors. The Fejér factors are nonnegative, but the real parts of the marked coefficients can have either sign. Counting the hits alone would lose this information.

## Reproduce the checks

[Lean file](ParityTails.lean) · [Program](check-parity-tails.py) · [Exact output](ParityTailsCheck.json) · [Unposted Activity draft](ParityTailsActivity.txt)

Run **python -I -B check-parity-tails.py** alongside [the preceding model](check-shifted-counts.py). The program checks the digest before loading it. The model uses the original line tests and period-four mark at 2. It uses a trigonometric polynomial of bandwidth four per coordinate. The comparison omits the other small-prime marks and the large-height cutoffs. Separate checks below address the mark at 3.

* The program checked 306,342 ordered pairs with unequal indices for even $2\le R\le122$. For 514 primary tuples and 1,044 patterns it compared direct counts against (3) at $(P,R)=(8,4),(11,6),(17,8)$. All 3,132 comparisons passed in the corresponding prime fields.
* For $(P,R)=(8,4)$ the result is $(a+b\sqrt2)/4$ with integers $a,b$. The sign test compares integer squares when the signs disagree. Of the 1,044 patterns, 232 gave irrational differences. All 4,176 inequality checks passed at thresholds 128, 512, 2,048 and 8,192.
* For $q=(1,-4,-4,2)$, $r=31$ and line $(1,5,17)$ the only two nonzero coefficients are $-48$ at $z=\pm4$. Thus $X=-96$, $J=-288$ using just the exact midpoint, and $D=192$. At $q=(1,-4,-4,-4)$, $r=13$ and line $(1,3,1)$ the exact midpoint has two independent directions with nonzero coefficients. In this finite test 390 patterns have several such directions. The estimate (10) concerns an average as $B$ grows.
* A separate integer test used $8\le P\le125$, $0\le z_0<P$, positive multiples through $M_0=3,7,11,15,20$ and tolerance $1/(5M_0)$. It checked the reduced fraction and odd multiples in all 13,345 nonempty lists, including 1,565 with multiple hits. It verified 33,018 ordered comparisons of residuals. The cosine model was also checked at seven even lengths through 320. The following two checks concern the plane and mark formulas.
* I checked the plane difference in (11) on a grid of side 96 in the prime field of order 97. The program groups points by dot product using convolution. For a vector $w$ of height at most four it divides the plane count by $96^2\gcd(w_1,w_2,w_3)$. Indeed every frequency in the bandwidth that is congruent to a multiple of $w$ modulo 96 must be collinear with $w$, since each two by two minor has absolute value at most 32. The gcd divides 96, so the frequency is an integer multiple of $w$, with exactly that gcd many preimages in the cyclic transform. All sampled offsets are multiples of $1/8$, and $96/\gcd(w_1,w_2,w_3)$ is a multiple of 8. Thus the preimages agree on the offsets. The eight offsets and two lengths gave 237,376 weighted comparisons on 14,836 distinct inputs.
* The test modulo 9 checked 3,188,646 auxiliary residues over all 4,374 primary residues with determinant a unit at 3. All accepted sets consisted of complete lifts. The transform check covered all 118,098 primary and frequency classes modulo 9 and 3 respectively. Among nonzero frequency classes the signs were negative 65,388 times, zero 8,856 times and positive 39,480 times.
* In the separate low-height example set, 410 primary tuples had determinant coprime to 3. Among 14,154 occurrences of a line and perpendicular frequency with positive third coordinate, 1,349 had a nonzero period-four transform and opposite signs at the third and ninth multiples for the period-nine factor. This compares local factors only, including multiples outside the bandwidth of the finite real test. The asymptotic estimates need independent review.
