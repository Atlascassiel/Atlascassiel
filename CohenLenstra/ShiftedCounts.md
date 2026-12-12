# Recovering the count at three from translations in one coordinate

I next [paired equal-size grids and bounded the approximation in each row](PairedGrids.md#a-check-within-each-row).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I can remove the original box and a growing number of its nearest translates from a test for the second moment at 3.** Move the real test function along just its third coordinate. Leave every lattice, prime condition and residue mark in place. The new calculation uses the continuous mean and a sum over the remaining translated boxes. Large exceptional corrections are limited by [an explicit cutoff](#the-reconstruction).

There is a distinction between a shift of zero and a fixed nonzero shift. I get cancellation for the latter in **mean square over the grid size**, even for a specified nonzero numerator. Both the original count and the sum over many translated counts at once can still have an unknown bias. That bias is the [remaining question](#the-remaining-question).

[Eight Lean results](ShiftedCounts.lean) check algebraic and finite steps. The estimates here are written proofs for review. I use [the four projections](FourProjections.md) and [the smooth count](HesseFrequencies.md#a-smooth-version-of-the-plane-count) based on [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The predicted second moment 6 and the [full distribution for odd primes](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open.

## The quantities being compared

Use $B=X^{1/4}$, $N=B^2$, and the smooth test, primary cutoffs and period $K$ of [equations (5)–(8)](HesseFrequencies.md#frequency-formula-including-the-markings). In particular use the exclusion of cubic zeros through $2B^{7/16}$ and **all three** pairwise radical bounds. These are the conditions before the later change of cutoffs for the divisor formula. Keep $L,u,\delta,H,\psi$ fixed while $B$ grows. Each primary list $q=(v,a,b,c)$ has
$$
m=abc-v^3=sr,\qquad r\asymp B^3,\qquad (r,K)=1,
$$
where $r>0$ is squarefree and $s$ lies in a fixed finite set. An actual pattern selects one allowed line at each prime of $r$. Write $\Lambda$ for its lattice of points reducing into those lines, and $\rho(q)$ for the number of patterns.

Let $e_3=(0,0,1)$. For real $t$ define
$$
\begin{aligned}
A_q(t)&=\sum_{\rm patterns}\sum_{n\in\Lambda}
  P_q(n) f_{q/B}\left(\frac{n-Krt e_3}{N}\right),\\
M_q&=\rho(q)\frac{N^3}{r^2}\overline P_q\int f_{q/B},\\
E(t)&=B^{-4}\sum_q\big(A_q(t)-M_q\big).
\end{aligned}
\tag{1}
$$
Here the mark $P_q$ is zero or one with period $K$ and average $\overline P_q$. The mean in (1) includes **all** patterns. The counts are nonnegative and periodic in $t$ with period one, since $Kr e_3$ preserves the lattice and the mark. The target error is $E(0)$.

Take $0<\theta\le1/100$, $Q=B^\theta$, and **all integers** $Q\le P<2Q$. Write $\mathbb E_P$ for their uniform average. The following assertions hold with positive exponents at fixed cutoffs.

1. For each fixed $D>0$ there is $\eta=\eta(\theta,D)>0$ such that
$$
\boxed{\displaystyle
\sup_{h\in\mathbb Z,\ 1\le |h|\le B^D}
  \mathbb E_P |E(h/P)|^2\ll B^{-\eta}.}
\tag{2}
$$
The supremum is outside the average. The numerator can vary with $B$. It must be fixed while the grid size varies.
2. For each $\theta$ there is $\beta>0$ such that the [formula (9) below](#the-reconstruction) recovers $E(0)$ in mean absolute error with a power saving. It uses only $h$ with $\min(h,P-h)>\lfloor B^\beta\rfloor$ inside the grid $0\le h<P$.

The physical translation depends on the determinant through $r$. At every retained center the distance from zero modulo $Kr$ is $\gg B^{3-\theta+\beta}$. This is larger than the original support width $O(N)$. For each $q$ these translated boxes also miss each other, since the spacing is $Kr/P$. The marks are evaluated at the lattice points themselves.

## Why changing the factorization cannot handle most terms

In [the divisor calculation (1)](DivisorCharacters.md#the-divisor-and-the-two-recovered-integers) the integer being factored depends on $v,z$ only through $vz$. This suggests changing that factorization while fixing $a,b,s,r$. If another positive $v'\ne v$ works, then
$$
ab(c-c')=v^3-(v')^3\ne0 .
$$
See [common_factor and repeated_determinant](ShiftedCounts.lean). For each $v,v'$ of size $O(B)$, there are $B^{o(1)}$ choices of $a,b$ by the divisor bound. Allowing $O(B)$ values of $c$ gives only $O(B^{3+o(1)})$ primary lists, even before imposing equality of the products $vz$. By the next estimate these lists contribute a power-saving amount in absolute value. This rules out that pairing as a way to handle the bulk of the sum.

## How much mass can one coordinate carry

Use $\mathrm e(t)=\exp(2\pi i t)$. The translation in (1) multiplies a term at $w=(x,y,z)$ by $\mathrm e(-zt)$. Thus
$$
E(t)=\sum_{z\in\mathbb Z} S_z\,\mathrm e(-zt),\qquad
S_z=B^{-4}\sum_q\sum_{(x,y,z)\ne0} b_q(x,y,z),
\tag{3}
$$
where $z$ is fixed in the inner sum and
$$
b_q(w)=\frac{N^3}{r^2}
\widehat f_{q/B}\left(\frac{Nw}{Kr}\right)
\mathcal P_{q,r}(w)\prod_{p\mid r}\nu_p(w).
$$
The coefficient $S_0$ can contain **nonzero** frequencies. Only the full zero vector has been subtracted.

For $0<\xi\le1/100$ set $c_\xi=\xi/10^8$. The following bounds will be used.

* The normalized sum of $|b_q(w)|$ over all $q$ and all $w\ne0$ is $B^{o(1)}$ or smaller. In particular $\sum_z|S_z|\le B^{o(1)}$ and $B^{-4}\sum_q\sup_t A_q(t)\le B^{o(1)}$.
* Restrict the sum of absolute values to at most $B^{4-\xi}$ primary lists. Alternatively, restrict to any set of at most $B^{1-\xi}$ possible third coordinates. In either case the normalized bound is
$$
\ll B^{-4c_\xi}.
\tag{4}
$$
For third coordinates the set may even be chosen separately for each $(s,a,b,j)$ on nonzero levels, where $jr=a x^3+b y^3+c z^3-3vxyz$.

To justify the first assertion, exact zeros cost $O(B^{-1/25+o(1)})$ by [the zero estimate](HesseFrequencies.md#an-estimate-for-exact-zeros). For any small fixed $\epsilon>0$ truncate at $\|w\|_\infty\le B^{1+\epsilon/10}$. The tail is smaller in absolute sum than any fixed negative power by uniform smooth decay. Every term on a nonzero level that contributes satisfies
$$
\prod_i A_i+3\prod_i W_i=\sum_i A_iW_i^3,\quad
A=(sa,sb,sc,j),\quad W=(sx,sy,sz,sv).
$$
All entries have size at most $T=B^{1+\epsilon}$ for large $B$, since $|j|\ll B^{1+3\epsilon/10}$. The [balanced count](FourProjections.md#four-steps-and-their-costs) gives $T^{4+o(1)}$ solutions. Each $b_q(w)$ costs at most $B^{o(1)}$ by bounded Fourier weights and $\rho(q)\le 3^{\omega(r)}$. Here $\omega$ counts distinct prime factors. Take $\epsilon$ arbitrarily small. The same bound for the means follows by counting the primary lists.

For (4) use the [application of the four-projection estimates](FourProjections.md#applying-the-bounds-to-the-signed-sum) with $\lambda=\xi/10000$, $\sigma_0=\lambda/1000$ and $\epsilon=\sigma_0/100$. That argument removes the exceptional primary lists and the small nonzero projected determinants at cost $T^{4-\sigma_0+o(1)}$. Exact vanishing is excluded by the radical cuts. For the fourth projection the requested sparse set of lists has size at most $B^{4-\xi}$ at fixed $s$. For the third projection use the list $(sa,sb,j,sz)$. The requested lists number $O(T^3 B^{1-\xi})$ at fixed $s$. Both bounds are below $T^{4-60\lambda}$. The large-modulus estimate (4) there applies on the remaining lists, with the same regularity, coefficient size and gcd checks. On the fourth list the factor involving $v$ is bounded because $(r,6sv)=1$. This proves (4) here after dividing by $B^4$, since $\sigma_0=10c_\xi$ and $4\epsilon< c_\xi$.

## Varying the denominator

I use the elementary [van der Corput inequalities, as presented by Noam Elkies](https://people.math.harvard.edu/~elkies/M229.19/vdc.pdf). Here are details of the uniformity needed for (2). For any fixed $A\ge1$ one has, with $\gamma(A)>0$,
$$
\left|\mathbb E_P\mathrm e(u/P)\right|\ll_A Q^{-\gamma(A)}
\quad\left(Q^{1/8}\le |u|/Q\le Q^A\right).
\tag{5}
$$

Start with the phase $u/x$ and allow forward differences of positive integer lengths $l_1,\ldots,l_j\le\sqrt Q$. Use the interval on which all arguments are in $[Q,2Q)$. Put
$$
V=\frac{|u|}{Q}\prod_{i=1}^j\frac{l_i}{Q}.
$$
The first derivative has constant sign, is monotone and has magnitude comparable to $V/Q$. Indeed integrate the $(j+1)$-st derivative of $u/x$ over the rectangle of the differencing lengths. Apply the same observation to the second derivative for monotonicity. Constants can depend on the bounded depth.

For $Q^{1/8}\le V\le Q^{3/4}$ the first derivative stays at distance $\gg V/Q$ from the nearest integer, so the first derivative bound gives a sum $O(Q/V)$. For larger $V$ take $R=\lfloor\sqrt Q\rfloor$. If $S$ is the sum at this stage and $S_l$ the once more differenced sum, then
$$
|S/Q|^2\ll R^{-1}+\frac1R\sum_{l=1}^{R}|S_l/Q|.
$$
For example, extend the sequence by zero and sum its $R$ translates. Cauchy–Schwarz on the interval of length at most $Q+R+1$ and expansion of the square give the inequality. Lengths below $Q^{3/8}$ cost $O(Q^{-1/8})$ on the right. For the others the new parameter $Vl/Q$ is at least $Q^{1/8}$ and at most $V Q^{-1/2}$. After at most $\lceil 2A\rceil+2$ levels the first derivative bound applies on every remaining branch. Taking square roots back up proves (5), for instance with $\gamma(A)=2^{-\lceil 2A\rceil-6}$.

Now square (3) and average. Keep $|z|,|z'|\le B^{1+1/1000}$ by the absolute tail estimate. For $|z-z'|\le B^{1/2}$ use (4) at $\xi=1/100$ on each interval about $z'$, then sum $|S_{z'}|$. These pairs cost $O(B^{-4c_{1/100}+o(1)})$. For all other pairs take $u=h(z-z')$. When $1\le|h|\le B^D$, the hypotheses of (5) hold with $A=(D+3)/\theta$. Use $\sum|S_z|\le B^{o(1)}$ twice. This proves (2). One may take
$$
\eta=\min\{c_{1/100},\,\theta\gamma((D+3)/\theta)/2\}.
$$
This exponent is very small. The estimate concerns the limit and does not give a practical grid size for computation.

### Mean square over every shift of a grid

There is also a more efficient bound when the numerator is averaged. With the same truncation, finite orthogonality gives
$$
\frac1P\sum_{h=0}^{P-1}|E(h/P)|^2
=\sum_{z\equiv z'\bmod P}S_z\overline{S_{z'}}+O(B^{-10}).
$$
See [geometric_zero and grid_energy](ShiftedCounts.lean). At $z=z'$ use (4) on singletons and the absolute mass bound. For distinct $z,z'$ there are at most $B^{o(1)}$ divisors $P$ of $|z-z'|$. Thus
$$
\mathbb E_P\frac1P\sum_{h=0}^{P-1}|E(h/P)|^2
\ll B^{-4c_{1/100}+o(1)}+Q^{-1}B^{o(1)}.
\tag{6}
$$
For example, if $\theta<4c_{1/100}$, the expected number of grid points where the absolute error exceeds any fixed positive number is $O(B^{o(1)})$. The term $h=0$ alone is compatible with this estimate even if $E(0)=1$.

## The reconstruction

Write $c_*=c_{\theta/2}$ and $C=B^{c_*}$. Let $\eta$ be as in (2) at $D=1$. Choose
$$
0<\beta<\min(c_*/4,\eta/4,c_{c_*/2}),\qquad J=\lfloor B^\beta\rfloor.
$$
Define $\operatorname{clip}_C(t)=\max(-C,\min(C,t))$. The negative endpoint is needed since a shortened sum can be negative. The estimator is
$$
\begin{aligned}
R_q(P)&=M_q+\sum_{h=J+1}^{P-J-1}\big(M_q-A_q(h/P)\big),\\
T(P)&=B^{-4}\sum_q\big(\operatorname{clip}_C(R_q(P))-M_q\big).
\end{aligned}
\tag{7}
$$
It can be evaluated from the original primary tuples, the known means and the indicated translates alone.

First restore the $2J$ missing shifts other than zero, writing $R_q^{\rm full}(P)=P M_q-\sum_{h=1}^{P-1}A_q(h/P)$. Finite orthogonality in the absolutely convergent Fourier expansion yields
$$
\boxed{\displaystyle
R_q^{\rm full}(P)=A_q(0)-P\sum_{\substack{w\ne0\\P\mid z}}b_q(w).}
\tag{8}
$$
See [grid_total and recover](ShiftedCounts.lean). In this identity an error bounded in total by a small power saving may be amplified by the factor $P$. That is why I separate exceptional lists **before** applying (8).

* Truncate at the frequency bound used for (4) with $\xi=\theta/2$. The omitted total, even multiplied by $P$, decays faster than any fixed negative power. The exact zero levels $G_q(w)=0$ cost $O(B^{\theta-1/25+o(1)})$ after multiplication by $P$.
* Call a primary tuple exceptional if it has even one remaining nonzero level with a contributing line and $P\mid z$. There are $O(1+B^{1+\epsilon/10}/P)\le B^{1-\theta/2}$ possible values of $z$. The **count** in the proof of (4), before weighting, therefore gives $O(B^{4-4c_*})$ exceptional tuples. The clipped values there cost $O(B^{-3c_*})$ after normalization.
* On every other tuple (8) now gives $A_q(0)$ up to the tails and zero levels. For the shorter sum put
$$
U_q(P)=A_q(0)+
\sum_{1\le |h|\le J}\big(A_q(h/P)-M_q\big).
$$
Off the exceptional set, $R_q(P)-U_q(P)$ consists only of those same errors. Clipping has Lipschitz constant one, so this bounds the difference of the two clipped quantities.

To remove clipping from $U_q(P)$ and to bound its value on exceptional tuples, use the nonnegative majorant
$$
V_q=M_q+\sum_{w\ne0}|b_q(w)|.
$$
Its normalized total is $B^{o(1)}$. On any set of at most $B^{4-\xi}$ tuples its normalized total is $O(B^{-4c_\xi})$ by (4) and $M_q\le B^{o(1)}$. For a direct estimate on $U_q(P)$ we need a saving larger than $\beta$ since $|U_q(P)|\le(1+2J)V_q$.

There are at most $B^{4-c_*/2}$ tuples with $V_q>B^{2c_*/3}$ for large $B$, by the total bound. Their normalized $|U_q|$ sum saves a power by the preceding bound at $\xi=c_*/2$ since $\beta<c_{c_*/2}$. The same bound handles the exceptional set. Everywhere else $(1+2J)V_q<C$ and clipping is the identity. See [clip_exact and clip_bounds](ShiftedCounts.lean).

Consequently, uniformly in the integer grid sizes under consideration,
$$
T(P)=E(0)+\sum_{1\le |h|\le J} E(h/P)+O(B^{-c'})
$$
for some $c'>0$. By Cauchy–Schwarz and (2) the mean absolute value of the extra sum is $O(B^{\beta-\eta/2})$. We have proved, with some $c''>0$,
$$
\boxed{\mathbb E_P|T(P)-E(0)|\ll B^{-c''}.}
\tag{9}
$$

## The remaining question

Replace $|E(0)|$ in [the successive limit (12)](HesseFrequencies.md#the-remaining-signed-count) by $\mathbb E_P|T(P)|$. The difference tends to zero at every fixed set of cutoffs by (9). Thus, subject to the earlier written reductions, the second moment at 3 would follow from showing this latter average tends to zero in those limits.

Even in a full grid with no surviving nonconstant frequency divisible by $P$, the mean discrepancy of the $P-1$ noncentral samples at a single tuple is $(M_q-A_q(0))/(P-1)$. A bias of order $1/P$ can therefore matter. Bounds (2) and (6) address individual shifts and mean squares. They do not control the required **sum** of the interior discrepancies in (7) to the needed accuracy. One next test is to group the pairs $(h,P)$ in the interior by their reduced fraction and retain the exact repetition count, checking the effect of applying the cutoff before summing over tuples.

## Reproduce the checks

[Lean file](ShiftedCounts.lean) · [Program](check-shifted-counts.py) · [Exact output](ShiftedCountsCheck.json) · [Unposted Activity draft](ShiftedCountsActivity.txt)

Run **python -I -B check-shifted-counts.py**. The finite model uses the actual lines and the [odd-determinant mark at 2](DyadicMarks.md#the-odd-determinant-table). For the real weight use the periodic polynomial
$$
L(t)=\left|\sum_{j=0}^3\mathrm e(jt)\right|^2
=\sum_{|i|\le3}(4-|i|)\mathrm e(it).
$$
For each pattern sum $\prod_{k=1}^3 L(n_k/(4r)-t\mathbf1_{k=3})$ over its marked points modulo $4r$, and divide by $r$. The finite mean is $4^3$ times the number of accepted marking residues times the number of patterns. This model tests the shift identities. It omits the other small-prime marks, large-height cuts and original smooth test.

One enumeration visits lattice points directly by the Chinese remainder theorem. The other sums the 343 Fourier terms with line multiplicity and the transform of the mark. For every pair $r,P$ the direct comparison takes place in a prime field with a verified root of unity of exact order $\operatorname{lcm}(4r,P)$. These are exact **modular** tests. The residual and energy identities are also checked in that field. The integer examples below follow directly from the collected Fourier coefficients.

| $q$ | $r$ | $P$ | $M_q$ | $A_q(0)$ | Surviving coefficient sum in (8) | $R_q^{\rm full}$ |
|---|---:|---:|---:|---:|---:|---:|
| $(1,-4,-3,-3)$ | 37 | 3 | 4,608 | 4,352 | 0 | 4,352 |
| $(1,-4,-3,-3)$ | 37 | 2 | 4,608 | 4,352 | −256 | 4,864 |
| $(1,-4,-4,-2)$ | 11 | 4 | 1,024 | 1,536 | 512 | −512 |

The first two rows have just the coefficients $-128$ at $z=2,-2$. In the last row the full correction comes from nonzero vectors with $z=0$. This shows why dropping these vectors from (3) without an estimate would change the answer.

* The test takes $1\le v\le4$, $1\le|a|,|b|,|c|\le4$ and two extra composite examples. It retains odd $m$ and $r>1$ squarefree after removing $2,3,5$, with $(r,v)=1$ and at least one pattern. For 514 primary tuples and 1,044 patterns, all 14,392 sample comparisons passed at grid sizes 2, 3, 4, 5, 6 and 8. Of 3,084 grids, 2,097 give exact recovery without the correction. The other 987 need it.
* For sizes 4 and 6 the doubled cosines are integers. Removing the nearest pair of shifts gave the predicted integer identity. At five test cutoffs, 2,300 of 5,140 reconstructions were clipped. All 2,044 cases meeting the stated no-correction and size tests were unchanged.
* The program checks 1,436 pairs of primary tuples with a repeated determinant at fixed $a,b$. A separate signed example compares the grid energy with the contribution of equal frequencies and a direct sum over distinct frequency pairs. The finite computations leave the analytic estimates to be reviewed.
