# Two equal-size counts for the error at three

I next [isolated the signed contribution of the largest differences](ParityTails.md#why-only-the-large-differences-matter) and [compared two sets of parallel planes](ParityTails.md#two-families-of-parallel-planes).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**The error in the second moment comparison can be recovered by subtracting two sums of exactly $P(P-1)$ observations each.** Neither uses the unshifted point. The continuous means cancel. The difference needs a cutoff that can stay fixed as $B$ grows, provided it is applied separately to every pattern of lines.

Two choices of $P$ give different tests. At $P=\lfloor B^{1/4}\rfloor$ every box in the comparison is disjoint from every other one for the same primary tuple, and all miss the original box. At $P=\lfloor B^{4/5}\rfloor$ each pair is close enough that one first derivative replaces its difference. The sum of the errors of these replacements saves a power of $B$.

I still need to show that the average of the bounded differences tends to zero in the specified limits. The proposed second moment 6 at 3 and the [full odd-prime distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open. [Eight Lean results](PairedGrids.lean) check finite steps. The estimates are written proofs for review. They use [the translated counts](ShiftedCounts.md), [the plane comparison](HeckeDirections.md#why-the-actual-count-still-works) and the parametrization of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf).

## Removing repetitions

Among fractions $h/P$ with $Q\le P<2Q$ and $J<h<P-J$, the reduced fraction $a/d$ occurs once for each integer $l$ with
$$
\max\left(\left\lceil Q/d\right\rceil,
1+\left\lfloor J/\min(a,d-a)\right\rfloor\right)
\le l\le \left\lfloor(2Q-1)/d\right\rfloor
$$
for positive integers $Q,J$, $0<a<d$. Indeed $(h,P)=(la,ld)$. At $Q=512,J=8$ the 384,256 samples gave 311,671 different fractions. In particular $1/2$ occurred 256 times. Counting each fraction once changes this sum. Instead I use two specific denominators and remove their common points exactly.

## The paired grids

Use [the setup of (1)](ShiftedCounts.md#the-quantities-being-compared) at fixed $L,u,\delta,H,\psi$, with $N=B^2$, $m=abc-v^3=sr$ and $r\asymp B^3$. Use the original regularity and all three pairwise radical cuts. For a primary tuple $q=(v,a,b,c)$ and **one** actual pattern $\mathcal L$ write
$$
A(t)=\sum_{n\in\Lambda_\mathcal L}P_q(n) f_{q/B}\left(\frac{n-Krt e_3}{N}\right),\qquad
M=\frac{N^3}{r^2}\overline P_q\int f_{q/B}.
$$
Here $t$ has period one, $\Lambda_\mathcal L$ is the integer lattice fixed by the pattern, $P_q$ is the mark of period $K$, and $e_3=(0,0,1)$. In particular $A(0)\ge0$ and $0\le M\le M_*$ with $M_*$ fixed at the cutoffs. Write $\langle Z\rangle=B^{-4}\sum_{q,\mathcal L} Z$ with no further multiplicity. Then $E(0)=\langle A(0)-M\rangle$ in the earlier notation.

Let $P\ge2$ be any integer. Define
$$
\begin{aligned}
S_0 &=\{a/P^2: 0\le a<P^2,\ P\nmid a\},\\
S_+ &=\{b/(P(P+1)):0\le b<P(P+1),\ P\nmid b,\ P+1\nmid b\},\\
D_P&=\sum_{t\in S_+} A(t)-\sum_{t\in S_0} A(t).
\end{aligned}
\tag{1}
$$
On the second grid the divisibility tests are by the full integers $P$ and $P+1$. They do not require coprimality. In particular no primality assumption is needed.

For $0\le i<P$ and $1\le j<P$ put
$$
\epsilon_{ij}=\mathbf1_{i+j\ge P},\qquad
t_0=\frac{iP+j}{P^2},\qquad
t_+=\frac{i(P+1)+j+\epsilon_{ij}}{P(P+1)}.
$$
Then these pairs give both sets without repetition in increasing order. In row $i$ the second index skips exactly $P-i$, the one value making $i(P+1)+k$ divisible by $P$. To invert, subtract one from $k$ if $i+k>P$. See [skip_gap, fill_gap and displacement](PairedGrids.lean). The displacement is
$$
\boxed{t_+-t_0=\frac{P\epsilon_{ij}-j}{P^2(P+1)}.}
\tag{2}
$$
The two sets have no common point since their original full grids intersect only at multiples of $1/P$. Any two distinct points in their union, also allowing zero, differ modulo one by at least $1/(P^2(P+1))$. At $P=\lfloor B^{1/4}\rfloor$ this gives a physical distance $\gg B^{9/4}$, greater than the support width $O(B^2)$.

## What the difference retains

Write $T_d=\sum_{h=0}^{d-1} A(h/d)$. Inclusion and exclusion give
$$
D_P=(T_{P(P+1)}-T_P-T_{P+1}+A(0))-(T_{P^2}-T_P).
$$
A constant contributes zero by [cancel_means](PairedGrids.lean). On a Fourier mode $\mathrm e(-zt)=\exp(-2\pi izt)$, summing a full grid gives its size if that size divides $z$ and zero otherwise. The multiplier of (1) is therefore
$$
W_P(z)=1+P(P+1)\mathbf1_{P(P+1)\mid z}
-P^2\mathbf1_{P^2\mid z}-(P+1)\mathbf1_{P+1\mid z}.
\tag{3}
$$
Thus $W_P(0)=0$ and $W_P(z)=1$ unless $P^2\mid z$ or $P+1\mid z$. See [mask_zero and unaltered](PairedGrids.lean), taking $|z|$ there. This includes the possibility that $z$ is a multiple of $P$ but of neither exceptional modulus.

For $C>0$ let $g_C(t)=\max(-C,\min(C,t))$. Fix $0<\alpha<1$ and $P=\lfloor B^\alpha\rfloor$. I claim that for **each fixed** $C$,
$$
\boxed{\left\langle\left|g_C(D_P)-g_C(A(0)-M)\right|\right\rangle
\ll B^{-\kappa_\alpha}}
\tag{4}
$$
with some $\kappa_\alpha>0$ at the fixed cutoffs.

To see this, truncate the smooth Poisson series at $\|w\|_\infty\le B^{1+\epsilon/10}$ for $w=(x,y,z)$ with $\epsilon$ as in [the projection estimate (4)](ShiftedCounts.md#how-much-mass-can-one-coordinate-carry), taking $\xi=\min(1/100,\alpha/2)$. The omitted tail has an arbitrarily large power saving even after paying $O(P^2)$. Absolute Fourier bounds transfer to the sum over patterns because the coefficient for a fixed $q,w$ is the same on every pattern containing that frequency. Its multiplicity is exactly the number of these patterns.

Remove entire pairs $(q,\mathcal L)$ with any nonzero truncated frequency on level zero, meaning $G_q(w)=0$ in the cubic of [the exact-zero bound](HesseFrequencies.md#an-estimate-for-exact-zeros). There are $O(B^{4-1/25+o(1)})$ such pairs. Also remove pairs having a remaining nonzero truncated frequency with $P^2\mid z$ or $P+1\mid z$. The union of the two sets of possible $z$ has size
$$
O(1+B^{1+\epsilon/10}/P)\le B^{1-\xi}.
$$
The count in the proof of the projection estimate gives a power saving for the number of these pairs too, including the factor $3^{\omega(r)}=B^{o(1)}$ for line choices. Pay at most $2C$ for each removed pair **after** clipping. On every retained pair (3) is exactly one at every nonconstant retained term, and the full constant term is removed. Since $g_C$ has Lipschitz constant one, only the absolute tail remains. This proves (4).

## Why the cutoff can stay fixed

The passage from a bounded difference to the actual moment uses positivity and information about the ideals. It is not a consequence of the multiplier formula alone.

Suppose a pattern contributes even one genuine plane at a fundamental discriminant with all four least norms at least $uN$. By [the separation estimate (3)](CompactLattices.md#a-lower-bound-that-uses-the-omitted-class) all nonzero points of $N\Lambda_\mathcal L^*$ have norm at least a fixed $b_0>0$. This gives $A(0)\le C_0$ for a constant depending only on the cutoffs. For a direct bound take a nonnegative smooth compactly supported majorant $f_*$ of the support indicator of all the real tests at the fixed cutoffs. Drop the mark. Poisson summation bounds the result by
$$
\frac{N^3}{r^2}\sum_{\xi\in N\Lambda_\mathcal L^*}|\widehat f_*(\xi)|.
$$
Points here have pairwise separation at least $b_0$. Packing cubes bounds the count through radius $T$ by $(1+2T/b_0)^3$. Rapid decay and $r\asymp B^3$ prove the uniform bound. It bounds the **whole** count of this pattern, including any other points on that lattice.

For $C\ge M_*+C_0$ we have
$$
0\le (A(0)-M)-g_C(A(0)-M)=\max(0,A(0)-M-C)\le A(0).
$$
See [positive_tail](PairedGrids.lean) for the integer identity. The difference vanishes whenever the preceding separation argument applies. On every other pattern, fundamental contributions come only from small-norm planes. Here we use [the original plane comparison](HeckeDirections.md#why-the-actual-count-still-works), including exclusion of repeated classes and the principal case. The bound of 192 per plane and [the small-norm tail](CompactLattices.md#a-tail-estimate-from-the-dyadic-boxes) control their total, with the same cutoff errors as in that comparison. All nonfundamental contributions are bounded by [the conductor estimate](ConductorRays.md#sum-over-conductors), which gives $O_L(H^{-1/2})$ after normalization. These errors tend to zero in the original successive limits.

It follows from (4) that the following quantity may replace $|E(0)|$ before the outer cutoffs in [criterion (12)](HesseFrequencies.md#the-remaining-signed-count), inserting the indicated cutoff limit after taking the large-$B$ limit:
$$
\boxed{\displaystyle
\limsup_{C\to\infty}\ \limsup_{B\to\infty}
\left|\left\langle g_C(D_P)\right\rangle\right|.}
\tag{5}
$$
More explicitly, apply in turn $\limsup_{H\to\infty}$, $\limsup_{\delta\downarrow0}$, $\limsup_{u\downarrow0}$ and $\limsup_{L\to\infty}$ to (5), in that order. The proposed second moment is equivalent, using the earlier reductions, to getting zero for all the smooth tests. The proof does not require a uniform bound on the number of patterns at a single primary tuple.

## A first derivative instead of two values

Define
$$
\mathcal D_P=\sum_{i=0}^{P-1}\sum_{j=1}^{P-1}
 (t_+-t_0)\,A'\left(\frac{t_++t_0}2\right).
$$
The derivative acts only on the real test. It uses $-(Kr/N)\partial_3 f_{q/B}$ at the translated argument. For $3/4<\alpha<1$,
$$
\boxed{\left\langle|\mathcal D_P-D_P|\right\rangle
\ll B^{3-4\alpha+o(1)}.}
\tag{6}
$$
Indeed Taylor's formula about the midpoint gives error at most $|t_+-t_0|^3\sup_t|A'''(t)|/24$ for each pair. The quadratic terms cancel, as illustrated by [cubic_error](PairedGrids.lean). A third derivative multiplies each term in the Fourier series by $(-2\pi i z)^3$. Thus
$$
\left\langle\sup_t|A'''(t)|\right\rangle\le B^{3+o(1)}
$$
by [the absolute mass estimate](ShiftedCounts.md#how-much-mass-can-one-coordinate-carry). Truncate at $B^{1+\epsilon}$ with arbitrarily small fixed $\epsilon>0$ and use the same rapid decay with three additional powers in the tail. Sum the Taylor errors over fewer than $P^2$ pairs of distance at most $P^{-2}$ by (2). This proves (6). In particular the cost at $\alpha=4/5$ is $B^{-1/5+o(1)}$, also after applying $g_C$.

This version uses close pairs. The distances in units of the real test width are $O(B/P^2)$, so the disjoint-box assertion for $\alpha=1/4$ does not apply here.

## A check within each row

The displacements in row $i$ sum to $(i-(P-1)/2)/(P(P+1))$ by (2), since exactly $i$ indices cross the gap. The sum over rows is zero. One cannot treat the derivative as constant within a row on that basis.

There is a separate estimate that preserves this variation. Let $I_i=[i/P,(i+1)/P]$ and $D_{P,i}$ be the contribution of row $i$ to (1). Then
$$
\boxed{\displaystyle
\left\langle\sum_i\left|D_{P,i}-P\int_{I_i}A(t)\,dt
 + A\left(\frac{i+1}{P+1}\right)\right|\right\rangle
\ll B^{o(1)}\left(\frac B{P^2}+\frac{B^4}{P^6}\right).}
\tag{7}
$$
In particular the right side is $B^{-3/5+o(1)}$ at $\alpha=4/5$. This is an absolute error **before** summing the rows with signs.

To prove it, take the sum over the $n-1$ interior points of $I_i$ with mesh $h=1/(Pn)$. Add half the two endpoint values. The result is
$$
h^{-1}\int_{I_i} A(t)\,dt+
\frac h{12}\big(A'((i+1)/P)-A'(i/P)\big)
+O(n h^4\sup|A^{(4)}|).
$$
Indeed on each mesh interval the endpoint average minus the integral average equals $h/12$ times the derivative difference for every cubic, by checking powers zero through three. Taylor expansion at the left endpoint bounds the two remainders by a constant times $h^4\sup|A^{(4)}|$. Now subtract the expression for $n=P$ from that for $n=P+1$. Endpoint terms cancel. The skipped point on the finer grid is exactly $(i+1)/(P+1)$. The change of mesh is $O(P^{-3})$, so the sum of absolute derivative corrections costs $O(P^{-2}\sup|A'|)$. The summed remainders cost $O(P^{-6}\sup|A^{(4)}|)$. The Fourier derivative bound used in (6), at orders one and four, proves (7).

## Remaining question

The problem in (5) is to show cancellation **between patterns** after clipping. Equal sizes of the two grids prove no such cancellation. Formula (7) gives an alternative comparison between each interval average and a designated point. Its accuracy is enough for arbitrary bounded row weights at $\alpha=4/5$. The designated point moves systematically from near one end of a row to near the other. A next test is to estimate the bias on consecutive groups of rows while retaining this position and the actual lines.

## Reproduce the checks

[Lean file](PairedGrids.lean) · [Program](check-paired-grids.py) · [Exact output](PairedGridsCheck.json) · [Unposted Activity draft](PairedGridsActivity.txt)

Run **python -I -B check-paired-grids.py** next to [the preceding finite model](check-shifted-counts.py). The program checks the digest of that source before importing its functions. The model uses the original period-four mark at 2, actual lines and a finite trigonometric polynomial. It omits the other small-prime marks, the large-height cuts and the asymptotic real test.

* For $2\le P\le150$ the program compared 1,124,950 pairs against the two sorted lists of retained fractions. It checked the cubic midpoint identity with rational arithmetic on 4,048 pairs. It also verified the displacement sums and the exact cubic integration formula in 324 rows.
* At $P=2,3,4,5,7$, the 514 primary tuples gave 5,140 grid comparisons. Each direct sum was checked in the prime field of its grid against its own Fourier formula. The integer multiplier test then examined 5,220 individual pattern and grid pairs. Of these, 4,443 met the sufficient no-exception test and all recovered the target. The other 777 needed the correction in (3).
* With $q=(1,-4,-4,-4)$, $r=13$ and $P=2$, the line generated by $(1,3,1)$ gives coefficients 128 at $z=-2,2$ and difference 256. Both modes survive even though $P$ divides their coordinates. For the line $(1,1,3)$ the entire error 256 comes from nonconstant terms at $z=0$, so the difference is zero.
* In this example the three differences are $0,256,256$. At a test cutoff of 128 the sum after clipping individually is 256. Combining first would give 128. Across the test there were 429 disagreements at that illustrative cutoff. This tests the order of operations. The numerical cutoff is not claimed to exceed the theoretical threshold in (5).
