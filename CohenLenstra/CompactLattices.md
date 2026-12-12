# A bounded lattice test for the second moment at three

I next [isolated a finite comparison at the last direction primes](HeckeDirections.md#a-finite-comparison-for-the-moment) and [evaluated a partial average for general compact tests](HeckeDirections.md#a-comparison-for-general-lattice-tests).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**The remaining lattice comparison can use bounded functions on compact sets, with all cutoffs and congruence levels fixed before the discriminant grows.** In particular, one does not have to assume convergence of an unbounded point count. The condition that the three classes are distinct also disappears from the new test.

The reason involves the fourth class in the plane. When the four least norms are large, this class forces every nonzero dual vector to have length at least a fixed multiple of the reciprocal box width. A repeated class instead produces an explicit, much shorter dual vector. The same cutoff therefore separates the two cases.

I prove a [comparison with an error bound](#compare-the-bounded-sum-with-the-planes), evaluate the [candidate limiting average](#average-over-marked-lattices) and give a [sufficient equidistribution statement](#what-would-finish-this-moment). Equidistribution means convergence of the weighted averages of fixed test functions to their averages for a specified probability measure. **I have not proved that convergence in the lattice variable.** The predicted second moment 6 is still open here. It concerns only one statistic at one prime of the [full Sylow law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

I use [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), my [weight on primitive ideals](RadialIdeals.md) and [conductor bound](ConductorRays.md). [Six Lean results](CompactLattices.lean) check the content implication, the inequality from scaled inputs and the repeated-class algebra. The ideal arguments, extensions of the estimates and limiting comparisons below are written proofs awaiting independent review.

## Two kinds of triples

Let $D=-d<-4$ be fundamental, $X\le d<2X$, $B=X^{1/4}$ and $N=B^2$. Let $P(X)$ be the total number of two-dimensional subspaces of $\mathrm{Cl}(D)[3]$ in this window. Each such plane contains four lines. For the three retained lines choose oriented nonidentity classes with product one and primitive ideals $I_i$ in those classes, $i=2,3,4$. A primitive ideal is divisible by no rational prime as an integer factor. Use the least norm in the omitted line as $Y_1$. Inversion preserves the least norm.

Write $Y_i=N(I_i)$ for the retained norms and fix $L\ge2$. Keep $2Y_i/\sqrt d\le L$. With the [usual compatible generators](RankTwoReconstruction.md#from-a-plane-back-to-the-integers) write
$$
I_i^3=(\alpha_i),\quad I_2 I_3 I_4=(\beta),\quad
\alpha_i=(w_i+q_i\sqrt D)/2,\quad \beta=(u_0+v\sqrt D)/2,
\qquad \prod_i\alpha_i=\beta^3 .
$$
In the [seven coordinates](RankTwoReconstruction.md#the-integer-test) use
$$
b=(v,a,b_3,c),\qquad q=(a,b_3,c),\qquad
n_i=(vw_i-u_0q_i)/(2Y_i),\qquad n=(n_2,n_3,n_4),
$$
$$
m=a b_3 c-v^3,\qquad mY_i=q_i n_jn_k-v n_i^2,\qquad m^4D=F(b,n).
\tag{1}
$$
The numerator $F$ is homogeneous of degree six in $n$. Keep $v>0$ and $m\prod_i q_i n_i\ne0$. Unless noted, length is the sup norm. Take $C=C_L$ large enough that
$$
Y_i\le LN,\qquad\|b\|\le CB,\qquad\|n\|\le CN,\qquad |m|\le CB^3.
$$
For example $C=100(1+L)^5$ works by the norm bounds in [the radial argument](RadialIdeals.md#why-the-exceptional-estimates-still-apply).

For the second kind of triple allow the three classes to agree, retaining primitivity and the generator equations. These triples will be excluded by the lattice test. For $X$ large at fixed $L$ a primitive principal ideal of norm at most $L\sqrt d/2$ must have norm one. Once this is excluded, the product condition means the three classes either span a plane or all agree.

## A lower bound that uses the omitted class

Choose any squarefree $r\mid |m|$ supported on odd primes dividing $m$ exactly once with $p\nmid v$. At each $p\mid r$ select the line containing $n$ from the list
$$
(1,l,v/(al)),\qquad al^3=b_3\bmod p .
$$
The line description follows from (1), as in the [direction calculation](ConductorRays.md#integrality-on-the-lines). Put
$$
\Lambda=\{z\in\mathbb Z^3:z\bmod p\text{ lies on the chosen line for every }p\mid r\}.
$$
This lattice has index $r^2$. Its dual $\Lambda^*$ consists of vectors taking integer dot products on $\Lambda$. Because $r\mathbb Z^3\subseteq\Lambda$, every such vector is $w/r$ for integral $w$.

**Content.** Write $g=\gcd(n_2,n_3,n_4)>0$. Then
$$
r g\mid m .
\tag{2}
$$
Indeed $g^6\mid m^4D$ by (1). With $e=\nu_p(m),c_p=\nu_p(g)$, this gives $6c_p\le4e+3$ at every prime. Thus $c_p\le e$. At the selected primes $6c_p\le4+1$, so $c_p=0$. This proves (2), and shows $n$ is nonzero on every selected line. In particular $w/r$ is dual if and only if $w\cdot n=0\bmod r$.

**Separation.** Suppose every line of the plane has least norm at least $uN$, $0<u\le1$. Then for every nonzero vector of the dual,
$$
\boxed{\displaystyle N\|w/r\|\ \ge\ \frac{u}{3CL}.}
\tag{3}
$$
If $w\cdot n\ne0$, integrality gives $r\le3\|w\|\|n\|$ and proves (3). If $w\cdot n=0$, use [Pagano, Lemma 3.6, pp. 22–23](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=22). The embedding of the reduced omitted ideal has index $g$ in the integral orthogonal lattice of $n$, so it contains $gw$. The shortest-vector inequality (3.12) there uses minimality of the omitted ideal alone. The [other inputs](RadialIdeals.md#real-and-determinant-cuts) are unchanged for arbitrary primitive representatives on the retained lines. Taking $|n_j|=\|n\|$ gives
$$
\|n\|^2 Y_1\le2Y_j g^2(Y_k w_k^2+Y_\ell w_\ell^2)
\le4 L^2N^2g^2\|w\|^2 .
$$
Write $D_m=|m|/B^3,\ R=rg/B^3,\ H_n=\|n\|/N,\ T=N\|w/r\|$. By (1), (2) and the preceding inequality,
$$
0<R\le D_m\le C,\qquad D_m u\le2C H_n^2,\qquad
H_n^2 u\le4L^2R^2T^2 .
$$
Combine them to get $D_m u^2\le8C^2 L^2 D_m T^2$. This proves (3). The [Lean result dual_lower](CompactLattices.lean) includes both alternatives. There is **no** factor depending on the size of the discarded part $|m|/r$ in (3).

## A repeated class forces a short normal

Suppose now that all three classes agree. Choose an integral ideal $A$ in the inverse class, of norm $a_0$. Write $I_i=(\xi_i)A^{-1}$, $\xi_i\in A$. Fix $(\eta)=A^{-3}$. By changing the signs of the $\xi_i$ we can arrange
$$
\alpha_i=\eta\xi_i^3,\qquad\beta=\eta\xi_2\xi_3\xi_4 .
$$
The units are $\{\pm1\}$ and equality of cubes gives the second equality. For cyclic $(i,j,k)$ put
$$
h_i=\frac{\xi_j\overline{\xi_k}-\overline{\xi_j}\xi_k}{a_0\sqrt D} .
$$
These are integers, the signed determinants of the two vectors in an oriented integral basis of $A$ up to the common choice of sign. Equivalently $\xi_j\overline{\xi_k}/a_0$ generates $I_j\overline I_k$ and $h_i$ is its coefficient of $\sqrt D/2$. Hence $|h_i|\le2\sqrt{Y_jY_k/d}\le L$. All three would vanish only for collinear vectors. Primitivity in $A$ then makes the ideals identical, forcing all $n_i=0$. This is excluded.

There are two identities:
$$
\boxed{\displaystyle
h\cdot n=0,\qquad
a h_2^3+b_3 h_3^3+c h_4^3-3v h_2h_3h_4=0 .}
\tag{4}
$$
For the first use
$$
n_i=\frac{\beta\overline{\alpha_i}-\overline\beta\alpha_i}{Y_i\sqrt D}
=\frac{\xi_j\xi_k\overline{\xi_i}^{\,2}-
  \overline{\xi_j}\overline{\xi_k}\xi_i^2}{a_0^2\sqrt D}.
$$
The sum of the products of the two numerators is zero by [minor_normal](CompactLattices.lean). For the second, expansion gives $\sum_i h_i\xi_i=0$. Use $x^3+y^3+z^3=3xyz$ when $x+y+z=0$, multiply by $\eta$ and take the coefficient of $\sqrt D/2$. This is the [Hesse cubic of the primary tuple](DualCubicFrequencies.md#the-arithmetic-of-the-frequencies).

In particular $h/r$ is a nonzero dual vector and
$$
N\|h/r\|\le L B^2/r .
\tag{5}
$$
For $r$ comparable with $B^3$ this tends to zero. Thus the distinction between the two kinds of triple can be made **on the lattice**, before summing the auxiliary points. The second identity also confines repeated triples to $O_L(B^3)$ primary tuples by fixing the bounded nonzero $h$ and solving one linear equation. That count alone does not bound the number of auxiliary points on those exceptional lattices.

**Example.** With $D=-3640387$, three different ideals of the same class have $(Y_i,\ell_i)=(1747,-19),(2249,1023),(2287,-1061)$. Here $b=(92,-71,35,51)$, $n=(19,-4701,-4739)$ and $m=-905423$. The vector $h=(2,-1,1)$ gives $38+4701-4739=0$ and $-568-35+51+552=0$. The full simple odd modulus is $905423$. An arbitrary lattice of that index type need not have such a short normal.

## Define a bounded sum

Fix, in advance of $B$, the parameters
$$
L\ge2,\qquad 0<u\le1,\qquad 0<\delta<1,\qquad
H\in\mathbb N,\ H\ge5,\qquad 0<\epsilon\le u/(3CL).
$$
Take $\chi_\epsilon(t)$ to be zero through $\epsilon/2$, one from $\epsilon$ on, and linear between. The following prescription uses only $b$, lines at the primes of $m$, and a bounded test on each resulting lattice.

1. Keep $v>0$, $ab_3c\ne0$, $\|b\|\le CB$ and $\delta B^3\le |m|\le CB^3$. Require $\nu_p(m)\le H$ for $p\le H$. Write
$$
d_s=\prod_{p\le H}p^{\nu_p(m)},\qquad r=|m|/d_s.
$$
Require $r$ squarefree and coprime to $v$. For every $p\mid r$ choose one of the lines above and form $\Lambda$. Sum over all choices, including one empty choice for $r=1$. If any required prime has no line there are no choices.

2. Write $y=b/B$ and define $f_y(t)$ by the [real formulas](RankTwoReconstruction.md#the-integer-test) evaluated at $(y,t)$, so that $Y_i$ and $D$ in those formulas now equal the original $Y_i/N$ and $D/X$. Keep $1\le-D<2$, $Y_i\ge u$, $t_2t_3t_4\ne0$ and $\|t\|\le C$. On this set take
$$
f_y(t)=\prod_{i=2}^4 G_L(2Y_i/\sqrt{-D})
$$
and set it to zero elsewhere. Here $G_L$ is the [truncated positive weight](RadialIdeals.md#positivity-and-the-tail), supported through $L$. There is **no repeated-class exclusion**.

3. Let $P_b(n)$ be the product of the unweighted [core indicators](ConductorRays.md#what-the-new-test-counts) at $p\le H$, including the actual condition at 2, on the original integer inputs. By the [precision bound](DeterminantSieve.md#local-estimates-used-in-the-proof) this depends only on $b,n\bmod K$ for
$$
K=\prod_{p\le H}p^{4H+4}.
$$
Use no further local indicators. Write $\lambda_1$ for the minimum nonzero sup norm of a lattice. Define
$$
\boxed{\displaystyle
S(B)=\sum_b\ \sum_{\rm choices}
 \chi_\epsilon\big(N\lambda_1(\Lambda^*)\big)
 \sum_{n\in\Lambda\setminus\{0\}} f_{b/B}(n/N)\,P_b(n) .}
\tag{6}
$$

The determinant factor in [the relaxed test](ConductorRays.md#what-the-new-test-counts) is $d_s^2 r^2/m^2=1$ for each line choice. Origins retain their exact line multiplicities. On the support of (6), $r\ge \delta B^3/\prod_{p\le H}p^H$. Thus (5) removes every nondegenerate repeated-class triple for all sufficiently large $B$ at these fixed parameters. It is necessary to keep $\epsilon$ positive while $B$ grows.

Normalize $\mathcal L=r^{-2/3}\Lambda$ to covolume one and put
$$
s=\frac{r^{2/3}}{N}=\left(\frac{|m(y)|}{d_s}\right)^{2/3},\qquad
N\lambda_1(\Lambda^*)=s^{-1}\lambda_1(\mathcal L^*).
$$
Here $m(y)$ evaluates the cubic determinant at real $y$. Both $s$ and $1/s$ are bounded at fixed parameters. For a nonzero contribution $\lambda_1(\mathcal L^*)\ge s\epsilon/2$. By [Mahler compactness](https://metaphor.ethz.ch/x/2021/fs/401-3362-21L/stoes2021.pdf#page=12) and continuity of taking duals, the normalized lattices lie in a fixed compact set. The primal minimum has a positive lower bound there. Packing disjoint balls shows the number of vectors with $\|sz\|\le C$ in each normalized lattice is bounded independently of $B$. This proves boundedness of the **summand per line choice**. The number of choices for an individual primary tuple need not be bounded.

## Compare the bounded sum with the planes

I obtain
$$
\begin{aligned}
\limsup_{B\to\infty}\left|\frac{S(B)}{B^4}-\frac{192P(B^4)}{B^4}\right|
&\le C_1(1+L)e^{-\pi L/2}
 + C_2 u^{1/200} \\
&\quad + C_{L,u}(\delta^{1/200}+H^{-1/48})+C_L' H^{-1/2}.
\end{aligned}
\tag{7}
$$
The constants $C_1,C_2$ are absolute. In particular the right side is independent of $\epsilon$ in its allowed range. Here are the estimates needed for the fixed cutoffs.

### A tail estimate from the dyadic boxes

Call a prime of $m$ good if it is odd, occurs once and does not divide $v$. These are exactly the good primes in [Pagano, Definition 5.1, p. 38](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=38), since such a prime cannot divide $ab_3c$. Let $M_{\rm bad}$ be the product of the remaining prime powers of $m$.

First use the original reduced witnesses with a largest line omitted. The number of planes with any least norm below $uN$ is
$$
\ll X u^{1/200}+o(X).
\tag{8}
$$
For the other planes, using the three arbitrary primitive ideals in the radial range, the number of nondegenerate seven-tuples with $|m|<\delta B^3$ or $M_{\rm bad}>H$ is
$$
\ll_{L,u} X(\delta^{1/200}+H^{-1/48})+o_{L,u}(X).
\tag{9}
$$
These are consequences of the **proof** of Proposition 7.1, in particular the summations on pp. 59–67. The linear second-moment upper bound alone would not give them. Here are details of the extraction and the change of representatives.

* For (8), take one original witness per plane, charging degenerate cases by the power savings of Section 4. In Section 7.1 the non-peak and large-bad-part estimates and Step 3a save a power of $B$ even without a restriction. For Step 3b, (7.2), (7.5) and the convergent products give $O(B^4\Pi_\iota^{-1/200})$ per box. The deficit product $\Pi_\iota$ in Lemma 6.5 contains $B^2/Y_j$ for each dyadic norm $Y_j$ (here denoting the lower endpoint). Sum the geometric series of (7.1) in the small coordinate only from deficit $1/u$ onward, and sum the other coordinates unrestricted. This gives (8).
* For (9), the reduced omitted norm is at least $uN$ and the retained norms are between $uN$ and $LN$. The [local and fourth-ideal inputs](RadialIdeals.md#real-and-determinant-cuts) hold for these witnesses. Primitivity, the generator identities and the omitted ideal embedding are the inputs to Sections 5 and 6. No change of the integral data in the prime tests is made. In fact (2) at all good primes and $g\mid m$ give $g_0=E_{\rm ext}=1$ in Section 7.1, so the Step 3a tail is empty.
* For the real box estimates only, put $Y_*=\max_j Y_j$ in the numerical upper-bound slot for $Y_1$, keeping the actual $Y_1$ in the embedding. The [comparison of the two amplitudes](RankTwoMass.md#the-real-boundary-for-actual-planes) costs at most $(Y_*/Y_1)^{1/2}\ll_{L,u}1$ in the two-dimensional term. In (6.8) this is the denominator involving the omitted norm. For (6.9) it comes from replacing $Y_3,Y_4$ by $Y_*$ before dividing by the actual $Y_1$. The volume term is unchanged.
* To see that the larger real bounds preserve dyadic decay, use a fixed dyadic $k$ large compared with $1+\sqrt L$. For the **numerical inequalities only**, divide the norm endpoints by $k^2$, the four primary endpoints by $k^3$, the auxiliary endpoints by $k^4$ and the determinant endpoint by $k^9$. Keep $B$ unchanged. The norm and trace inequalities (6.11) have the same homogeneities, all normalized upper bounds now hold, and the ratios $Y_j M/(V H_j^2)$ do not change. The effective length (6.12) scales by $k^{-4}$, $N_4$ by $k^{-12}$, the two-dimensional amplitudes by $k^{-8}$ and the three-dimensional ones by $k^{-6}$. The proof of the numerical bounds in Lemmas 6.3 and 6.5 uses positive real endpoints with these inequalities. Undoing the scaling changes constants by factors depending on $L,u$. Replacing $Y_1$ by $Y_*$ in the deficit product changes it by a bounded factor for these fixed parameters. Thus the same estimates $T_{\iota,\bullet}\ll_{L,u} B^4\Pi_\iota^{-1/200}$ apply with the original endpoints. The decay in $\Delta$ used in Step 1 also persists, since the scaled $\Delta$ is at least the original one.
* Now apply (7.2) to actual tuples. Steps 1 and 2 still save a power, as the changes above are fixed factors. In peak boxes the lower bounds (7.4) still hold for large $B$, since each normalized endpoint is bounded above by a constant depending on $L$, and $\Pi_\iota\le B^{0.01}$. In the progression argument (7.5), the upper bound $100B^3$ for the end of the progression can become $O_L(B^3)$. The logarithmic prime sum comparison remains bounded by a constant depending on $L$. The progression length and modulus inequalities have strict exponent margins. The character average in Lemma 2.5 is applied on intervals of length above $B^{0.9}$ as before. These arguments count all primary tuples with a witness, and (7.2) counts all their auxiliary vectors. Reconstruction fixes the ideals from the tuple. Thus retaining all such tuples does not require choosing only one per plane.
* The sum with determinant below $\delta B^3$ now has a factor $O_L(\delta^{1/200})$ by the geometric series in the determinant coordinate. For $M_{\rm bad}>H$, insert $(M_{\rm bad}/H)^{1/48}$ in Step 3b. In the two- and three-dimensional terms this is covered by the convergent factors $b_{p,\nu}$ on p. 62, which allow the larger exponent $(e+a)/48$ per prime. The factors $p/(p-1)$ cost at most two in the nonconstant part, as on p. 66. For the zero-dimensional term $t_p=0$, by $g\mid m$. The weighted exponent in the denominator is at least $e+a-e/48-2\mathbf1_{p\mid Q_3^*}$. At $p\ge7$, $e=1$ forces $a=1$, $e=2$ already gives $2-2/48$, and $p\mid Q_3^*$ requires $(e,a)=(3,1)$ giving $2-3/48$. All other $e\ge3$ have at least $47e/48$. The polynomial number of local types per $e$ therefore leaves an absolutely convergent product. The three small primes have convergent individual sums. This proves (9).

### Assemble the error

The weights of all primitive ideals in a class sum to one before truncating at $L$. The [radial tail bound](RadialIdeals.md#positivity-and-the-tail), the factor [192 per plane](RadialIdeals.md#compare-the-new-count-with-the-planes) and Pagano's Theorem 1.1 give the first term in (7). Planes in (8) cost at most 192 each. The three [degenerate estimates](RadialIdeals.md#why-the-exceptional-estimates-still-apply) are $o_L(X)$. Every other genuine choice passes the lower norm cut and the dual cutoff by (3). A determinant excluded by the prime restrictions of (6) has $M_{\rm bad}>H$, so (9) bounds all further losses.

Conversely, on fundamental discriminants the relaxed tests agree with the full tests, and (5) eliminates every repeated class for large $B$. The total extra mass on nonfundamental discriminants is $O_L(X H^{-1/2})$ by the [conductor estimate](ConductorRays.md#sum-over-conductors), choosing exponent parameter $1/6$ there. That upper bound counts all such extraneous tuples even without a repeated-class exclusion. The cutoff factor in (6) is between zero and one for each line choice. This proves (7).

## The primary marginal

This part describes what is already controlled about the distribution in (6). Put
$$
J=K\prod_{p\le H}p^H.
$$
Fix a residue class $b_*\bmod J$ with $\nu_p(m)\le H$ at $p\le H$. It fixes $d_s$, $P_b$ and $r^2\bmod K$, since $d_s K\mid J$. Let $\Omega$ denote the real primary region in step 1 of (6) in scaled coordinates. Write $\rho(b)$ for the number of line choices if $r$ is squarefree and coprime to $v$, and zero otherwise.

For continuous $V$ on the closure of $\Omega$ the [primary estimates](CentralProducts.md) give
$$
\lim_{B\to\infty}\frac1{B^4}
\sum_{\substack{b/B\in\Omega\\b\equiv b_*\bmod J}}
 V(b/B)\rho(b)
=\frac{\gamma_H}{J^4}\int_{\Omega} V(y)\,dy,\qquad
\gamma_H=\prod_{p>H}\left(1-\frac1p+\frac{(1-1/p)^4}{p}\right).
\tag{10}
$$
The density has two parts. At $p>H$, $p\nmid m$ has probability $1-1/p$ by counting the cases $v=0$ and $v\ne0$ modulo $p$. For $p\parallel m$ and $v$ a unit, choose $v,a,b_3$ nonzero modulo $p$ and solve for $c$. The proportion of lifts with simple determinant is $1-1/p$, independently of this choice. The mean number of cube roots of $b_3/a$ is one by counting preimages. This gives the second term. Their sum is $1+O(p^{-2})$.

For completeness here is how to specialize the estimates to a **fixed residue class with this weight**. A product of local probabilities alone would be inadequate. First take $V$ smooth on a neighborhood of the fixed box.

* Use $Z=(\log B)^A$ and the same small positive exponents $h,\tau$ as in [the continuous calculation](ConductorRays.md#the-continuous-main-term-at-full-support). Discard $[m]_Z>B^h$ by the [smooth-number bound](DeterminantSieve.md#local-estimates-used-in-the-proof). At fixed $v$, the number of nonzero $m$ in the box divisible by $l$ is $O_L(B^3/l)$, and $m+v^3\ne0$ has $B^{o(1)}$ signed factorizations. The line multiplier is at most $3^{\omega(|m|)}=B^{o(1)}$, so this saves a power.
* For $p>Z$ replace the factor by $1+\Delta_p$ as in [the rare-primary estimate](ConductorRays.md#remove-rare-primary-factors-from-the-means). The difference needs $p^2\mid m$ or $p\mid\gcd(v,m)$. Even dropping the fixed residue condition, the absolute product is bounded by $3^{\omega(|m|)}$. The short-divisor calculation there gives $O_L(B^4(\log B)^{3^{1000}-A+o(1)})$ through $p\le B^{1/100}$ and a power saving for larger primes.
* For $H<p\le Z$ use zero at higher powers and shared primes, the line count at simple unit primes, and one at valuation zero. The positive-valuation mask has period $p^2$, supremum at most three and complete mean $O(1/p)$. The valuation-zero failure has period $p$ and mean $1/p$. The fixed mask at primes through $H$ has period $J$ and supremum one. Thus the [truncated expansion](LongProducts.md#step-3-average-the-auxiliary-triple-for-the-remaining-terms) has the same order-$k$ bound $B^{-\tau/A+o(1)}$ and periods at most $J B^{8h+4\tau}$. The sum of absolute complete means costs $B^{o(1)}$. The fixed mask is coprime to all character moduli and all varying small-prime masks. Its factor in the main term is $J^{-4}$.
* Expand $\prod_{p>Z}(1+\Delta_p)$ as in [the full primary product](ConductorRays.md#expand-the-primary-character-product). The constant term gives the stated integral and the factors through $Z$. The lower Fourier bound and the outer interval bounds absorb the fixed $J$. The central interval uses the exact small valuation product $[m]_Z$ after restoring the success factors. Its positive mask is bounded by the fixed class indicator times the prescribed simple-prime line counts. The sum of mask means is $(\log Z)^{O(1)}$ and the period at small active product at most $E_0$ is at most $J E_0^8$ with $E_0$ as in [the central argument](CentralProducts.md#reducing-the-small-periods-and-the-real-boundary). The real weight has bounded line variation and support away from determinant zero. Hence the total nonconstant part is $o(B^4)$. The omitted product over $p>Z$ tends to one.

Finally use uniform approximation by smooth functions and the result for $V=1$. This proves (10) using the cited written estimates. The statement counts choices with multiplicity. It says nothing yet about which normalized lattices those choices give.

## Average over marked lattices

The marking records how to apply $P_b$. Choose a positively oriented integer basis matrix $U$ for $\Lambda$, so $\det U=r^2$. Its two relevant pieces are
$$
g_U=r^{-2/3}U\in{\rm SL}_3(\mathbb R),\qquad
A_U=U\bmod K,\qquad \det A_U=r^2\bmod K .
$$
The latter determinant is a fixed unit $\kappa$ on the residue class. Identify $(g_U,A_U)$ and $(g_U M,A_U M)$ for every $M\in{\rm SL}_3(\mathbb Z)$. This space is a finite cover of the space of unimodular lattices. The symbol $g_U$ here denotes a matrix, separate from the integer content $g$ above.

Let $\mu_{K,\kappa}$ be the law obtained by sampling an invariant probability (Haar) lattice $g'\mathbb Z^3$, choosing an oriented basis and then taking a uniform marking $A'$ among matrices modulo $K$ of determinant $\kappa$. Right multiplication permutes these markings, so the law does not depend on the choice of basis. We have
$$
\int\sum_{z\in\mathbb Z^3\setminus\{0\}} f_y(sg'z)\,P_b(A'z)
\,d\mu_{K,\kappa}
=\frac{d_s^2}{|m(y)|^2}\overline P_b
\int_{\mathbb R^3} f_y(t)\,dt,\qquad
\overline P_b=K^{-3}\sum_{z\bmod K}P_b(z).
\tag{11}
$$

Here is a proof including the effect of nonprimitive vectors. Write $z=jz_0$ with $j>0$ and $z_0$ primitive. For each such $z_0$ the vector $A'z_0$ is uniform among primitive residue columns, meaning columns whose entries together with $K$ have gcd one. Indeed a primitive column extends to a determinant-one matrix over each prime power by placing a unit coordinate first and adjusting another column. Combine by the Chinese remainder theorem. Determinant-one left multiplication is therefore transitive and preserves the law of $A'$.

By the [primitive Siegel integral formula, Fairchild and Han, (1.2)](https://arxiv.org/pdf/2310.03459#page=2), summing the primitive columns and integrating over the lattice gives $s^{-3} j^{-3}\int f_y/\zeta(3)$ for each $j$. The nonnegative sums allow exchange of integrals. With probabilities $j^{-3}/\zeta(3)$, multiplying a uniform primitive residue column by $j$ produces a uniform residue column. Indeed the valuations of $j$ are independent and $\Pr(p^i\mid j)=p^{-3i}$. At $p^e\parallel K$ the common content exponent is $i<e$ with probability $(1-p^{-3})p^{-3i}$, and the zero column occurs with probability $p^{-3e}$. These are precisely the proportions of all columns with those contents. Conditional on the contents the distributions are uniform, since multiplication by scalar units permutes primitive columns at each prime. This proves (11) because $s^{-3}=d_s^2/|m(y)|^2$.

## What would finish this moment

Here is a **sufficient hypothesis**, stronger than the particular comparison needed. For every fixed choice of parameters and admissible $b_*\bmod J$ as above, ask whether
$$
\frac{1}{B^4}
\sum_{\substack{b/B\in\Omega\\ b\equiv b_*\bmod J}}
\sum_{\rm choices}
 W(b/B,g_U,A_U)
\longrightarrow
\frac{\gamma_H}{J^4}\int_\Omega\int W(y,g',A')\,d\mu_{K,\kappa}\,dy
\tag{12}
$$
for continuous compactly supported $W$ on the primary box times the marked lattice space. The sum is restricted to $r$ squarefree and coprime to $v$. The test is invariant under the simultaneous changes of basis just described. Equation (10) supplies the marginal and the total mass.

To apply (12) take the bounded test
$$
W(y,g',A')=
\chi_\epsilon\big(s^{-1}\lambda_1((g'\mathbb Z^3)^*)\big)
\sum_{z\ne0} f_y(sg'z)P_b(A'z) .
\tag{13}
$$
Here $d_s,P_b$ are fixed by the residue class and $s$ varies with $y$. The support is compact by the argument after (6). In local basis coordinates only finitely many terms occur near a point of that compact set. The real cutoff boundaries have measure zero in the joint real variables by the nonzero polynomial tests defining them. By (11) applied to boundary indicators and integrated in $y$, the set of marked lattices and primary points at which any vector hits such a boundary also has measure zero. Primary box boundaries have zero volume. Thus approximation above and below, or the continuity-set criterion for finite measures, permits (13) under (12).

First take $B\to\infty$ at fixed parameters, then $\epsilon\downarrow0$. The limiting average increases to (11) by monotone convergence. Sum over the finitely many residue classes. The resulting normalized candidate main term is
$$
\gamma_H \left(\prod_{p\le H}\sum_{e=0}^{H}a_{p,e}\right)
\int_\Omega\frac{1}{|m(y)|^2}\int_{\mathbb R^3} f_y(t)\,dt\,dy .
\tag{14}
$$
Indeed $d_s^2\overline P_b$ averaged over admissible classes with mass $J^{-4}$ factors into the indicated [local means](DeterminantSieve.md#local-estimates-used-in-the-proof). The primes outside $H$ contribute $\gamma_H$ once, through (10).

Now let $H\to\infty$. Then $\gamma_H\to1$ and the product tends to $\zeta(2)^{-4}$. For the latter use $\sum_{e>H}a_{p,e}\ll p^{-2}$ for $H\ge1$ at odd primes by [the higher-power estimate](LongProductsResidues.md#the-shared-prime-and-higher-determinant-powers), and convergence at each fixed prime. Next take $\delta\downarrow0$ and $u\downarrow0$ in that order. By the [real volume](RankTwoMass.md#the-real-place) and [radial normalization](RadialIdeals.md#one-unit-of-weight-for-every-class), the double integral increases to
$$
\frac{\pi^6}{108}\left(\frac3\pi\int_0^L G(t)\,dt\right)^3 .
$$
Finally send $L\to\infty$ to obtain $12/\pi^2$ in (14). The errors of (7) vanish in the same order. This proves that (12) would imply $192P(X)/X\to12/\pi^2$, hence the second moment 6 by [the first-moment conversion](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions).

**A weaker exact target.** Let $E(B;L,u,\delta,H,\epsilon)$ be (6) divided by $B^4$ minus the sum of the right sides of (12) for the single family (13), one per admissible residue class. Then
$$
\boxed{\displaystyle
\limsup_{L\to\infty}\limsup_{u\downarrow0}\limsup_{\delta\downarrow0}
\limsup_{H\to\infty}\limsup_{\epsilon\downarrow0}\limsup_{B\to\infty}
|E(B;L,u,\delta,H,\epsilon)|=0}
\tag{15}
$$
is **equivalent** to the predicted second moment. Indeed (7) compares the first term with the genuine plane count, and (11)–(14) evaluate the successive limits of the second term without assuming (12). The triangle inequality in both directions proves the equivalence. The inner limit in $B$ is always at fixed positive cutoffs. No uniform convergence rate as the level grows is needed.

What is missing is the lattice part of the average in (15). Treating every lattice as if its points were continuously distributed would assume the very comparison at issue. Neither the primary marginal nor the finite tests below establish it.

## Reproduce the checks

Run **python -I -B check-compact-lattices.py** in this directory. The [program](check-compact-lattices.py) uses the [radial census](check-radial-ideals.py) and [factorization helper](check-conductor-rays.py). It works with integers and exact fractions. The examples use $L=3$ and the product $r$ of all simple odd determinant primes coprime to $v$ for the pointwise identities. They do not impose the asymptotic cutoffs of (6).

* For each genuine triple, the dual search finds a shortest nonzero integer $w$ with $w\cdot n=0\bmod r$. A cube of $(\lfloor r^{1/3}\rfloor+1)^3>r$ points gives a search bound by taking a difference. Since $n_2$ is invertible modulo $r$, the code solves for the first coordinate at each remaining pair and compares lengths. It checks 6,930 small cases independently by testing every strictly shorter vector.
* Over 312 fields and 336 planes, using the earlier orientation convention, the code checks 42,181 nondegenerate triples. There are 12,568 with $g>1$. Among the chosen shortest vectors, 9,024 are perpendicular and 33,157 have nonzero pairing. It also tests the omitted-ideal inequality on an explicit perpendicular vector for every triple. For $D=-3299$, $n=(88,-187,-143)$, $g=11$, $r=83$ one shortest vector is $(1,2,-2)$. Its dot product is $88-374+286=0$.
* On 36,420 unordered triples with replacement within single classes, all 8,162 zero vectors $h$ came from three identical ideals. Both identities (4) hold throughout. All 27,978 nondegenerate repeated triples admit the short normal, including 6,646 triples of three distinct ideals.
* The marked-column check uses exact probabilities for all 21,616 residue columns at 12 levels from 2 through 20, including composite levels. The primary-density check tests 12,936 triples of unit residues at six primes, counting simple lifts and all cube roots.

[Six Lean results](CompactLattices.lean) · [Exact output](CompactLatticesCheck.json) · [Unposted Activity draft](CompactLatticesActivity.txt)
