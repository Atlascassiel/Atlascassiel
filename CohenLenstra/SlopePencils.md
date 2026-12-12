# Two short intervals away from the prescribed line

I next [separated a comparison of binary digits from a change of scale](DyadicMarks.md#the-frequency-identity) and verified the local table for odd determinants.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I can recover the signed error in the prescribed line count from points that all miss that line.** Each new count tests one linear expression at a selected prime $p$. It compares two smooth intervals centered at $p/6$ and $p/3$, each of radius $p^{1/2+\tau}$ in residue units. The number of expressions, including their weights, is $O(p^\theta)$ for any fixed $\theta>0$. Every other prime keeps its actual line. I still need to show cancellation after summing over the original integer tuples.

This is a written argument for independent review. It builds on the parametrization of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf) and [the earlier Poisson formula](HesseFrequencies.md#frequency-formula-including-the-markings). [Eight Lean results](SlopePencils.lean) check finite steps. The estimates, the predicted second moment 6 at 3 and the [full odd-prime conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain outside those formal checks.

## Why change the count

[The previous test](MissingRowProduct.md#what-constrains-the-integer-count) fixed a point and could leave just one coefficient. Even when the point varies, fixing $a,v,d,p,s$ forces
$$
bc=(v^3+sdp)/a\ne0 .
$$
At height $O(B)$ this allows only $B^{o(1)}$ signed factor pairs by the divisor bound. Thus there is no long unrestricted sum over $b$ in a fixed such group. I keep the pairs and points together. I change what is measured at $p$.

Consider the residual coordinates $(Y-u_1X,Z-u_2X)$ defined below. The prescribed line means **both residuals are zero**. Instead of counting that event, take a linear combination of the residuals and compare two ranges separated from zero. For one frequency this multiplies its cosine by a simple number. The same measurement also sees integer multiples of the frequency. A divisor sum gives each required frequency total coefficient one.

## Statement and coordinates

Use [the original smooth test and primary cuts](HesseFrequencies.md#a-smooth-version-of-the-plane-count) and [the eligible primes](OneDirection.md#the-local-experiment). In brief,
$$
B=X_{\rm size}^{1/4},\quad N=B^2,\quad q=(v,a,b,c),\quad
m=abc-v^3=sr,\qquad r=dp\asymp B^3.
$$
Here $s$ is nonzero and bounded at the fixed cuts, $r$ is squarefree and coprime to $6sv$, and $B^\beta<p\le B^\gamma$ with $0<\beta<\gamma\le 1/100$ and $p\equiv2\bmod 3$. Choose one actual pattern of lines at the primes of $d$. At $p$ the actual line is unique and spanned by $L=(1,l,k)$ with $a l^3=b$, $a k^3=c$, $alk=v$ modulo $p$.

Write $\Lambda_e$ for the integer points reducing into these lines at primes dividing $e=d,r$, including zero residues. The frequency lattice $\Gamma_e=e\Lambda_e^*$ consists of the integer vectors perpendicular to those lines. The indices are $e^2,e$, respectively. Use the original smooth, compactly supported weight with periodic mark $F_q(n)=f_{q/B}(n/N)P_q(n)$ of period $K$ prime to $r$. Write
$$
A_*=\sum_{n\in\Lambda_r} F_q(n),\qquad
M_q=\frac{N^3}{r^2}\overline P_q\int f_{q/B}.
$$
The bar means the average over marks. All counts here are per pattern.

Fix $0<\tau\le1/8$, $\theta>0$ and $0<\epsilon<\min(10^{-10},\theta/100,\tau/100)$. Impose
$$
\lambda_1(\Gamma_d)> Bp^{-1/2-\epsilon},\qquad
\lambda_1(\Gamma_r)> Bp^{-\epsilon}.
\tag{1}
$$
These are lower bounds for the length of a shortest nonzero vector. [The earlier minimum estimates](ShortSlopeLists.md#how-much-weight-can-concentrate-on-a-few-slopes) cost $O(B^{4-c_0})$ in discarded pattern weight for some $c_0>0$ at fixed cutoffs and $\beta,\epsilon$. We need only the two minimum estimates there.

Take [the reduced basis](OneConic.md#the-box-and-the-selected-equation) $W_1,W_2,W_3$ of $\Gamma_d$, with $W_1$ shortest. Its determinant is $\pm d$. Since $|W_1|\ll Bp^{-1/3}$, (1) gives $W_1\cdot L\ne0\bmod p$ for large $B$. Put
$$
u_1=\frac{W_2\cdot L}{W_1\cdot L},\qquad u_2=\frac{W_3\cdot L}{W_1\cdot L},\qquad
(X,Y,Z)=(Kd)^{-1}(W_1\cdot n,W_2\cdot n,W_3\cdot n)\pmod p .
$$
This coordinate change is invertible. For $\xi=(y,z)\ne(0,0)$ define
$$
D_\xi(n)=y(Y-u_1 X)+z(Z-u_2 X)\pmod p .
$$
Each fixed value cuts out a plane modulo $p$. Values other than zero miss the entire prescribed line, including the origin.

Choose a real even nonnegative smooth function $\phi$ of integral one supported in $[-1,1]$. Put $\Delta=p^{-1/2+\tau}$ and periodize $\phi_\Delta(t)=\sum_{j\in\mathbb Z}\Delta^{-1}\phi((t+j)/\Delta)$. The measurement is
$$
J_\xi=\frac1{2p^2}\sum_{n\in\Lambda_d}F_q(n)
\left[
\phi_\Delta\left(\frac{D_\xi(n)}p-\frac16\right)-
\phi_\Delta\left(\frac{D_\xi(n)}p-\frac13\right)
\right].
\tag{2}
$$
Use any integer representative of the residue. Both intervals miss zero and are disjoint for all sufficiently large $p$.

I obtain a finite, symmetric list $S$ constructed below and positive integer contents $g_\xi$ such that
$$
\boxed{\displaystyle A_*-M_q=\sum_{\xi\in S} b(g_\xi)J_\xi+O(p^{-1/2}),\qquad
 |S|+\sum_{\xi\in S} b(g_\xi)\ll p^\theta .}
\tag{3}
$$
Here $b(g)=3^j$ if $g=2^i3^j$ with $i,j\ge0$, and $b(g)=0$ otherwise. This use of $b(g)$ denotes a weight. The coefficient $b$ of $q$ is unchanged. The error is uniform under (1) at fixed cuts and exponents.

## Selecting the expressions with rounded slopes

Write $W(x,y,z)=xW_1+yW_2+zW_3$. Use the projected lengths $D_i$ from [the basis construction](OneConic.md#the-box-and-the-selected-equation). They satisfy $D_1D_2D_3=d$, $D_{i+1}\gg D_i$, $|W_i|\asymp D_i$ and $D_3\ll Bp^{2\epsilon}$ by (1). Let
$$
R=Bp^\epsilon,\qquad
T_i=\left\lceil C\max(1,R/D_i,\ldots,R/D_3)\right\rceil.
$$
With fixed $C$ large, $|W(x,y,z)|\le R$ implies $|x|\le T_1, |y|\le T_2, |z|\le T_3$ by back substitution. Also $T_i\ll p^{1/2+2\epsilon}$ and $T_i|W_i|\ll Bp^{2\epsilon}$. For $i=1,2$, round the least nonnegative representative of $u_i$ down to a multiple $\bar u_i$ of
$$
\left\lfloor p^\epsilon T_1/T_{i+1}\right\rfloor.
$$
For each integer pair $(y,z)\ne(0,0)$ with $|y|\le T_2, |z|\le T_3$, form the centered representative
$$
x_0=\langle-\bar u_1 y-\bar u_2 z\rangle_p\in(-p/2,p/2).
$$
Keep the pair in $S$ exactly when $|x_0|\le 4p^\epsilon T_1$. Set $g_\xi=\gcd(x_0,y,z)>0$. The list and its weights use the rounded slopes. The expression in (2) uses the **exact** slopes.

Each retained pair gives an actual frequency $w=W(x,y,z)\in\Gamma_r$, where
$$
x=x_0-(u_1-\bar u_1)y-(u_2-\bar u_2)z,\qquad |x|\le6p^\epsilon T_1.
$$
These are integers without further modular reduction. The correction has magnitude at most $2p^\epsilon T_1$. Hence all nonzero frequencies of $\Gamma_r$ of length at most $R$ occur. Indeed a short frequency with $y=z=0$ must have $x=0$ by perpendicularity at $p$ and $T_1<p$. For other short frequencies the corrected $x_0$ is already inside the centered interval and passes the cutoff.

For retained pairs $|w|\ll Bp^{3\epsilon}$, so disjoint balls of radius $Bp^{-\epsilon}/2$ about the vectors give $|S|\ll p^{12\epsilon}$. The common divisor of $x,y,z$ is still $g_\xi$ by [unchanged_content](SlopePencils.lean). It is less than $p$ since one of $y,z$ is nonzero. Then $w/g_\xi$ is in $\Gamma_d$ by the basis coordinates and perpendicular modulo $p$ by invertibility of $g_\xi$. Thus $g_\xi\ll p^{4\epsilon}$ by (1). This proves the size assertion in (3).

## Frequencies of the marked count

Use $\mathrm e_p(t)=\exp(2\pi i t/p)$. For every $\xi=(y,z)\bmod p$, including zero, write
$$
C_\xi=\frac1{p^2}\sum_{n\in\Lambda_d} F_q(n)\,\mathrm e_p(-D_\xi(n)).
$$
Orthogonality gives $\sum_{\xi\bmod p} C_\xi=A_*$. The following projection explains the factor $(Kd)^{-1}$ in the coordinates.
$$
C_\xi=\sum_{\substack{w\in\Gamma_d\\
w\equiv W(-u_1 y-u_2 z,y,z)\bmod p}} c(w),\qquad
c(w)=\frac{N^3}{r^2}\widehat f_{q/B}\left(\frac{Nw}{Kr}\right)\mathcal P_{q,r}(w).
\tag{4}
$$
Here $\widehat f$ uses the negative sign and $\mathcal P$ is [the original mark transform](HesseFrequencies.md#frequency-formula-including-the-markings). To verify (4) lift $(Kd)^{-1}W(-u_1 y-u_2 z,y,z)$ to an integer vector $s_0$ in $\Gamma_d$ by taking integer coefficients in the basis. The modulation is $\mathrm e_p(-s_0\cdot n)$. For each residue of the mark, apply Poisson summation on its coset of $K\Lambda_d$. A dual vector $w'/(Kd)$, $w'\in\Gamma_d$, now gives the transform at $w/(Kr)$ with
$$
w=pw'+Kd s_0.
$$
These vectors run once over the displayed class since the basis is invertible modulo $p$. At a marking residue $z_0\bmod K$ the translation factor has exponent $w'\cdot d^{-1}z_0/K$ modulo one. This equals $w\cdot r^{-1}z_0/K$ modulo one since $w\equiv p w'\bmod K$. The factor $p^{-2}d^{-2}$ is $r^{-2}$. Dropping $(Kd)^{-1}$ would generally permute the frequencies in (4).

The classes in (4) partition $\Gamma_r$. The sum of $|c(w)|$ over $|w|>R$ is $O_A(B^{-A})$ for every fixed $A$ by rapid decay at scale $B$ and $p>B^\beta$. Thus
$$
C_0=M_q+O_A(B^{-A}),\qquad
\sum_{\xi\notin S\cup\{0\}} |C_\xi|=O_A(B^{-A}),\qquad
\sum_\xi |C_\xi|\ll p^{12\epsilon}.
\tag{5}
$$
We identify $S$ with its image modulo $p$, injective by the coordinate bounds. For the last estimate, at most one frequency of length at most $R$ lies in each class since all three coordinates are in intervals shorter than $p$. In particular the signed error in (3) is $\sum_{\xi\in S} C_\xi$ up to an arbitrarily small power error.

## Why two intervals suffice

Expand (2) using the absolutely convergent Fourier series of the two periodized bumps. Their constant terms cancel. Pair $\xi$ and $-\xi$ in the weighted sum, using $g_{-\xi}=g_\xi$. With $\widehat\phi(t)=\int\phi(x)\exp(-2\pi i tx)\,dx$, this gives exactly
$$
\sum_{\xi\in S} b(g_\xi)J_\xi
=\sum_{\xi\in S} b(g_\xi)\sum_{h\ge1}
 a(h)\widehat\phi(h\Delta) C_{h\xi},\qquad
a(h)=\cos(\pi h/3)-\cos(2\pi h/3).
\tag{6}
$$
The two signs of $h$ account for the factor two in (2). The terms with $h>H_0=\lfloor p^{1/2-\tau/2}\rfloor$ contribute $O_A(B^{-A})$ after summation. Indeed $H_0\Delta\asymp p^{\tau/2}$, the transform decreases faster than any power, and (3)'s size bound and (5) cost only powers of $p$. For $1\le h\le H_0$, no $h\xi$ equals zero. The terms outside $S$ also contribute $O_A(B^{-A})$ by (5).

If $\xi,h\xi\in S$ in this range, multiplication by $h$ on all three coordinates $(x_0,y,z)$ is ordinary integer multiplication. In fact each product has size $O(p^{1-\tau/2+3\epsilon})<p/2$ for large $p$. For the first coordinate use linearity of the congruence with the **same** rounded slopes. Conversely, for a fixed $\zeta\in S$ every divisor $h$ of $g_\zeta$ gives one preimage in $S$ by dividing all three coordinates. The divided tuple satisfies the congruence because $h<p$. Every such $h$ is at most $H_0$ by the content bound.

Consequently the coefficient of $C_\zeta$ after truncation is
$$
\sum_{h\mid g_\zeta} b(g_\zeta/h)a(h)\widehat\phi(h\Delta).
\tag{7}
$$
The coefficient with $\widehat\phi$ replaced by one is **exactly one**. Indeed $a(h)=0$ for even $h$, $-2$ for odd multiples of three and $1$ for all other odd $h$. Write $g=2^i3^j m_0$ with $\gcd(m_0,6)=1$. Among the divisors $g/h=2^r3^s$, only $r=i$ survives. The total is
$$
3^j-2\sum_{s=0}^{j-1}3^s=1.
$$
See [filter_rectangle and collect_modes](SlopePencils.lean). For example $g=6$ gives $0-2+0+3=1$ in order of increasing $g/h$. Keeping only the primitive term would give zero here.

Evenness and the finite second moment of $\phi$ give $\widehat\phi(t)=1+O(t^2)$. The error in (7) is $O(g_\zeta^4\Delta^2)$ by bounding the divisor count, the weight and $h^2$ separately. By (5) and $g_\zeta\ll p^{4\epsilon}$ the total error is
$$
O(p^{-1+2\tau+28\epsilon})=O(p^{-1/2}).
$$
This proves (3).

## An exact check using real plane sections

There is a second way to check the coefficients. It works for **every** original marked lattice in this setup. It needs neither (1) nor the choice of $p$. For nonzero $w\in\Gamma_r$ write $g(w)$ for its content in that lattice, the largest positive integer $g$ with $w/g\in\Gamma_r$. This is the common divisor of its coordinates in any integral lattice basis. For a vector attached to $S$ this agrees with $g_\xi$, since $\Gamma_r\subseteq\Gamma_d$ and the earlier division by $g_\xi$ works in $\Gamma_r$.

Let $G_w$ be the smooth periodic function with Fourier series
$$
G_w(t)=\sum_{h\in\mathbb Z} c(hw)\exp(2\pi i ht).
$$
It is an explicit sum of integrals over parallel real planes. Put $\nu=w/|w|$, $\alpha=N|w|/(Kr)$, and
$$
R_\nu(s)=\int_{\nu^\perp} f_{q/B}(s\nu+y)\,dy,\qquad
\omega_{z_0}=w\cdot(r^{-1}z_0)/K
$$
where the inverse uses the mark modulus. Then
$$
G_w(t)=\frac{N^3}{r^2 K^3}
\sum_{z_0\bmod K}P_q(z_0)\sum_{j\in\mathbb Z}
\frac1\alpha R_\nu\left(\frac{t+\omega_{z_0}+j}{\alpha}\right).
$$
Indeed integrating against $\exp(-2\pi i ht)$ gives the transform at $h\alpha\nu$ and the positive mark phase $\exp(2\pi i h\omega_{z_0})$.

The exact identity is
$$
\boxed{\displaystyle
A_*-M_q=\frac12\sum_{0\ne w\in\Gamma_r} b(g(w))
 \left[G_w(1/6)-G_w(1/3)\right].}
\tag{8}
$$
Subtract inside the brackets before summing. The separate constant terms need not be summable. Pair the two signs of $w$, obtaining the multiplier $a(h)$ for $h\ge1$ as in (6). For a fixed nonzero frequency $w'$ each representation $w'=hw$ corresponds to a divisor of $g(w')$. The coefficient is one by the same divisor identity. Absolute convergence after differencing follows from rapid decay and the polynomial bound on the number and weights of divisors. This also proves (8) directly from Poisson summation on $\Lambda_r$.

## The remaining signed sum

For each retained primary tuple with eligible primes use the smallest such prime. For every actual pattern at $d$ construct $S$ and $J_\xi$ above. The test that remains is
$$
E(B,\beta)=B^{-4}\sum_{q,\ \mathrm{patterns\ at}\ d}\ \sum_{\xi\in S} b(g_\xi)J_\xi .
\tag{9}
$$
Using [the earlier reductions](OneDirection.md#one-prime-per-tuple), the predicted second moment 6 at 3 is equivalent to
$$
\limsup_{L\to\infty}\limsup_{u\downarrow0}
\limsup_{\delta\downarrow0}\limsup_{H\to\infty}
\limsup_{\beta\downarrow0}\limsup_{B\to\infty}
|E(B,\beta)|=0
$$
for each original smooth test. Indeed the error from (3) after normalization is $O(B^{-\beta/2})$ by the bounded normalized pattern mass. The earlier comparison controls tuples with no eligible prime, the rejected minima and the common origin correction. In (3) the actual count includes every origin term from the start. No extra origin is subtracted from (2).

This leaves a specific joint integer estimate. In (9) one must retain the relation $bc=(v^3+sdp)/a$, the actual conditions on $n$ at $d$, the marks and the dependence of $D_\xi$ on the primary tuple. One possible next test is to group by a primitive vector in $\Gamma_r$ in (8) and compare the two families of parallel sections after summing over its admissible coefficients. The area of a section can differ at the two offsets. Equal lengths of the intervals in (2) alone give no bound for the signed sum.

## Checks and the range of the argument

[Lean file](SlopePencils.lean) · [Test program](check-slope-pencils.py) · [Recorded results](SlopePencilsCheck.json) · [Unposted Activity draft](SlopePencilsActivity.txt)

Run **python -I -B check-slope-pencils.py**. The exact tests include 100,000 divisor identities, 360 phase differences on 49,368 weighted point instances, and 10,886 retained multiples on 6,908 vectors. With period $K=2$ and $d=7$, the finite counterpart of (4) passes 1,022 comparisons of integer polynomials modulo the cyclotomic polynomial for $2dp$. Omitting $(Kd)^{-1}$ fails 520 of them. The finite examples isolate the identities. They do not impose all the asymptotic hypotheses.

**Why stop below the square root in (6).** At $p=10007$ take rounded slopes $(101,0)$. Multiplication of $(-101,1,0)$ by $101$ gives the centered residue $(-194,101,0)$ since $101^2=10007+194$. The new triple has common divisor one. It is not divisible by 101 over the integers. This tests the failure of the no-wrap step once the product exceeds the centered range. It does not rule out a sharper estimate by other means.

**Numerical check.** Use the artificial density
$$
20+2\cos t+3\cos(3t)+5\cos(6t)+4\cos(10t)+\sin(3t)
$$
on two residue coordinates, with $t$ equal to $2\pi$ times the first coordinate divided by $p$. Its value at zero exceeds its mean by 14. Test all signed multiples from 1 through 10 of the first coordinate, using the weights in (3), $\Delta=p^{-0.4}$ and the normalized smooth bump proportional to $\exp(-1/(1-x^2))$ on $|x|<1$.

| Prime | Residues in both intervals | Recovered difference | Absolute error |
|---:|---:|---:|---:|
| 10,007 | 1,005 | 14.0370921 | 0.0370921 |
| 1,000,037 | 15,924 | 14.0008914 | 0.0008914 |
| 10,000,019 | 63,396 | 14.0001411 | 0.0001411 |

At the first prime, keeping only ordinary integer multiples misses about $7.71\cdot10^{-6}$ in the comparison with the direct finite sum. The program therefore includes higher frequencies reducing to the same modular residues in an independent Fourier calculation. That calculation agrees with the direct sums to within $10^{-9}$ at all three primes. These are numerical checks on a known nonzero discrepancy. They give no evidence that (9) vanishes for the actual arithmetic family.

**Independent section check.** For (8) use $r=5$, $L=(1,2,3)$, $K=2$, $N=4.5$ and a shifted Gaussian $f(x)=\exp(-\pi|x-\mu|^2)$ with $\mu=(0.15,-0.21,0.33)$. The Gaussian has rapid decay and section integral $\exp(-\pi(s-\nu\cdot\mu)^2)$. On parity residues $(a_1,a_2,a_3)$ the mark is $1+2a_1+a_2+3a_3+4a_1a_2a_3$. The truncated direct sum minus its continuous prediction and the sum over 616 nonzero frequencies of length at most 9 both give $0.418269224$. The program checks their difference is below $10^{-10}$.
