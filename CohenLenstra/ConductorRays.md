# Removing the large square tests from the order-three count

I subsequently [replaced the remaining unbounded comparison by bounded tests at fixed congruence levels](CompactLattices.md#what-would-finish-this-moment).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For primes above the cutoff, only the determinant needs to be factored.** At a prime dividing the determinant once, sum the indicators of a few lines, including their origins with multiplicity. At a prime outside the determinant do nothing. Keep the full local test at the small primes and at the prime squares dividing the determinant.

I get a bound for the extra mass and evaluate the continuous main term for this version **at full determinant support**. What remains is one [lattice discrepancy](#the-remaining-discrepancy) at that support. There is no sum over outside primes in it. I have not proved the needed cancellation.

I use [Carlo Pagano, Part II, Theorem 1.1, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), specifically the linear upper bound for the sum of squared 3-torsion sizes. I also use my [radial count](RadialIdeals.md) and [primary sum estimates](CentralProducts.md). The ideal theory and analytic arguments here are written proofs awaiting independent review. [Nine Lean results](ConductorRays.lean) check the local algebra and exponent inequalities. They do not verify the asymptotic or the [full Sylow law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

## What the new test counts

Use the [seven-integer formulas](RankTwoReconstruction.md#the-integer-test), with $b_0=(v,a,b,c)$, $n=(x,y,z)$, $m=abc-v^3$, $q=(a,b,c)$, $Y_i=A_i/m$, $D=F/m^4<0$. Write $d=-D$. The dyadic window is $X\le d<2X$, $B=X^{1/4}$, $N=B^2$. The primary and auxiliary coordinates have size $O_L(B)$ and $O_L(N)$ respectively. Keep the real conditions of [the radial count](RadialIdeals.md#only-a-signed-radial-remainder-is-needed), including the first-pair cubic exclusion, and the same cuts on $Y_i$, $|m|$ and
$$
d^\sharp=[m]_Z\prod_{p>Z}p^{\max(\nu_p(m)-1,0)}\le B^h .
$$
Here $[m]_Z$ is the part of $|m|$ supported on primes up to $Z$. The weights are $\prod_i G_L(2Y_i/\sqrt d)$, each factor between zero and one. For the conductor bound any $Z\ge3$ works. For the continuous main term use the [fixed parameters](RadialIdeals.md#real-and-determinant-cuts) including $Z=(\log B)^A$. Always fix $L$ first.

At a prime $p$ write $e=\nu_p(m)$ and let $W_p$ be $p^{2e}$ times the [local core indicator](LongProductsResidues.md#separate-the-local-weight), with the original fundamental discriminant rule at 2. Replace it by $W_p^*$ as follows.

| Condition | New factor |
|---|---|
| $p\le Z$ or $e\ge2$ | $W_p$ |
| $p>Z,\ e=0$ | $1$ |
| $p>Z,\ e=1$ | $p^2$ times the number of allowed lines containing $n\bmod p$ |

For $e=1$ and $p\nmid v$, the lines are spanned by $(1,l,v/(al))$ with $al^3=b$ in $\mathbb F_p$. For $e=1$ and $p\mid v$, permute indices so $p\mid a$ and use $(0,1,l)$ with $bl^3=c$. Sum over all roots. An empty list contributes zero, also at the origin. Each nonzero accepted vector lies on exactly one line.

Let $R_L^*$ be the sum of the real weights times $m^{-2}\prod_p W_p^*$ with the cuts above. Let $R_L$ use the original full core at all primes. I claim that for $0<\epsilon<2/3$,
$$
\boxed{0\le R_L^*(X)-R_L(X)\ll_{L,\epsilon} X Z^{-2/3+\epsilon}.}
\tag{1}
$$
The proof works also with arbitrary further common restrictions on the integer tuples and weights bounded between zero and one. It counts all extraneous tuples before the cubic exclusion if needed.

## Local proof

### Integrality on the lines

At $p\nmid m$ the denominators are units. Suppose $p>Z$ and $p\parallel m$. At the origin $A_i$ and $F$ vanish to orders at least two and six respectively by homogeneity. Thus $Y_i,D$ are integral there, but $p^2\mid D$.

If $p\nmid v$, simultaneous vanishing of the three $A_i\bmod p$ away from the origin gives exactly the stated lines, with all coordinates units. On them $Y_i$ are integral. The [trace row](RankTwoReconstruction.md#reconstruct-the-generators)
$$
n_i q_i u=v^2Y_i^2-n_i^2Y_i-q_i^2Y_jY_k
$$
gives $p$-integral $u$. Then $v^2D=u^2-4Y_2Y_3Y_4$ gives $p$-integral $D$.

If $p\mid v$, exactly one of $a,b,c$ has valuation one and the others are units. Write $a=pA_0$, $v=pV$. Reduction gives $F\equiv (bc x^3)^2\bmod p$, so integrality forces $x=pX_0$. Then all $A_i$ vanish modulo $p$, and
$$
F\equiv p^2 A_0^2(cy^3-bz^3)^2\pmod{p^4}.
\tag{2}
$$
For the [Lean identities shared_lift and shared_square](ConductorRays.lean) use
$$
P=A_0(cy^3+bz^3),\quad J=bcX_0^3,\quad
K=A_0bc,\quad U=A_0 y^3 z^3,\quad H=X_0^3(cy^3+bz^3),\quad n'=X_0 yz .
$$
Indeed the two polynomials $S,T$ in $F$ become $pP+p^3J,\ pU+p^3H$, and $xyz=pn'$. Thus the lines suffice, and away from the origin they are necessary. There $y,z$ are units, and $Y_2=(A_0 yz-p^2 V X_0^2)/(A_0bc-p^2V^3)$ is a unit.

We now have integral $Y_i,D$. The test at 2 ensures $D$ is a quadratic discriminant. Write
$$
D=f^2D_0,\quad D_0\ \text{fundamental},\qquad
\alpha_i=(w_i+f q_i\sqrt{D_0})/2,\quad
\beta=(u+f v\sqrt{D_0})/2 .
$$
Thus $f$ is the conductor, the index of the quadratic order in the maximal order. All primes of $f$ exceed $Z$ and have $e\le1$. The [generator identities](RankTwoReconstruction.md#reconstruct-the-generators) give integral traces by taking rational square roots of integers, and the elements are integral by trace and norm. They satisfy
$$
N(\alpha_i)=Y_i^3,\qquad N(\beta)=Y_2Y_3Y_4,\qquad
\prod_i\alpha_i=\beta^3,\qquad 2Y_i n_i=v w_i-u q_i .
\tag{3}
$$
These identities do not need maximality of the order of discriminant $D$.

### At primes away from the conductor

At a relaxed prime $p\nmid f$ I claim that all original row tests hold. Suppose $p\mid Y_i$. If $p\mid D$, the norm identity forces $p\mid q_i$. Otherwise $w_i^2=Dq_i^2+4Y_i^3$ would have valuation one. If $p\mid v$, either $e=0$ and every $q_i$ is a unit, or $e=1$ and the only nonunit $q_i$ has unit $Y_i$ by (2). The origin is impossible since $p^2\nmid D$. Thus when $p\mid v$, every row of nonunit norm has unit $q_i$ and $p\nmid D$.

For $p\nmid v$, $\beta$ is primitive at $p$ in the maximal order, since $p\nmid fv$. If $p\mid D$, this ramified prime divides $N(\beta)$ at most once. Two factors of the ramified prime ideal would make $\beta$ divisible by the rational integer $p$. Thus $\nu_p(Y_i)=1$ in that case. If $p\nmid D$ and $p\mid q_i$, the norm equation gives $p\mid w_i$ and $p\mid\alpha_i$. Then $p\mid\beta^3$ by (3), so $p\mid\beta$ since the prime is unramified. This contradicts primitivity.

It follows that at $f=1$ the new and old sums agree term by term, with multiplicity one on accepted tuples. For $f>1$ any multiplicity above one comes from origins at primes of $f$ and is at most $3^{\omega(f)}$. Here $\omega$ counts distinct primes.

## Counting the extra tuples at a fixed conductor

Work throughout in the **maximal** order $\mathcal O$ of discriminant $D_0$. Let $T_0=|\mathrm{Cl}(D_0)[3]|$ and let $k_3(f)=\prod_{p^s\parallel f}p^{\lfloor s/3\rfloor}$. I will show that for fixed $D_0,f$ the number of extra tuples, including line multiplicity, is at most
$$
\boxed{\displaystyle O_{L,\epsilon}\big(f^\epsilon\, k_3(f)^3\, T_0^2\big).}
\tag{4}
$$
In particular, at squarefree $f$ the loss beyond the two class choices is only $O_{L,\epsilon}(f^\epsilon)$.

### Separate the primitive ideals

Write
$$
(\alpha_i)=\mathfrak b_i J_i^3,\qquad
N(\mathfrak b_i)=K_i^3,\qquad N(J_i)=Y_i/K_i .
\tag{5}
$$
The $J_i$ will be primitive integral ideals and the $\mathfrak b_i$ will be supported above $f$. Away from $f$, the full core now holds. The [prime factor argument](RankTwoReconstruction.md#reconstruct-the-primitive-ideals) gives (5) there with $\mathfrak b_i$ trivial locally. In detail, at an unramified prime dividing $Y_i$, the unit coefficient $f q_i$ prevents a rational prime factor of $\alpha_i$, so the prime splits and all $3\nu_p(Y_i)$ factors are on one side. At a ramified prime dividing $Y_i$, the valuation of $Y_i$ is one and the ramified prime ideal occurs three times. The original rule at 2 applies unchanged since $f$ is odd.

Fix $p^s\parallel f$ and one row. Write $c_i$ for the largest integer with $\alpha_i\in p^{c_i}\mathcal O$. Since $p>3$ it equals $\nu_p(\gcd(w_i,f q_i))$. Then
$$
0\le c_i\le 3s+1 .
\tag{6}
$$
Indeed if $p\mid v$, the coefficients $q_i$ have valuations at most one since $e\le1$. If $p\nmid v$, the rational content exponent of $\beta$ is at most $s$. For any element of content exponent $j$, the minimum of its prime-ideal valuations normalized by the ramification indices is less than or equal to $j+1/2$. Cubing therefore gives content exponent at most $3j+1$. Now use $(\alpha_i)\mid(\beta)^3$ from (3).

At a split prime let the exponents of $(\alpha_i)$ be $a'\le b'$ in increasing order. Then $c_i=a'$ and $a'+b'$ is divisible by three. Leave $a'$ and $a'+((b'-a')\bmod3)$ in $\mathfrak b_i$. Put the remaining multiple of three on the larger side into $J_i^3$. At a nonsplit prime leave the entire local ideal in $\mathfrak b_i$. At an inert prime its sole exponent is $c_i$, and at a ramified prime it is at most $2c_i+1$. This proves (5) and primitivity. With $k_{ip}=\nu_p(K_i)$, in every case
$$
2c_i\le3k_{ip}\le2c_i+2 .
\tag{7}
$$
There are only $O(s+1)$ possible local $\mathfrak b_i$, including the choice of side. Thus the number of triples of these factors is $O_\epsilon(f^\epsilon)$ by the divisor bound. No bound on the larger split exponent of $(\alpha_i)$ was assumed.

For fixed $\mathfrak b_i$, each class $[J_i]$ is a cube root of $[\mathfrak b_i]^{-1}$ and has at most $T_0$ choices. Also $\prod_i\mathfrak b_i$ must be a cube ideal $\mathfrak a^3$ by (3) and (5). Then $\mathfrak a\prod_i J_i=(\beta)$ by unique factorization of ideals. The first two class choices determine the third. This accounts for $T_0^2$ in (4).

### The missing saving comes from directions

Fix one row, its $\mathfrak b_i$, and its class $[J_i]$. Choose a fixed integral ideal $A'$ in the inverse class and write $J_i=(\xi)(A')^{-1}$ with $\xi\in A'$. We can take $A'$ coprime to $f$. Indeed, in an integral ideal of class $[J_i]$, choose an element outside the product of that ideal with each prime ideal over $f$, simultaneously by the Chinese remainder theorem. Divide its principal ideal by the chosen ideal.

Fix a generator $\eta$ of the fractional ideal $\mathfrak b_i(A')^{-3}$, which is principal by the class condition. Then $\alpha_i=\epsilon_0\eta\xi^3$ with $\epsilon_0$ a unit. Fix this unit, allowing at most six choices, including $D_0=-3,-4$.

At $p^s\parallel f$ with $c_i<s$, the element $\alpha_i/p^{c_i}$ is a unit congruent to a scalar modulo $p^{s-c_i}\mathcal O$. This follows from its two coordinates since $p>3$. In particular both its prime-ideal valuations at a split prime are zero. By the construction of (5), $J_i$ is coprime to $p$ and $\xi$ is a local unit. Compare any two solutions with the same unit $\epsilon_0$ by fixing one, $\xi_*$, and writing $\lambda=\xi/\xi_*$ locally. The cube of $\lambda$ is scalar modulo $p^{s-c_i}$.

For any $j\ge1$ the units $\lambda=x+y\sqrt{D_0}$ whose cubes are scalar modulo $p^j$ occupy at most **three** directions modulo $p^j$, where a direction allows multiplication by any scalar unit. The imaginary coefficient gives
$$
y(3x^2+D_0y^2)=0\bmod p^j.
$$
If $p\mid y$, then $x$ and the other factor are units, so $y=0\bmod p^j$. Otherwise $3(x/y)^2+D_0=0\bmod p^j$. A root with $p\mid D_0$ would make the norm a nonunit. All other roots are simple modulo $p$ and there are at most two. Within each residue class uniqueness follows by factoring the difference of squares, as in [slope_unique](ConductorRays.lean).

Multiplication by $\xi_*$ preserves the direction count. Since $A'$ is coprime to $f$, the same property holds in integral basis coordinates of $A'$. Put
$$
M_i=\prod_{p^s\parallel f}p^{\max(s-c_i,0)} .
$$
Here $c_i$ denotes the local exponent at each prime. There are at most $3^{\omega(f)}$ simultaneous direction choices. Within one choice the determinant of two vectors in basis coordinates is divisible by $M_i$.

Scale $A'$ in the complex plane to covolume one. Its original covolume is $N(A')\sqrt{|D_0|}/2$. Now
$$
\|\xi\|_{\rm scaled}^2=\frac{2N(J_i)}{\sqrt{|D_0|}}
=\frac{2Y_i}{\sqrt{|D|}}\frac{f}{K_i}\le L f/K_i.
$$
Every vector is primitive in $A'$, since $J_i$ is primitive. Distinct rays modulo sign have nonzero determinant and consequently angular separation at least $M_i K_i/(Lf)$ whenever two occur. There are $O_L(1+f/(M_i K_i))$ vectors per direction choice. This includes the possibility of a single very short ray. By (7) and [local_loss](ConductorRays.lean),
$$
s\le k_{ip}+\max(s-c_i,0)+\lfloor s/3\rfloor,\qquad
f/(M_iK_i)\le k_3(f).
$$
So each row costs $O_{L,\epsilon}(f^\epsilon k_3(f))$. The three generators leave at most three possible $\beta$ by (3). Together they recover the seven integers by the coefficients and the last identity in (3). Combining the counts, absorbing the line multiplicity and taking smaller intermediate exponents proves (4).

### Sum over conductors

Every extra tuple has $f>Z$. For fixed $f$, sum (4) over negative fundamental $D_0$ of absolute value below $2X/f^2$. By [Pagano, Part II, Theorem 1.1](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), the sum of $T_0^2$ on this range is $O(X/f^2)$. This uses only the upper bound.

Write $f=l^3 u$ with $l=k_3(f)$ and $u$ cube-free. Dropping cube-freeness in the upper bound gives
$$
\sum_{f>Z}\frac{k_3(f)^3 f^\epsilon}{f^2}
\le\sum_{l^3u>Z} l^{-3+3\epsilon}u^{-2+\epsilon}
\ll_\epsilon Z^{-2/3+\epsilon}.
$$
For $l\le Z^{1/3}$ sum over $u>Z/l^3$ first. Each such $l$ costs $O_\epsilon(Z^{-1+\epsilon})$. For larger $l$ use the convergent sum over $u$ and sum the tail in $l$. This proves (1).

## The continuous main term at full support

This step concerns the **local means**, not yet the integer discrepancy. Let $\Psi(b_0/B,n/N)$ be $B^6/m^2$ times the real indicator and the three radial weights. Put $\Phi(b_0/B)=\int_{\mathbb R^3}\Psi(b_0/B,t)\,dt$. Exclude $vabc m=0$ on the primary grid and keep $v>0$ and the same box. Write
$$
C_p(b_0)=\mathbb E_{n\in\mathbb Z_p^3}W_p^*(b_0,n),\qquad
V_L=\sum_{b_0:\ d^\sharp\le B^h}\Phi(b_0/B)\prod_p C_p(b_0).
$$
These means hold the four primary coordinates fixed. A full line has density $p^{-2}$, so at a large simple determinant prime $C_p$ is exactly the number of lines. At a large prime outside the determinant it is one.

Put $\ell=\log B$, $C_0=3^{1000}$, $A=10(C_0+1)$, $Z=\ell^A$ and $\lambda_L=(3/\pi)\int_0^L G(t)\,dt$. I obtain
$$
\boxed{\displaystyle V_L=\frac{12}{\pi^2}\lambda_L^3 X+O_L(X\ell^{-1/12}).}
\tag{8}
$$
Here and below the fixed parameters of the earlier estimates are understood. I give the details to distinguish taking a full product of local means from extrapolating a lattice estimate beyond its cutoff.

### Remove rare primary factors from the means

Let $d_s=[m]_Z$, $S(b_0)=\prod_{p\le Z} C_p(b_0)$. At a prime $p>Z$ put
$$
\Delta_p(b_0)=\mathbf1_{p\mid m,\ p\nmid v}\big(\#\{l\bmod p:al^3=b\}-1\big),
\qquad \Delta_g=\prod_{p\mid g}\Delta_p .
$$
Use the following replacement:
$$
V_L=\sum_{b_0:\ d_s\le B^h}\Phi(b_0/B)S(b_0)
         \prod_{p>Z}(1+\Delta_p(b_0))+O_L(X\ell^{-1}).
\tag{9}
$$
The two expressions agree away from tuples with a prime $p>Z$ satisfying $p^2\mid m$ or $p\mid\gcd(m,v)$. Here is an absolute estimate on this exceptional set for **both** expressions.

Use [the short-divisor bound and complete-period comparison](CentralProducts.md#weight-bounds-on-the-primary-grid). The real weight is nonnegative, has bounded integral, and has line variation $O_L(B^{2h})$ by the [radial superlevel argument](RadialIdeals.md#only-a-signed-radial-remainder-is-needed). Therefore a nonnegative mask of period at most $B^{1/10}$ has weighted sum at most $O_L(X)$ times its complete mean. The factor $3^{\omega(|m|)}$ majorizes all line counts combined, or the absolute sum of the $\Delta_g$. Bound it by a constant times
$$
\sum_{r\mid m,\ r\le B^{1/100},\ r\ {\rm squarefree}} C_0^{\omega(r)} .
$$
At primes outside a mask's period the cost of summing $r$ in the complete means is $O(\ell^{C_0})$ since $\Pr(p\mid m)=1/p$. At primes inside it allow a factor $1+C_0$ per prime.

For the left side of (9) keep only the positive valuations at small primes and the valuations $j\ge2$ at large primes in each mask. At unmarked small primes the actual valuation-zero factor is at most one. Put $E=\prod_{p>Z,\ p^j\parallel m,\ j\ge2}p^{j-1}$. The masks are indexed by $d_s E\le B^h$, with period dividing $d_s^8 E^{12}$. Their local means are
$$
a_{p,j}=\mathbb E_{b_0,n}\mathbf1_{\nu_p(m)=j}W_p .
$$
The [small-prime estimates](DeterminantSieve.md#local-estimates-used-in-the-proof) give $\sum_{j\ge1}a_{p,j}\ll 1/p$. The [higher-power estimate](LongProductsResidues.md#the-shared-prime-and-higher-determinant-powers) gives $\sum_{j\ge2}a_{p,j}\ll p^{-2}$. After the factors $1+C_0$, the sum of mask means at small primes costs $\ell^{o(1)}$, and requiring any large higher power costs $O(1/Z)$. Including the short divisors, the latter terms cost $O_L(X\ell^{C_0-A+o(1)})$.

For the remaining masks only $d_s$ is needed. This also applies to the right side of (9). Impose one exceptional prime through $B^{1/100}$ directly. The period still fits, since $d_s^8p^2r\le B^{8h+3/100}$. Its extra mean is $O(p^{-2})$ by the [local calculation](LongProductsResidues.md#the-shared-prime-and-higher-determinant-powers). Summing gives the same error. For larger exceptional primes there are $O_L(B^{4-1/100+o(1)})$ tuples. For squares fix $v$ and sum the nonzero multiples of $p^2$ for $m$ in the box, then count factorizations of $m+v^3\ne0$. For a shared prime count multiples of $p$ in $v$ and one of $a,b,c$. On these remaining terms $S\le B^{2h}$, $\Phi\ll_L B^{2h}$, and the divisor factor costs $B^{o(1)}$. This proves (9).

### Expand the primary character product

The product in (9) expands into $\Delta_g$ over all squarefree $g$ supported above $Z$, including $\Delta_1=1$. On the primary grid only $g\mid m$ occurs. There is no restriction to $g\le B^{3-\varepsilon}$.

For clarity, use the [small-prime expansion](LongProducts.md#step-3-average-the-auxiliary-triple-for-the-remaining-terms) with no extra error primes. Prescribe the positive small valuations through $d_s\le B^h$ and expand failures of valuation-zero success at the other small primes through order $k-1$ where $k=\lfloor\tau\log B/\log Z\rfloor$. The order-$k$ positive majorant has sum of complete means $B^{-\tau/A+o(1)}$ and period at most $B^{8h+4\tau}$. On $m\ne0$, $\sum_g|\Delta_g|\le B^{o(1)}$, and $\Phi\ll_L B^{2h}$. This justifies the truncation with a power saving even for the entire product. The sum of absolute complete means of the retained masks is $B^{o(1)}$.

* For $g=1$ use the complete-period comparison with error $O_L(XB^{2h+8h+4\tau-1+o(1)})$, then restore the small-prime product in the means. The discarded $d_s>B^h$ costs a power saving by the [positive valuation tail](LongProducts.md#step-5-recover-the-main-term-with-a-power-saving). This leaves $X\int\Phi\prod_{p\le Z}(1-p^{-2})^4$. The [real volume](RankTwoMass.md#the-real-place) with the [new radial integrals](RadialIdeals.md#only-a-signed-radial-remainder-is-needed) is $\pi^6\lambda_L^3/108$ up to a power saving. Completing the prime product costs $O_L(X/Z)$ and gives the main term of (8).
* For $1<g\le Q=B^{2-\eta}$ the [primary Fourier estimate](LongProducts.md#step-4-the-cubic-term-cancels) applies directly to these masks, of period at most $B^{13\tau}$ and coprime to $g$. With $\eta=10000\tau$ and smoothing exponent $100\tau$ the summed Fourier bound is $O_L(X B^{-\eta+226\tau+o(1)})$. The accompanying smoothing error saves a power too.
* For $g>Q$ this is the no-extra-error-prime case of the [central estimate](CentralProducts.md#the-two-outer-ranges). Take the upper endpoint $C_L B^3$ containing every possible $|m|$. The [upper interval bound](CentralProductsUniform.md#uniform-bounds-on-the-two-sides-of-the-central-interval) allows any such endpoint. The central interval is unchanged and uses the actual $d_s$ via the [complementary divisor argument](CentralProducts.md#the-central-interval-and-the-actual-complementary-divisor). Its inputs on $\Phi$ are the line variation and integral bounds above, together with mass $O_L(u^{1/9})$ on $|m|/B^3\le u$ from the [real determinant estimate](RankTwoMass.md#a-uniform-bound-near-the-determinant-zero-set). Thus the entire signed sum in this range costs $O_L(X\ell^{-1/12})$.

This proves (8) using the cited written estimates. No bound on the integer auxiliary lattice at full support was used to evaluate $V_L$.

## The remaining discrepancy

For each primary tuple choose a line at **every** simple determinant prime above $Z$. Call the choice $\mathcal L$, put $r=\prod_{p>Z,\ p\parallel m}p$, and let $\Lambda_{\mathcal L}$ be the simultaneous inverse image of these lines in $\mathbb Z^3$. This lattice has index $r^2$. With $P_{b_0}(n)=\prod_{p\le Z\ {\rm or}\ p^2\mid m} W_p(b_0,n)$ let $\overline P_{b_0}$ be its complete mean in $n$. At fixed $m\ne0$ this is a periodic weight with period coprime to $r$. Define
$$
\mathcal D_L(X)=
\sum_{b_0:\ d^\sharp\le B^h}\ \sum_{\mathcal L}
\left[
\frac{r^2}{N^3}\sum_{n\in\Lambda_{\mathcal L}}
  \Psi(b_0/B,n/N)P_{b_0}(n)
-\Phi(b_0/B)\overline P_{b_0}
\right] .
\tag{10}
$$
An empty **set of primes** gives one choice and the unrestricted lattice. An empty **list of lines** at a required prime gives no choice. By construction (10) is exactly $R_L^*-V_L$. Equations (1) and (8) imply
$$
R_L(X)=\frac{12}{\pi^2}\lambda_L^3 X+\mathcal D_L(X)+O_L(X\ell^{-1/12}).
$$
In particular [the radial remainder](RadialIdeals.md#only-a-signed-radial-remainder-is-needed) and (10) differ by $o_L(X)$ at fixed $L$. The [plane comparison and first-moment calculation](RadialIdeals.md#compare-the-new-count-with-the-planes) show that the predicted second moment 6 is equivalent to
$$
\boxed{\displaystyle\lim_{L\to\infty}\limsup_{X\to\infty}
  \frac{|\mathcal D_L(X)|}{X}=0 .}
\tag{11}
$$

The difficulty in (10) is concrete. At $r$ comparable with $B^3$, the lattice index $r^2$ is comparable with the box volume $N^3$. Individual lattices can have only a few points in the box. The earlier [short-frequency estimate](CubicDescent.md#application-and-remaining-sum) does not give the required cancellation at this scale. Even a proof of (11) would settle only one moment at one prime.

## The local cutoff can be fixed first

There is a useful distinction between the cutoff in the **tests** and the parameter in the **size cut**. Keep $d^\sharp$ defined using $Z=\ell^A$ throughout. Choose any $3\le H_0\le Z$ and use the relaxed tests above $H_0$ instead of above $Z$. In (10) now include every $p>H_0$ with $p\parallel m$ in $r$ and its line list. Use only $p\le H_0$ or $p^2\mid m$ in $P_{b_0}$. Denote this discrepancy by $\mathcal D_{L,H_0}$.

In particular, **only finitely many fixed primes outside the determinant need any tests**, independently of $X$ at fixed $H_0$. The modulus of the remaining periodic weight can still grow at primes dividing the determinant to higher powers. In this version
$$
B^{3-3h}\le r\ll_L B^3 .
$$
Indeed $|m|/r\le (d^\sharp)^2$, since $p^j\le p^{2(j-1)}$ for $j\ge2$, and $|m|\ge B^{3-h}$.

I get the comparison, uniformly for $3\le H_0\le Z$,
$$
R_L(X)=\frac{12}{\pi^2}\lambda_L^3 X+\mathcal D_{L,H_0}(X)
+O_{L,\epsilon}\big(X(\ell^{-1/12}+H_0^{-2/3+\epsilon})\big).
\tag{12}
$$
First apply (1) with $H_0$ as the test cutoff, imposing the unchanged size cuts on both counts. It remains to check the change in (8). **Still expand the primary character product only above $Z$.** Group the means for $H_0<p\le Z$ with the other small-prime masks. The following facts verify every changed input.

* For $e=0$ the new factor is one. The mask for valuation-zero success is just $\mathbf1_{p\nmid m}$ and its failure has mean $1/p$. For $e=1$ the conditional mean in $n$ is a line count at most three. Its mask, including the prescribed valuation, has period dividing $p^2$ and complete mean $O(1/p)$. Higher valuations keep their original weights. This gives the same period, positive tail, mask mean and order-$k$ truncation bounds. In particular the product of the line-count bounds at marked small primes is at most $d_s^2$.
* At $e=1$ the line count averages to one over the primary residues conditioned on this valuation. For $p\nmid v$ one may choose any nonzero $v,a,b$ modulo $p$, then $c=v^3/(ab)$. The fraction of lifts excluding $p^2\mid m$ is $1-1/p$ independently of these choices. The unit $b/a$ is uniform. For $p\mid v$ fix the position of the unique coefficient with valuation one. The other two unit residues are free, so their ratio is uniform too. On the units the mean number of cube roots is one by counting preimages. Thus the new complete local mean is
$$
1-\Pr(p^2\mid m)+\sum_{j\ge2}a_{p,j}=1+O(p^{-2}).
$$
The ratio to $(1-p^{-2})^4$ is $1+O(p^{-2})$. Their product over the changed primes differs from one by $O(1/H_0)$.
* In (9) the exceptional primes still exceed $Z$. The small-prime masks obey the bounds just checked. The central complementary divisor still uses the exact $d_s$ since the valuation-zero conditions detect precisely the missing factors of $m$ even at the changed primes. Its positive mask now contains the changed line counts at the marked primes of exponent one. Its period still divides $d_s^8$ and the sum of its means is at most $(\log Z)^{O(1)}$. No prime in this mask occurs in the outer character product.

This proves (12). Equivalently, one can target
$$
\lim_{L\to\infty}\limsup_{H_0\to\infty}\limsup_{X\to\infty}
\frac{|\mathcal D_{L,H_0}(X)|}{X}=0 .
$$
One must allow the cutoff to grow **after** the inner limit. The extra mass in (1) need not vanish for a fixed small cutoff.

## Examples and reproducible checks

For $(v,a,b,c,x,y,z)=(1,1,1,2,8,9,11)$, $m=1$, $D=-931=7^2(-19)$. At $Z=3$ this passes the relaxed local tests. The original test rejects it. The three content exponents at 7 are $1,1,0$ and the corresponding $k_{ip}$ are $1,1,0$. In this case no row loses a factor of 7.

Start instead with [the example of discriminant $-45131$](RankTwoReconstruction.md#worked-example) and multiply its three auxiliary coordinates by 181. Then $m=-181$, $f=181^3$, and the auxiliary triple lies at the origin modulo 181. It is counted three times. Each row has $s=3,c_i=3,k_{ip}=2$. The bound $s\le k_{ip}+\max(s-c_i,0)+\lfloor s/3\rfloor$ is sharp here.

Run **python -I -B check-conductor-rays.py**. The [program](check-conductor-rays.py) uses integer arithmetic and no external packages. The [recorded output](ConductorRaysCheck.json) includes the scaled examples.

* For $1\le v,a,b,|c|\le4$ and $1\le x,|y|,|z|\le13$ it scans 4,499,456 tuples with $Z=3$. The comparison uses $4<d\le2{,}000{,}000$, $Y_i>1$, $2Y_i/\sqrt d\le3$, integrality and the first-pair cubic exclusion. It omits the asymptotic size cuts. Among 7,092 tuples reaching this stage, 732 had fundamental discriminant. The tests agreed on all 732, accepting 558 and rejecting 174. The relaxed test admitted 620 additional tuples, all with nontrivial conductor.
* It checks the line and integrality criteria on 927,632 lifted residue triples at $5,7,11,13$, half in each chart. These use specified primary and auxiliary lifts, with all residue triples for each chosen primary. The 240 origins with no allowed line are integral but have a square discriminant factor. The relaxed line sum correctly gives them zero weight.
* It checks 568,942 local units across 53 quadratic algebras modulo prime powers. Of 7,950 units cubing to scalars, all lie on the predicted directions. It also checks 3,165 split pairs and 9,880 exponent inequalities.

These finite checks do not measure the limiting discrepancy. [Lean file](ConductorRays.lean) · [Unposted Activity draft](ConductorRaysActivity.txt)
