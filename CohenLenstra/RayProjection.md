# Primitive directions and changes of scale in the signed count

I next found [a different count using one shortest vector per cyclic subgroup](OneVector.md). It leaves a counting limit in place of the signed comparison below.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I can sum over primitive vectors of the actual frequency lattices and remove all their multiples by a finite change to each local factor and a single integral.** On the integration line the contribution of a centered smooth shell at radius $2^\ell$ is $O(2^{-|\ell|/4})$, uniformly in the height at fixed cutoffs. The subtraction inside each shell matters. The individual summands on large shells need not have a small absolute sum.

**A local obstruction survives.** For period 12, the two centered local factors have a product whose sums over primitive cubic quotient classes are nonzero in at least one class for **539,136 of 559,872** coefficient choices. This holds throughout the open strip used below. The arithmetic calculation counts residue classes. It gives no estimate of how frequently a particular direction occurs with its real weight.

[Example at determinant 47](#an-example-at-determinant-47) · [Five Lean proofs](RayProjection.lean) · [Exact tests](RayProjectionCheck.json) · [Activity text](RayProjectionActivity.txt)

This is a written argument for review. It uses the [two short-vector estimates](TightLattice.md#two-bounds-on-the-same-family), which rely on Carlo Pagano, Part II, with Cogentic and Aletheia 2, [Theorem 1.1 and Corollary 1.2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=2). Lean checks the six-scale identity and local algebra. The analytic estimates are separate. I have not proved the signed limit for the second moment at 3 or the [full odd-prime distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

## The count and its primitive directions

Fix the cutoffs in [the shorter period sum (6)](ShortPeriods.md#the-new-period). Write $X=B^4$, $Q=(v,a,b,c)$ and $m=abc-v^3$. Expand the product of line counts. One pattern now specifies $Q$, the term $d$ of that expansion and one actual allowed line at each prime of $r$. Keep the regularity, size and arithmetic cuts from that sum. In particular $r\asymp B^3$ is squarefree, $|m|/r$ and the period $K$ are bounded, and $\gcd(K,r)=1$. The bounded number of choices of $d$ for each $Q$ only changes implicit constants.

Write $\Lambda$ for the lattice of integer triples on the specified lines. The lattice of integer frequencies is $L=r\Lambda^*$. Put
$$
 \Gamma=B^{-2}\Lambda,\qquad \Delta=\det\Gamma=r^2/B^6,\qquad
 z(w)=B^2 w/(Kr),\qquad z(L)=\Gamma^*/K .
$$
A star denotes the dual for the usual dot product. Thus the density of $z(L)$ is $\rho=K^3\Delta$. Since $r\mathbb Z^3\subset L$ and $r$ is invertible modulo $K$, reduction identifies $L/KL$ with all triples modulo $K$. Every residue has the same lattice density.

For this pattern let $M(w)$ be the product of normalized local transforms in (6) **apart from** the line counts. Each local factor $V_p$ has period $p^{e_p}\parallel K$ and is invariant under multiplying the whole triple by any scalar unit there. The exponent $e_p$ here refers to the period. Let $F=\widehat f_{Q/B}$ with the negative exponential convention. It varies by pattern but is uniformly Schwartz, meaning all derivatives decay faster than any power with uniform constants. This follows from [the smooth compact support and uniform derivative bounds](HesseFrequencies.md#a-smooth-version-of-the-plane-count). Since $f_{Q/B}(0)=0$,
$$
 \int_{\mathbb R^3} F(x)\,dx=0.
$$
The signed sum is
$$
 E^*=B^{-4}\sum_{\rm patterns}\frac{\mu(d)}{\Delta}
      \sum_{0\ne w\in L} M(w) F(z(w)).
 \tag{1}
$$

**Primitive in $L$** means indivisible by every integer greater than one within that lattice. It can differ from primitive in $\mathbb Z^3$. For a primitive integer direction $u$ and combined line generator $(1,l,t)$, its first positive multiple in $L$ is
$$
 w_0=\frac{r}{\gcd(r,u_1+l u_2+t u_3)}\,u .
$$
See [the missing factor](PlaneContent.md#the-missing-factor). All points on this ray are $n w_0$ with $n\ge1$. The leading multiplier divides $r$ and hence is coprime to $K$. In particular the local transforms take the same values at $w_0$ and $u$. Count both signs by taking both oriented directions.

## Two estimates uniform in the radius

Let $N(G,t)$ count nonzero lattice vectors of maximum norm at most $t$. **Omit a pattern** if
$$
 N(\Gamma,B^{-1/60})>0\quad\text{or}\quad N(\Gamma^*,B^{-1/30})>0 .
$$
By [the short-vector bounds (1)](TightLattice.md#two-bounds-on-the-same-family) these patterns number $O(B^{4-1/20})$. The [small-set estimate (9)](TightLattice.md#small-sets-of-patterns-and-common-divisors) bounds their total absolute contribution to (1) by $O(B^{-1/60})$. I make this deletion only once, independently of the scale to be integrated.

For the remaining patterns write $\langle X\rangle=B^{-4}\sum X$. The number of patterns is $O(B^4)$. For every $t>0$ we now have
$$
 \langle N(\Gamma,t)\rangle\ll t^3,\qquad
 \langle N(\Gamma^*,t)\rangle\ll t^{3/2}+t^3 .
 \tag{2}
$$
Below each respective cutoff the count vanishes. From that cutoff through one the corresponding power absorbs the old $B^{-1/20}$ error. Above one cover by unit cubes and take differences with a point in each occupied cube. Euclidean balls satisfy the same upper bounds.

Let $A$ be any uniformly bounded mark, meaning a function on triples modulo $K$, and $\phi$ a uniformly Schwartz test. Both may vary by pattern. Let $\bar A$ be its mean over all triples. At radius $R>0$ define the centered count
$$
 D(A,\phi;R)=\sum_{0\ne w\in L} A(w)\phi(z(w)/R)
      -\rho R^3\bar A\int\phi .
$$
Put $\bar A_{\rm pr}$ equal to its mean on triples $w\bmod K$ with $\gcd(K,w_1,w_2,w_3)=1$. Define
$$
 P(A,\phi;R)=\sum_{w\ {\rm primitive\ in}\ L} A(w)\phi(z(w)/R)
      -\rho R^3\frac{\bar A_{\rm pr}}{\zeta(3)}\int\phi .
$$
Here $\zeta(s)=\sum_{n\ge1}n^{-s}$ for $\Re s>1$. My estimates are
$$
 \boxed{\langle |D(A,\phi;R)|\rangle\ll\min(1,R^{3/2}),\qquad
 \langle |P(A,\phi;R)|\rangle\ll\min(R,R^{3/2}).}
 \tag{3}
$$
The absolute value is taken after forming the difference for each pattern. Only finitely many uniform Schwartz bounds are needed.

### Proof for all vectors

When $R\le1$, use (2) for the dual lattice, scaling by the bounded $K$. Sum over the ball of radius $R$ and shells of radii $2^i R$ with the Schwartz decay. This costs $O(R^{3/2}+R^3)$. The volume term costs $O(R^3)$.

When $R\ge1$, apply Poisson summation in each residue class. Each class is a translate of $K z(L)=\Gamma^*$, of density $\Delta$. The zero frequencies together give the displayed volume term in $D$. The omitted origin costs $O(1)$, and for $J>3$ the rest is at most
$$
 \ll_J R^3\sum_{0\ne y\in\Gamma}(1+R\|y\|)^{-J}.
$$
Its average is $O(1)$ by the first half of (2), again summing in doubling shells. The formula on a translate follows by periodizing the Schwartz function in lattice coordinates and evaluating its absolutely convergent Fourier series.

### Proof for primitive vectors

Let $A_n(w)=A(nw)$ and $\mu$ be the Möbius function. We have
$$
 \sum_{n\ge1}\frac{\mu(n)}{n^3}\overline{A_n}
     =\frac{\bar A_{\rm pr}}{\zeta(3)}.
 \tag{4}
$$
Indeed separate the primes not dividing $K$, whose unit multipliers permute all columns. They contribute $\prod_{p\nmid K}(1-p^{-3})$. For squarefree $b\mid K$, multiplication by $b$ on columns has $b^3$ preimages on its image. Hence $b^{-3}\overline{A_b}$ equals $K^{-3}$ times the sum over columns divisible by $b$. Inclusion and exclusion give the sum over primitive columns divided by $K^3$. Their proportion is $\prod_{p\mid K}(1-p^{-3})$, proving (4).

Apply ordinary Möbius inversion in a basis of $L$. The volume terms agree by (4), so
$$
 P(A,\phi;R)=\sum_{n\ge1}\mu(n)D(A_n,\phi;R/n).
$$
For each fixed lattice and radius, rapid decrease gives absolute convergence of the nonzero vector terms, and the volume terms use $\sum n^{-3}$. Uniformly after averaging, the cost is
$$
 \ll\sum_{n\ge1}\min(1,(R/n)^{3/2})
 \ll\begin{cases}R^{3/2}&R\le1,\\R&R\ge1.\end{cases}
$$
This proves (3). Conversely, grouping by positive multiples of primitive vectors gives
$$
 D(A,\phi;R)=\sum_{n\ge1} P(A_n,\phi;R/n).
 \tag{5}
$$
For the subtracted terms, sum (4) with $A$ replaced by $A_n$ and weight $n^{-3}$. The coefficient at an integer $j$ is $\sum_{b\mid j}\mu(b)$, zero unless $j=1$. This also explains why replacing the mean over primitive residues by the mean over all residues would spoil (5).

## Summing all multiples on one vertical line

For $1<\Re s<3/2$ define the finite mark
$$
 M_s(w)=\prod_{p^{e_p}\parallel K}
 \left(V_p(w)+\sum_{j=1}^{e_p}p^{-js}
       \big(V_p(p^j w)-V_p(p^{j-1}w)\big)\right).
 \tag{6}
$$
Since the local factors are invariant under scalar units, the value at a multiple depends only on prime exponents capped at $e_p$. Summing the geometric tail at each prime gives
$$
 \sum_{n\ge1} n^{-s} M(nw)=\zeta(s) M_s(w).
$$
For example, the local sequence $a,b,c,c,\ldots$ gives $a+(b-a)z+(c-b)z^2$ after removing $(1-z)^{-1}$, with $z=p^{-s}$. No division by a local value is needed.

Put
$$
 \mathcal U_B(s)=
 \left\langle\frac{\mu(d)}{\Delta}
 \int_0^\infty P(M_s,F;R) R^{-s}\,\frac{dR}{R}\right\rangle.
$$
For any fixed $1<\sigma<3/2$ the reduction is
$$
 \boxed{E^*=
 \frac1{2\pi}\int_{-\infty}^{\infty}
 \zeta(\sigma+i\tau)\mathcal U_B(\sigma+i\tau)\,d\tau
 +O(B^{-1/60}).}
 \tag{7}
$$
All constants can depend on the fixed cutoffs. This treats every term of (1), including correction factors and higher prime powers.

To prove it, apply the Mellin transform with weight $R^{-s}$ to (5) with $A=M$ and $\phi=F$. At $R=1$ the mean subtracted from $D$ vanishes since $\int F=0$. With $\sigma=\Re s$, (3) bounds the integral of the absolute primitive discrepancies, summed over all $n$ after averaging, by a constant times
$$
 \sum_{n\ge1} n^{-\sigma}
 \left(\int_0^1 R^{3/2-\sigma}\frac{dR}{R}
       +\int_1^\infty R^{1-\sigma}\frac{dR}{R}\right)<\infty .
$$
The estimate is uniform on closed substrips. Change variables $R\mapsto nR$ and apply (6) by linearity, including the mean. The resulting transform is $\zeta(s)\mathcal U_B(s)$.

For inversion, put $R=\exp x$. Fourier inversion in $x$ of the count multiplied by $\exp(-\sigma x)$ gives (7), in the convention of [DLMF 2.5.1–2](https://dlmf.nist.gov/2.5#i) with the sign of the Mellin variable reversed. Every fixed number of derivatives in $x$ satisfies the same bounds (3). In fact, on the test use $-y\cdot\nabla_y$ and on its integral use integration by parts to get the factor 3. Thus the transform decays faster than every inverse power of $1+|\tau|$, uniformly in $B$. The omission error in (7) is the one from (1).

## A sum over shells with controlled tails

Use Euclidean length in this section. Fix a nonnegative smooth function $\chi$ supported in $(1/2,2)$ with $\sum_{\ell\in\mathbb Z}\chi(2^{-\ell}t)=1$ for $t>0$. For example, take the difference $\eta(t)-\eta(2t)$ for a smooth decreasing cutoff equal to 1 through $1+\epsilon$ and 0 from $2-\epsilon$ onwards, with $0<\epsilon<1/2$. Define
$$
 \Phi_s(\theta)=\int_0^\infty F(t\theta)t^s\,\frac{dt}{t},\qquad
 H_s(x)=\chi(|x|)|x|^{-s}\Phi_s(x/|x|).
$$
Set $H_s(0)=0$. Then
$$
 \mathcal U_B(s)=
 \sum_{\ell\in\mathbb Z}2^{-\ell s}
 \left\langle\frac{\mu(d)}{\Delta} P(M_s,H_s;2^\ell)\right\rangle .
 \tag{8}
$$
Use the same shell for the sum and its volume subtraction. To justify the exchange, insert $\chi(2^{-\ell}|z|)$ before the $R$ integral in both terms. At scale $T=2^\ell$ the test in (3) becomes $\chi(|x|)F(Tx/R)$. Its required smooth norms are $O_J((1+T/R)^{-J})$ for every fixed $J$, since $|x|$ is bounded away from zero on that support. Integrating the estimate with $J>\sigma$ costs $O(T^{-\sigma}\min(T,T^{3/2}))$. This is summable in $\ell$. For each shell separately the change $t=T|x|/R$ produces $T^{-s}H_s(x)$, proving (8).

On the line $\sigma=5/4$, the $\ell$-term of (8) satisfies
$$
 \boxed{\displaystyle
 \left|2^{-\ell s}\left\langle\frac{\mu(d)}{\Delta}
           P(M_s,H_s;2^\ell)\right\rangle\right|
 \ll_J 2^{-|\ell|/4}(1+|\tau|)^{-J}.}
 \tag{9}
$$
Indeed $\Phi_s$ and all fixed angular derivatives decay faster than any power in $\tau$ by integration by parts in $\log t$. They absorb the polynomial losses from differentiating $|x|^{-s}$ on the fixed shell. The local polynomials in (6) stay bounded. Now use (3). Also $|\zeta(s)|\le\zeta(5/4)$. In particular retaining only $|\ell|\le L_0$ and $|\tau|\le T_0$ costs $O_J(2^{-L_0/4}+(1+T_0)^{-J})$ in (7), apart from the deletion already stated. This is a sum of absolute bounds for **centered shell discrepancies**. It is not absolute convergence of the uncentered homogeneous series on lattice points.

### A real description of the angular test

For real $1<s<3/2$ one can use ordinary planar integrals. Write $g_\theta(x)$ for the integral of $f_{Q/B}$ on $y\cdot\theta=x$ with Euclidean area, where $|\theta|=1$. Its one-dimensional Fourier transform is $F(t\theta)$ by Fubini. The physical test is even. One-dimensional inversion gives
$$
 \Phi_s(\theta)=
 \frac{\int_0^\infty (g_\theta(0)-g_\theta(x))x^{-s}\,dx}
      {2\int_0^\infty(1-\cos(2\pi y)) y^{-s}\,dy}.
 \tag{10}
$$
Subtract the inversion formulas at 0 and $x$, then put $y=tx$ in the cosine difference. The denominator is positive and finite for $1<s<3$ by the quadratic zero at the origin. The same integral with $|F(t\theta)|t^{s-1}$ bounds the absolute exchange.

### A sufficient comparison using real exponents

One way to finish the fixed-cutoff comparison would be to prove $\mathcal U_B(s)\to0$ at the real points $s=5/4+1/(8n)$, $n\ge1$. These points have a limit inside the strip. The integral defining $\mathcal U_B$ is holomorphic there and locally uniformly bounded in $B$ by (3) and the finite polynomials. By the [normal family argument for Vitali’s theorem](https://math.okstate.edu/people/lebl/osu5283-s20/ca.pdf?r=1#page=155), any sequence of heights tending to infinity has a subsequence converging uniformly on compact subsets. Its limit must vanish identically by the identity theorem. Thus the full sequence would converge to zero throughout the strip, and (9) allows the limit in (7).

This sufficient condition is stronger than the original request for one signed limit in an order of cutoffs. No convergence at those real points is assumed in (7)–(9). The original [order of limits](ShortPeriods.md#remaining-question) still applies.

## What period 12 looks like

For $k=d=1$ of the period sum, $K=12$, $r=|m|$ and $\gcd(m,6)=1$. Use the **raw** transforms from [the quotient calculation](QuotientBias.md#the-finite-sum) in the next sections. To use their product in (1), divide by $4^3 3^3=1728$.

Fix a primitive direction $u$. Put
$$
 a=V_2(u),\quad b=V_2(2u),\quad c=V_2(0),\quad
 d=V_3(u),\quad e=V_3(0).
$$
Here these five letters are local transform values only. For a real weight $f_n$ on positive integers of finite support, or with $\sum|f_n|<\infty$, let $G_h=\sum_{h\mid n} f_n$. On the ray take $f_n=F(nz(w_0))$. The raw product at $n u$ depends only on divisibility by 2, 4 and 3. The coefficients of the six divisibility indicators in order $h=1,2,3,4,6,12$ are
$$
 C_h=(ad,\ (b-a)d,\ a(e-d),\ (c-b)d,\ (b-a)(e-d),\ (c-b)(e-d)).
$$
Expanding the product and collecting the terms gives
$$
\begin{aligned}
 \sum_{n\ge1} V_2(nu)V_3(nu)f_n
   &=\sum_{h\mid12} C_h G_h\\
   &=\frac{(56a+7b+c)(26d+e)}{1728}G_1
      +\sum_{\substack{h\mid12\\h>1}}\frac{C_h}{h^3}(h^3 G_h-G_1).
\end{aligned}
 \tag{11}
$$
The [Lean proof **six**](RayProjection.lean) handles any finite index set after clearing 1728. Pass to absolutely summable weights by taking finite intervals. The first coefficient comes from evaluating the local polynomials at $2^{-3}$ and $3^{-3}$. This is an algebraic evaluation of the finite polynomials only. The global Mellin integral was proved in the strip $1<\Re s<3/2$. The other five terms in (11) must be kept.

## A mixed bias throughout the strip

Return to $Q=(v,a,b,c)$ for the coefficients of the cubic, writing $N_p=V_p(0)$ and $C_Q(u)=a u_1^3+b u_2^3+c u_3^3-3v u_1u_2u_3$. On primitive residues modulo 12 the quotient label is
$$
 J=C_Q(u)m^{-1}\pmod{12}.
$$
For an actual ray the first vector $w_0=A u$ has quotient label $A^3J$, where $A=r/\gcd(r,u_1+l u_2+t u_3)$ is a unit modulo 12. Use $J$ for the **primitive integer direction**. Multiplication by a unit only exchanges opposite labels at each prime, and the sums below agree at opposite labels.

Let $z=2^{-s}$ and $t=3^{-s}$. The local polynomials in (6) for raw transforms are
$$
 W_2=V_2(u)+(V_2(2u)-V_2(u))z+(N_2-V_2(2u))z^2,\quad
 W_3=V_3(u)+(N_3-V_3(u))t .
$$
For the unit determinant case all accepted physical points are primitive at the corresponding prime. Indeed a point divisible by the prime forces a sixth power into the discriminant numerator. In particular the origin is rejected. Orthogonality gives total transform sum zero. At 2 the sum of $V_2$ on the eight even triples also vanishes, since it tests the accepted points with every coordinate even. Hence the sum of $V_2(2u)$ on the 56 primitive triples is $-8N_2$. At 3 the sum of $V_3$ on the 26 primitive triples is $-N_3$.

Subtract the separate primitive means
$$
 \bar W_2=N_2(8z^2-z)/7,\qquad \bar W_3=N_3(27t-1)/26 .
$$
The [two centering identities in Lean](RayProjection.lean) are
$$
\begin{aligned}
 7(W_2-\bar W_2)&=(1-z)\big(7V_2(u)+z(7V_2(2u)+N_2)\big),\\
 26(W_3-\bar W_3)&=(1-t)(26V_3(u)+N_3).
\end{aligned}
 \tag{12}
$$
For each $p$ sum this centered factor over the primitive residues of the specified local label. The sum of the product over a fixed $J\bmod12$ is the product of these two local sums by the Chinese remainder theorem.

### At 3

If $(a,b,c)=0\bmod3$, all labels are zero at 3 and the centered sum vanishes even there. Otherwise the linear form $C_Q(u)\bmod3$ gives class sizes $8,9,9$ after omitting the origin. Write $P=P_3((a,b,c))$ for [the original test](QuotientBias.md#the-remaining-test-uses-only-two-numbers). By [the complete projection (2)](QuotientBias.md#the-projection-at-3), the sum of $V_3$ in label $j$ is $9(3[j=0]-1)P-[j=0]N_3$ after removing the origin. Thus the sum of $26V_3+N_3$ is
$$
 9(3[j=0]-1)(26P-N_3).
$$
This is **quotient_three** in Lean. The finite test gives $0<N_3<26$ for all 4,374 choices of $Q\bmod9$ with unit determinant at 3. Thus the projection is nonzero for exactly $4374-162=4212$ choices throughout the strip, since $|t|<1$.

### At 2

For each $j\bmod4$ let $n_j$ count primitive residues of label $j$, and let $v_j,y_j$ sum $V_2(u),V_2(2u)$ there. The test of all 128 choices of $Q\bmod4$ with odd determinant gives the following exact separation.

* In 116 choices $v_1=0$ and $7y_1+N_2 n_1\ne0$. The odd label has nonzero projection since $z\ne0,1$.
* For the other 12 choices $N_2=28$ and the expression for label zero in the bracket of (12) is $-112+448z$. Its only root is $1/4$, excluded by $|z|=2^{-\Re s}>2^{-3/2}>1/4$. The algebra is **exceptional** in Lean.

The [full table](RayProjectionCheck.json) groups identical rows. Combining these counts gives
$$
 \boxed{128\cdot4212=539136}
$$
coefficient classes with some nonzero mixed projection among $128\cdot4374=559872$ classes modulo 36. A quotient-only argument based on uniform weighting **within** each class still has to control the mass **between** classes. This calculation concerns the product of the two centered factors. To recover $W_2W_3$ one also needs the two single centered terms and the product of the two means.

### Why subtracting the shell volume matters

For real $1<s<3/2$ the two displayed means are positive. For a nonzero nonnegative smooth physical test $f$, the integral of $H_s$ is positive too. Its sign is the sign of
$$
 \int_{\mathbb R^3} \widehat f(y)|y|^{s-3}\,dy .
$$
Indeed polar coordinates give the same angular integral times the positive radial factor $\int_0^\infty\chi(t)t^{2-s}\,dt$. Represent $|y|^{s-3}$ by a positive constant times $\int_0^\infty e^{-\pi h |y|^2}h^{(3-s)/2}\,dh/h$. Absolute integrability against the Schwartz transform justifies the exchange. The Gaussian pair gives a positive inner integral $h^{-3/2}\int f(x)e^{-\pi |x|^2/h}\,dx$. Thus the volume term for such a pattern at $K=12$ grows like $2^{(3-s)\ell}$ in the weighted large shells. Equation (9) bounds the difference after subtraction.

## An example at determinant 47

Let $Q=(2,1,5,11)$. Then $m=47$, the allowed line is generated by $(1,39,35)$ and $u=(3,2,-5)$ is perpendicular to it modulo 47. Its dot product is $-94$, and $C_Q(u)/m=-24$. The raw five values in (11) are
$$
 (V_2(u),V_2(2u),N_2,V_3(u),N_3)=(0,0,32,-1,20).
$$
The [original complete quotient sums](QuotientBias.md#the-finite-sum) all vanish for this $Q$. But among primitive residues of label $0\bmod12$ there are 96 entries and the sum of $(56V_2(u)+7V_2(2u)+N_2)(26V_3(u)+N_3)$ is 41,472. The mean of the first coefficient of (11) in this class is $41472/(96\cdot1728)=1/4$. The particular direction displayed above has coefficient $-192/1728=-1/9$.

Here is an independent example of the effect of scale **on that same ray**. Use an auxiliary one-dimensional test, without claiming it is the section of the actual counting weight. Set
$$
 g(x)=\tfrac12(1-|x-2|)_++\tfrac12(1-|x+2|)_+,\quad
 f_n=\widehat g(n/T)=\cos(4\pi n/T)\left(\frac{\sin(\pi n/T)}{\pi n/T}\right)^2 .
$$
Here $y_+=\max(0,y)$. The raw product is $-32[4\mid n]+672[12\mid n]$. By periodizing the two tents and evaluating at zero, the absolutely convergent Fourier series gives
$$
 2G_h=(T/h)\sum_{j\in\mathbb Z}g(jT/h)-1 .
$$
For $T=24,48$ and $h=4,12$, only the samples at $\pm2$ can contribute. This gives

| $T$ | $G_4$ | $G_{12}$ | Raw sum $-32G_4+672G_{12}$ |
|---:|---:|---:|---:|
| 24 | $-1/2$ | $1/2$ | $352$ |
| 48 | $-1/2$ | $-1/2$ | $-320$ |

Thus even the sign can change under dilation while the direction and local data stay fixed.

## Reproduction and limits

[Program](check-ray-projection.py) · [Recorded JSON](RayProjectionCheck.json) · [Lean source](RayProjection.lean) · [Activity text](RayProjectionActivity.txt)

Run `python -I -B check-ray-projection.py` with assertions enabled in this directory. The program uses the standard library and checks the source versions of [the quotient test](check-quotient-bias.py), its [local arithmetic](check-ternary-mark.py) and [the lattice test](check-tight-lattice.py).

| Check | Count |
|---|---:|
| Primitive local coefficient and direction pairs at 2 and 3 | 7,168 and 113,724 |
| Combined pairs counted by products of local tables | 815,173,632 |
| Frequencies in eight direct line patterns | 98,164 |
| Oriented rays in these patterns | 81,308 |
| Rays starting at a nontrivial multiple of the primitive integer vector | 1,084 |
| Additional multiplier tests at composite and prime power periods | 15,192 |
| Additional lattice points, of which 30,180 were primitive in the lattice | 36,444 |

The direct test sums a signed integer weight on all the enumerated frequencies and then independently regroups the same points by rays. It checks every multiplier and the exact result of (11), including the terms at all six scales. The additional tests check finite Möbius inversion, inclusion and exclusion on residue columns and the local differences in (6). They do not test asymptotic cancellation. The Lean file was checked under Lean 4.33.1 with the original import at formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

**Remaining step.** Estimate the signed average of the centered primitive shells in (8), with the actual lines, the angular test and all local factors. The bound (9) permits truncation in shell radius and imaginary part. It gives no decay in $B$ at a fixed central shell.
