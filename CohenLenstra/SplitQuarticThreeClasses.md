# A quartic-factor construction of three independent 3-classes

For sufficiently large $X$, at least **$cX^{1/4}$ distinct imaginary quadratic fields** of absolute discriminant at most $X$ have a class-group quotient $C_3^3$ in which primes above 7, 37 and 67 form a basis. Here $c>0$ is fixed. The construction also gives each field a real mirror of 3-rank at least two. Two quartic factors let me use Stewart and Top's theorem directly and remove the logarithmic loss in my earlier count. [Earlier genus-three construction](GenusThreeClasses.md) · [Stewart and Top, Theorem 1 and §6](https://www.math.rug.nl/~top/StewartTop.pdf)

One can retain the same lower bound while requiring the imaginary fields to have 2-rank $2\log\log X+O((\log\log X)^{2/3})$. In particular these fields have infinite unramified class field towers at both 2 and 3. The logarithms are natural. All statements here concern the ordinary class group.

## The example

At $s=-9/13$ the imaginary fundamental discriminant is $-1418570973111178424$. The following three nonisomorphic cubic fields all have **that exact field discriminant**.

| Field | Defining polynomial |
|---|---|
| 1 | $T^3-T^2-165333650T+2493336759702$ |
| 2 | $T^3-T^2+244642361T+399757000979$ |
| 3 | $T^3-T^2-269574232T-2704434127540$ |

Their Galois closures over the imaginary quadratic field give three independent unramified cyclic cubic extensions. Taking their compositum gives the quotient $C_3^3$. The real mirror has fundamental discriminant $4255712919333535272$. The local tests that prove independence also identify a basis of prime ideals in the imaginary quotient. [Runnable ideal and cubic-field certificates](check-quartic-three-classes.gp)

The imaginary field has class number 965,350,224 and invariant factors $26,815,284,6,6$, so its full 3-Sylow group is $C_9\times C_3^2$. Its real mirror has class number 72 and invariant factors $6,6,2$, so its 3-Sylow group is $C_3^2$. I independently certified both sets of invariants with PARI's `bnfinit(quadpoly(D),1)` followed by `bnfcertify`. The real calculation used a 64 MB starting stack and a 512 MB limit.

## Constructing the family

Start with the conic $x^2/1290+y^2/79206=1$ and its rational point $(x_0,y_0)=(5/12,3377/12)$. Take the other intersection with the line $y=y_0+s(x-x_0)$. Explicitly,

$$h=-\frac{2(x_0/1290+s y_0/79206)}{1/1290+s^2/79206},\qquad x=x_0+h,\quad y=y_0+sh,\quad u=x^2/1290.$$

Set

$$\rho=-179685/176128,\qquad \sigma=16976452635/6043786912,\qquad F=-138(u-\rho)(u-\sigma).$$

Since $\rho<0\le u\le1<\sigma$, every real parameter gives $F>0$. Use the real source $L=\mathbf Q(\sqrt F)$ and the imaginary target $K=\mathbf Q(\sqrt{-3F})$. The two branch polynomials are

$$
\begin{aligned}
Q_1(s)&=79025s^4-28160s^3+28720974s^2+1729024s+297921089,\\
Q_2(s)&=3732428825s^4+483151570s^3+132065612202s^2-29665506398s+14071107373097 .
\end{aligned}
$$

Indeed $6F=[1535/(21647232(5s^2+307)^2)]^2Q_1(s)Q_2(s)$. Thus $K=\mathbf Q(\sqrt{-2Q_1(s)Q_2(s)})$. Both quartics are irreducible and distinct. Their product has eight simple roots.

I found these roots by searching for a multiplicative relation among Legendre parameters, the ratios of two nonzero roots of the elliptic cubic. For the three quotients those ratios are $\lambda_1=\sigma/\rho$, $\lambda_2=(1-\sigma)/(1-\rho)$ and $\lambda_3=\lambda_1/\lambda_2$. The full rational 2-torsion and a rational 3-point on a quadratic twist give the parametrization $\lambda(t)=t^3(2-t)/(2t-1)$. One can check the successful relation directly with $t_1=668/253,\ t_2=188/437,\ t_3=-501/329$. The 3-points and the necessary twists are independently verified below.

To recover the three elliptic maps, take $b=-\rho-\sigma$, $c=\rho\sigma$, and $(d_x,d_y,d_w)=(1290,79206,-138)$. Put $d=(d_xd_w,d_yd_w,d_xd_yd_w)$ and

$$
X=(d_1u,\ d_2(1-u),\ d_3c(1/u-1)),\qquad Z=(d_1x,\ d_2y,\ d_3cxy/u^2).
$$

Use the curves $Y_i^2=X_i^3+A_iX_i^2+B_iX_i$ with $Y_i=Z_i\sqrt F$. The unscaled quadratic and linear coefficients are $a=(b,-2-b,2c+b)$ and $b'=(c,1+b+c,c(1+b+c))$, so $A_i=d_i a_i$, $B_i=d_i^2 b'_i$. The three abscissas before scaling are

$$r=\left(-\frac{151855605}{91399424},-\frac{678163}{253184},-\frac{1126002595543245}{1064480101236736}\right).$$

For $U_i=d_i r_i$ take the positive rational square root of $U_i$ and set $V_i=U_i\sqrt{U_i}(b'_i/r_i^2-1)/2$. Each $(U_i,V_i)$ is a point of order three. If $L_i$ is its tangent line evaluated at $X_i$ and $\alpha_i=Y_i-L_i$, then $\alpha_i\bar\alpha_i=(U_i-X_i)^3$. The certificate verifies the three maps and identities as rational functions, before evaluating them at any parameter. This uses the same split-Jacobian method as in the earlier examples. [Howe, Leprévost and Poonen](https://arxiv.org/abs/math/9809210) · [Tangent and Kummer descent proof](ThreeMarkedCubicClasses.md)

Outside $S=\{2,3,5,7,11,19,23,47,83,167,307\}$ the elliptic coefficients and tangent data are integral and $2V_i$ is a unit. The tangent identity makes every valuation of $\alpha_i$ divisible by three, by the valuation argument in the first construction. At the center $s=-9/13$, the certificate factors all three principal fractional ideals in the real field and checks their exact cube roots. Cubical valuations therefore persist in a neighborhood of the center at each prime of $S$. The three cubic polynomials $T^3-3(U_i-X_i)T+2L_i$ give the fields in the table. Since their discriminants equal the quadratic discriminant, the corresponding cyclic cubic extensions are unramified. At three their local algebras persist in a neighborhood of the center. Away from three, cubical valuations imply unramifiedness by Kummer theory and descent through a degree-two extension. [Detailed descent and local argument](ThreeMarkedCubicClasses.md) · [Hasse's correspondence, Belabas, Bhargava and Pomerance, Lemma 3.1](https://math.dartmouth.edu/~carlp/BBPnew23.pdf)

Here are the three independent cubic characters. The last three columns give the exponents of the indicated cube root of unity in $\alpha_i^{(q-1)/3}$ at the chosen place.

| $q$ | $\sqrt F\bmod q$ | $\zeta$ | $e_1$ | $e_2$ | $e_3$ |
|---:|---:|---:|---:|---:|---:|
| 7 | 1 | 2 | 1 | 0 | 1 |
| 37 | 8 | 26 | 0 | 2 | 2 |
| 67 | 19 | 37 | 0 | 1 | 2 |

The determinant is $2\bmod3$. The rows persist on the chosen neighborhoods. The resulting unramified extension of the imaginary field has group $C_3^3$, and the three prime classes map to a basis. In the real field the three elements are independent modulo cubes and have cubical principal ideals. Its units modulo cubes have dimension one, so their images in its ordinary class group have rank at least two.

## Why the count has no logarithmic denominator

For $s=a/e$ use the integral binary octic $G(a,e)=e^8Q_1(a/e)Q_2(a/e)$. Impose fixed congruences on $a,e$ that keep $s$ close to $-9/13$ at the finitely many test primes. For instance one can take $a\equiv-9$, $e\equiv13$ modulo sufficiently high powers at each of them. All rational parameters have the required sign. Omit the finitely many poles or zeros of the maps.

Stewart and Top allow fixed residue classes for both variables. Their integer $w$ removes the largest common square divisor $w^2$ on those classes. Their Theorem 1 and its proof give $\gg H^2$ **distinct** positive squarefree values $t=G(a,e)/w^2$ with $1\le a,e\le H$ and $t\ll H^8$. The largest irreducible factor has degree four, within their bound for squarefree values. Distinct $t$ give distinct fields $\mathbf Q(\sqrt{-2t})$. Their discriminants have absolute value at most $8t$. Taking $H$ a sufficiently small constant times $X^{1/8}$ proves the count. Each field contributes at least 11,232 surjections onto $C_3^3$. My ordinary-moment reduction would use a linear asymptotic for that weighted count. The original statement concerns the frequency of each individual group. [Stewart and Top, §5 definition of $w$ and §6 inequalities (10)–(15)](https://www.math.rug.nl/~top/StewartTop.pdf) · [Exact target from ordinary moments](ExactOrdinaryCriterion.lean)

## Which primes ramify

Above $u=\rho$ the two root squareclasses for $x,y$ are $-22,6954$; above $u=\sigma$ they are $11523,-22701$. The four classes together are independent over $\mathbf F_2$. Each quartic root field is therefore biquadratic and their compositum has degree 16. At every good prime, either all four roots of an individual quartic occur or none do. The number of roots of the octic is 0, 4 or 8 with prime densities $9/16,6/16,1/16$, by the quadratic characters. Direct enumeration at 654 good primes through 5000 gave 370, 242 and 42 respectively. [Squareclasses and exact polynomial counts](check-quartic-three-classes.gp)

Outside the fixed exceptional set, a prime can ramify in this family exactly when it splits completely in at least one of these two biquadratic fields. Necessity follows by reducing a primitive pair $(a,e)$ modulo the prime, omitting leading coefficients among the exceptions. Conversely, a simple root lifts to a parameter with valuation exactly one in the quartic product. Any fixed finite list of those ramification conditions is compatible by the Chinese remainder theorem and preserves the $X^{1/4}$ bound. As in the earlier construction, one can also prescribe the Frobenius vectors for any finite list of sufficiently large additional split primes. [The genus-55 cover and the local prescribing argument](ThreeMarkedCubicClasses.md)

For the assertion about 2-rank, first count all pairs in the same fixed residue classes in the box $[1,H]^2$. Write $\omega$ for the number of distinct prime divisors. For a good prime $q$, the fraction of pairs modulo $q$ at which $q\mid G$ is $g(q)=(1+(q-1)\rho(q))/q^2$, where $\rho(q)$ is its root count. From the two root fields, $\sum_{q\le z}g(q)=2\log\log z+O(1)$. For one or two primes with squarefree product $k$, the rectangle count differs from its expected count by $O(9^{\omega(k)}(H+k))$. This follows by counting each admissible residue pair modulo $k$. Take $z=H^{1/10}$. After normalizing by the box size, the total error over pairs of primes up to $z$ tends to zero, even after a factor $\log\log H$. The variance of the number of such prime divisors is therefore $O(\log\log H)$, since the main densities multiply. The remaining prime divisors contribute $O(1)$ because $G\ll H^8$. [Number-field Mertens estimates](https://arxiv.org/abs/2007.10313)

Chebyshev's inequality now removes only $o(H^2)$ pairs at distance more than $(\log\log H)^{2/3}$ from $2\log\log H$. It removes at most that many distinct values from Stewart and Top's lower bound. The primes in $2w$ change the count by at most a constant. Genus theory gives $\operatorname{rk}_2\mathrm{Cl}(K)=\omega(|D_K|)-1$. Finally $\log\log H=\log\log X+O(1)$ at the chosen scale. This proves the 2-rank assertion. Rank at least five gives an infinite unramified 2-tower here by Golod–Shafarevich and the relation-rank bound. Rank at least three gives an infinite unramified 3-tower by Koch–Venkov. [Genus theory and quadratic fields](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EAF813B65F77C3B6671B1DA1403F86FA/S0027763018000168a.pdf/distribution_of_galois_groups_of_maximal_unramified_2extensions_over_imaginary_quadratic_fields.pdf) · [McLeman, §§2–3](https://www.labmath.uqam.ca/~annales/volumes/32-2/PDF/199-209.pdf)

Syxtek (GitHub **Atlascassiel**), working with Codex. The count and local-to-global arguments above are written proofs. PARI checks the exact arithmetic data they use. The original fixed-group limiting frequencies remain open.
