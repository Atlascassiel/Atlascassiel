# Two independent classes at the square-root norm scale

Two explicit elements of each product ideal now control the four least norms as the extra rational parameter varies. [Growing count passing all six short-pair tests](MovingPlaneSections.md)

A second sector gives four explicit cubic representatives whose pairwise norm gcds and coordinate gcds are all uniformly bounded. An exact fraction of its fields has all twelve gcds equal to one. [New sector and proof](SurvivingOcticPlanes.md)

Varying the ratio of the two cube conductors gives more fields than any fixed multiple of $X^{1/4}$. This holds even when the allowed ratio is restricted to an arbitrarily small open interval inside $(3.4,3.6)$. I also proved that this entire parameterization produces at most $O(X^{1/4}\log X)$ fields. [Construction and bounds for the varying ratio](#varying-the-conductor-ratio)

I counted a family of distinct imaginary quadratic fields in which **two different order-three lines both have least ideal norm proportional to $\sqrt{|D|}$**. Their cube generators both have conductor proportional to $|D|^{1/4}$. The number of fields of this family with $X<|D|\le2X$ is asymptotic to $cX^{1/4}$, with $c>0$ given below. Both lines have height below three, so they lie inside the bounded search for the leading equal-discriminant count. The predicted count over all fields has order $X$. This family alone leaves its leading term open. [Required pair count](CubicCollisionFactors.md) · [Height cutoff and cubic coordinates](CubicHessianDistribution.md)

Earlier I counted a sextic family whose entire plane stays at the smaller norm scale $|D|^{1/3}$. I also found that a rational *linear* space of cubic pairs containing an independent pair can produce only one fundamental discriminant if the two discriminants agree identically. Here the cubic coefficients are homogeneous **quadratics** in the parameters. [Sextic plane and least norms](ConductorOnePairFamily.md#all-four-lines-in-the-plane) · [Linear-space restriction](CubicPencilGeometry.md)

## A construction and its two reduced ideals

Take $s>0$ odd, $t>0$ even and $1/20\le s/t\le1/16$. Put

$$
 U=5s^2+27t^2,\qquad N=5s^2-27t^2,\qquad V=10st.
$$

Use the coefficient convention $f=(A,B,C,E)=AX^3+3BX^2Y+3CXY^2+EY^3$. Set

$$
 f_1=(-5U,3V,U,-7V),\qquad f_2=(-5N,6V,N,2V).
$$

I obtained these by looking for cubics with coefficients alternating between two linear variables, say $U,V$. Their quadratic-order discriminants are even quartics. For the first cubic the quartic has coefficients $(-20,568,-756)$ in $U^4,U^2V^2,V^4$. For the second the coefficients are $(-20,352,1728)$ in the corresponding powers of $N,V$. Both quadratic polynomials in the squared variable have discriminant $512^2$. A translation makes them equal. The substitution above gives exactly $5(U^2-N^2)=27V^2$.

Their common quadratic-order discriminant is $D=-4G$, where

$$
\begin{aligned}
 G&=(5U^2-7V^2)(U^2-27V^2)=5Q_1 Q_2,\\
 Q_1&=25s^4+130s^2t^2+729t^4,\qquad
 Q_2=25s^4-2430s^2t^2+729t^4 .
\end{aligned}
$$

In the given sector $U/V>40$ and $-N/V>40$. In particular $G>0$. Since $U$ is odd and $V$ is even, $G=1\bmod4$. Keep the squarefree $G$. Then $D$ is a negative **fundamental** discriminant, so the ideals live in the maximal quadratic order. [Common-octic and least-norm identities in Lean](CentralCubicPair.lean)

The Hessian of a cubic has coefficients $(a,b,c)=(B^2-AC,BC-AE,C^2-BE)$. Swapping its basis takes the ideal form to $(c,-b,a)$. For the two cubics the resulting forms are

$$
 (U^2+21V^2,\ 32UV,\ 5U^2+9V^2),\qquad
 (N^2-12V^2,\ -16NV,\ 5N^2+36V^2).
$$

In each row the middle coefficient is positive and smaller than the first, and the last is larger than the first. These are strictly reduced positive forms. Their first coefficients $a_1,a_2$ are the least ideal norms. They satisfy $5(a_1-a_2)=192 V^2>0$. Both exceed one. The swapped cubics have leading coefficients $-7V$ and $2V$, so the cube conductors are $7V$ and $2V$.

Here is an elementary check of the ideal interpretation. For any of these integral cubics in its chosen basis, let $u=(-b+\sqrt D)/2$, $I=(a,u)$, and $\alpha=aB+Au$. Then $u^2=-bu-ac$, $N(I)=a$ and $N(\alpha)=a^3$. In order, $u^j\bar\alpha/a^j$ for $j=1,2,3$ equals

$$
 Ac+Bu,\qquad -Bc-Cu,\qquad Cc+Eu .
$$

Each belongs to the quadratic ring. Thus all four generators of $I^3$ belong to $(\alpha)$. Equality of norms proves $I^3=(\alpha)$. Its raw conductor is $|A|$, the absolute coefficient on the integral basis element. This agrees with Bhargava and Varma's cubic correspondence. Different least norms exclude equality and inversion. Thus the two nonprincipal classes of order three are independent. [Bhargava and Varma](https://arxiv.org/abs/1401.5875)

Writing $d=-D$, both heights $\sqrt d/(2a_i)$ are below three. Indeed $d<20U^4$, $a_1>U^2$, and $a_2=U^2-(87/5)V^2>0.98U^2$. On the compact slope interval the functions $a_i/\sqrt d$ and $|A_i|/d^{1/4}$ are positive and bounded above and below. The two conductor coordinates have ratio $7/2$ throughout the family.

## Counting parameters and removing repetitions

Let $\rho(\ell^2)$ count the residue vectors modulo $\ell^2$ on which $G=0\bmod\ell^2$. The constant in the field count is

$$
 c=\frac{2^{1/4}-1}{8}
 \int_{1/20}^{1/16} [4G(r,1)]^{-1/4}\,dr
 \prod_{\ell>2}\left(1-\frac{\rho(\ell^2)}{\ell^4}\right)>0 .
$$

The two quartics defining $G$ have no repeated or common projective roots. Their quadratic polynomials in $s^2/t^2$ have distinct nonzero roots, and their difference is a nonzero multiple of $s^2t^2$. Thus the octic is separable and its irreducible factors have degree at most four. There is no fixed odd prime square. At $(1,0)$ one has $G=5^5$, and at $(0,1)$ one has $G=5\cdot27^4$, with 5-adic valuation one. The prescribed parity excludes the square at two. The binary squarefree-value theorem therefore applies. For fixed small-prime cutoff, lattice counting in the sector gives its area times the local density. The cost of larger prime squares is bounded by the corresponding finite-sieve minus full-squarefree count in a surrounding box. Its upper density tends to zero as the cutoff grows. The odd-prime product converges since at good primes the excluded fraction is $O(1/\ell^2)$. Changing variables to $r=s/t$ gives area $(2^{1/4}-1)\int [4G(r,1)]^{-1/4}dr/2$ for $1<4G\le2$. The parity restriction supplies $1/4$. [Xiao, Theorem 1.1, and the binary squarefree sieve](https://arxiv.org/html/1505.05587)

A rational linear automorphism of $G$ must permute its four real roots. All four come from $Q_2$, since $Q_1$ is positive on the real projective line. Write them as $\pm u,\pm v$ with $u>v>0$. Then $u^2+v^2=486/5$, $uv=27/5$, and their cross-ratio in the ordering $(u,-u;v,-v)$ is $(u-v)^2/(u+v)^2=4/5$. Its six possible values under permutation are all distinct. Hence just four of the 24 permutations can come from projective maps preserving the set. Four such maps are $r\mapsto r,-r,(27/5)/r,-(27/5)/r$. Only the identity takes any slope of the selected sector back into the sector.

Consider the smooth projective surface $G(s,t)=G(s',t')$. A line with nonzero common value is a graph of a linear automorphism. If one coordinate-pair projection on the line has rank two, the other must have rank two, since a separable octic cannot be a pure eighth power. Two rank-one projections would have independent parameters and would force both values to vanish. The rational lines therefore give only identical parameter pairs in our positive sector. A nonrational line contributes finitely many rational points since each such point also lies on a distinct conjugate line, and a smooth octic surface has finitely many lines.

Squarefree $G$ forces $(s,t)$ to be primitive. The projective height in the dyadic interval is $O(X^{1/8})$. The bound away from lines is $O_\epsilon(H^{3/\sqrt8+\epsilon}+H^{1+\epsilon})$ at height $H$. Thus different parameters produce equal fundamental discriminants in at most $O_\epsilon(X^{3/(8\sqrt8)+\epsilon})$ ordered pairs. This is $o(X^{1/4})$ for sufficiently small $\epsilon$. Removing repetitions preserves the leading constant. [Stewart and Xiao, equation (2.5), following Salberger](https://arxiv.org/html/1605.03427)

## Field data and scope

### All four lines at the square-root scale

The subgroup $C_3\times C_3$ has eight nonidentity elements. Pairing each class with its inverse leaves four lines. I computed the least norm and cube conductor of every line in this subgroup for every field in the sector. The height is $\sqrt{|D|}/(2a)$ for least norm $a$.

| Line represented by | Least norm | Absolute cube conductor | Height |
| --- | --- | --- | --- |
| $I_1$ | $U^2+21V^2$ | $7V$ | below 3 |
| $I_2$ | $N^2-12V^2$ | $2V$ | below 3 |
| $I_1 I_2$ | $H_+=(5s^2+9t^2)^2$ | $2st$ | between 16 and 21 |
| $I_1\bar I_2$ | $H_-=125s^4-1150s^2t^2+405t^4$ | $5(t^2-5s^2)$ | between 3 and 5 |

Here is a way to verify the two product lines. Write $W=\sqrt D$ and

$$
\alpha_1=(-2U^3+182UV^2-7V W)/2,\qquad
\alpha_2=(-2N^3+56NV^2+2V W)/2 .
$$

These generate $I_1^3,I_2^3$ in the orientations used above. Define $\Gamma_\pm=(Z_\pm+Y_\pm W)/2$ with $Y_+=2st$, $Y_-=5(t^2-5s^2)$ and

$$
\begin{aligned}
Z_+&=-250s^6-1250s^4t^2-12150s^2t^4+1458t^6,\\
Z_-&=-22500s^5t-117000s^3t^3+35100st^5 .
\end{aligned}
$$

Both are algebraic integers because $Z_\pm$ are even and $W/2$ is integral. Their norms are $H_\pm^3$. With $\beta_\pm=(R_\pm+K_\pm W)/2$, set

$$
\begin{aligned}
R_+&=2(-125s^6+725s^4t^2+44145s^2t^4-6561t^6),& K_+&=-16st,\\
R_-&=-6000s^5t+132000s^3t^3-19440st^5,& K_-&=5s^2+9t^2 .
\end{aligned}
$$

Direct multiplication gives $\beta_+^3=\alpha_1\alpha_2\Gamma_+$ and $\beta_-^3=\alpha_1\bar\alpha_2\Gamma_-$. Hence the fractional ideals $(\beta_+)/(I_1 I_2)$ and $(\beta_-)/(I_1\bar I_2)$ have cubes $(\Gamma_+)$ and $(\Gamma_-)$. Their cubes are integral, so the ideals are integral by factorization into prime ideals. Their norms are $H_+,H_-$, and their classes are the inverses of the product classes in the table. [Checked norm and multiplication identities](CentralCubicPair.lean)

Both ideals are primitive, meaning that no rational prime divides their ideal content. If a rational prime $\ell$ divided the content, its square would divide the norm and $\ell^3$ would divide the conductor coefficient $Y$. Squarefree $G$ forces $\gcd(s,t)=1$, $3\nmid s$ and $5\nmid t$. Indeed each excluded case would make $U,V$ share a prime and give a fourth-power divisor of $G$. For the plus line, $\gcd(H_+,2st)=1$ now follows directly. For the minus line, $\ell\ne5$ dividing both $H_-$ and $Y_-$ would give $t^2=5s^2\bmod\ell$ and $H_-=4500s^4\bmod\ell$. The prime two is excluded by parity. At three the congruence would make 5 a square modulo three since $3\nmid s$. The only common prime is therefore five, whose exponent in $Y_-$ is exactly one.

A primitive ideal of norm $H$ in a quadratic order has a form with leading coefficient $H$. Center its middle coefficient $b$ so $|b|\le H$. When $4H^2<|D|$, the last coefficient $(b^2+|D|)/(4H)$ exceeds $H$, so the centered form is reduced and $H$ is the least norm. In our sector,

$$
81t^4<H_+<82t^4,\qquad 400t^4<H_-<406t^4,\qquad
1.9U^2<\sqrt G<\sqrt5\,U^2 .
$$

These bounds give the height intervals in the table because $27t^2<U\le(27+5/256)t^2$. All four least norms are proportional to $\sqrt{|D|}$ up to fixed positive factors. All four conductors have size $|D|^{1/4}$ in the same sense. Thus each field contributes six unordered pairs of distinct lines in this plane. A height cutoff of 3 finds two lines, a cutoff of 16 finds three and a cutoff of 21 finds all four. The full class group may have further lines.

At $(s,t)=(1,16)$ the fundamental discriminant is $-45{,}087{,}460{,}558{,}635{,}220$. In table order the least norms are 48,382,489, 47,399,449, 5,331,481 and 26,247,805. The corresponding cube conductors are 1,120, 320, 32 and 1,255.

Through $t=800$ there were 467 eligible parameters and 467 distinct fields. PARI checked all four least norms and cube generators, the three height cutoffs, and the subgroup of order nine in every case. The field-count argument is a written proof. Lean verifies six algebraic declarations, including the identities for both product classes. The open step is to count pairs over the full coefficient range as the discriminants vary. [PARI checks](check-central-cubic-pair.gp) · [Lean identities](CentralCubicPair.lean)

## Varying the conductor ratio

I obtained a larger family with two independent order-three lines of height below three. Fix any nonempty open interval $I$ inside $(17/5,18/5)$. Keep fields where the ratio of the two absolute cube conductors lies in $I$. Let $S_I(X)$ count the distinct fields produced by the construction below with $X<|D|\le2X$. Then

$$
\lim_{X\to\infty}\frac{S_I(X)}{X^{1/4}}=+\infty,\qquad
S_I(X)\ll X^{1/4}\log(2X).
$$

Both least norms have size $\sqrt{|D|}$, and both cube conductors have size $|D|^{1/4}$. The implied comparison constants can be chosen for the entire construction. The upper bound applies to this construction. The predicted same-field pair count over all fields has order $X$.

### A rational parameter for the two cubics

Choose $v=m/n$ in lowest terms with $49/100<v<51/100$, and write $u=v^2$. Set

$$
\begin{aligned}
B_1&=4(1-u),& E_1&=(4u-36)/5,\\
B_2&=32u-2,& E_2&=(18-32u)/5,\\
k&=(36/5)(1-8u+28u^2),&
L&=10n^2,\qquad K=kL^2,\\
P&=(16/5)(3-v)(1+v)^3,& Q&=(16/5)(3+v)(1-v)^3 .
\end{aligned}
$$

Use positive integers $x,y$ with $x$ odd, $y$ even and $1/20\le x/(Ly)\le1/16$. Put $U=x^2+Ky^2$, $N=x^2-Ky^2$, $V=2Lxy$. The cubics are $(-5U,B_1V,U,E_1V)$ and $(-5N,B_2V,N,E_2V)$. All coefficients are integers. The identity $U^2-N^2=kV^2$ makes their quadratic discriminants equal to

$$
D=-4G,\qquad G=5(U^2-PV^2)(U^2-QV^2).
$$

The two factors in parentheses have integral coefficients because $PV^2,QV^2$ do. Their degrees are four in $x,y$. At $(1,0)$ one has $G=5$. The prescribed parity gives $G=1\bmod4$. Keep the squarefree $G$, so $D$ is fundamental. [Checked factorization and substitution](CentralCubicPair.lean)

Throughout the parameter interval, $4.9<k<6$, $1<Q<2$ and $26<P<28$. Writing $z=x/(Ly)$ gives $U/V=(z^2+k)/(2z)>39$ and $-N/V=(k-z^2)/(2z)>39$. The swapped Hessians have leading coefficients $a_1=U^2-B_1E_1V^2$ and $a_2=N^2-B_2E_2V^2$. Their middle coefficients are $32UV$ and $-16NV$. The last coefficients are $5U^2+B_1^2V^2$ and $5N^2+B_2^2V^2$. Since $-22<B_1E_1<-20$ and $0<B_2E_2<14$, both forms are strictly reduced. Also $a_1>U^2>a_2>0.98U^2$ and $|D|<20U^4$. The two least norms differ, both exceed one and both heights are below three. The cube divisibility argument above proves independence in the maximal order. Compactness of the displayed ranges bounds both normalized least norms and both normalized conductors away from zero and infinity.

The ratio of the two conductors is

$$
R(v)=\frac{-E_1}{E_2}=\frac{36-4v^2}{18-32v^2}.
$$

It increases strictly. Its endpoint values are $87599/25792$ and $3237/896$, so its image contains $(17/5,18/5)$. Every interval $I$ in the assertion therefore allows a positive-length interval of slopes $v$.

### Why different slopes contribute additional fields

The octic has eight distinct complex projective roots because $0<Q<k<P$. Four are real. In the $z=x/(Ly)$ coordinate the real ones solve $(z^2+k)^2=4Pz^2$. If the positive roots are $w_1>w_2$, then $w_1w_2=k$ and $w_1+w_2=2\sqrt P$. The same ordering as above gives cross-ratio

$$
\chi(v)=1-k/P
=\frac{(3-4v)(1+4v)^3}{4(3-v)(1+v)^3}.
$$

It decreases strictly on this interval and stays between $3/4$ and $5/6$. For example, its logarithmic derivative is $-4/(3-4v)+12/(1+4v)+1/(3-v)-3/(1+v)$, which is negative even when each term is replaced by its upper bound on the interval. Of the six cross-ratios obtained by reordering four points, only $\chi$ lies in $(3/4,5/6)$. Distinct slopes therefore have inequivalent real root sets. Within one slope the projective maps are $z\mapsto z,-z,k/z,-k/z$. Only the identity returns a point to the positive sector.

For any two fixed slopes the surface equating their octics is smooth of degree eight. The rational lines with nonzero common value would give rational linear equivalences of the forms, by the projection argument above. Within one slope this permits only identical parameters in the sector. Between distinct slopes the different cross-ratios exclude every such line. The determinant bound therefore gives $O_\epsilon(X^{3/(8\sqrt8)+\epsilon})$ exceptional pairs for any fixed two slopes. Since $3/(8\sqrt8)<1/4$, the overlaps have smaller order than the contribution of each fixed slope. [Stewart and Xiao, equation (2.5), using Salberger](https://arxiv.org/html/1605.03427)

### Adding the slopes

For each fixed reduced slope the squarefree-value theorem gives an asymptotic $c_{m,n}X^{1/4}$ with $c_{m,n}>0$. The preceding overlap bound converts the parameter count to a field count. In the real area integral substitute $Y=Ly$. The region in $(x,Y)$ now depends only on $v$, and its area is a positive continuous function on the closed slope interval. The Jacobian contributes $1/L$, so the real factor is bounded below by a fixed positive multiple of $n^{-2}$. The parity factor is $1/4$. [Xiao, binary squarefree-value theorem](https://arxiv.org/html/1505.05587)

Here is a uniform lower bound for the other local factors. Put $M=10|\operatorname{disc}(G)|$, using the binary octic discriminant in $x,y$. It is nonzero and bounded by a fixed power of $100n$ since the integral coefficients are polynomials of bounded degree in $m,n$. At primes $\ell\nmid M$, lifting at most eight simple projective roots and counting $(0,0)\bmod\ell$ excludes at most $9/\ell^2$ of residue vectors modulo $\ell^2$. At a prime $\ell\mid M$ larger than 20, the nonzero leading coefficient $5\bmod\ell$ gives at most eight projective roots even with multiplicities, so the excluded fraction is at most $9/\ell$. At every bounded odd prime the value $G(1,0)=5$ leaves at least one admissible vector modulo $\ell^2$. The entire odd-prime product is at least $c/(\log\log(100n))^A$ for fixed $c,A>0$. Indeed, split $\sum_{\ell\mid M}1/\ell$ at $\log(3M)$. Mertens' bound handles the smaller primes and $M$ has $O(\log M)$ prime factors in total.

For all sufficiently large $n$, the interval of admissible numerators contains $\gg_I n/\log\log(100n)$ integers coprime to $n$. Inclusion–exclusion gives its interval length times $\varphi(n)/n$ with error $O(2^{\omega(n)})$. Summing the field constants over these numerators gives a lower bound proportional to

$$
\sum_{n\ \mathrm{large}}\frac{1}{n(\log\log(100n))^{A+1}},
$$

which diverges. Choose a finite set of slopes whose constants exceed any prescribed threshold. Its pairwise overlaps are $o(X^{1/4})$. Taking $X$ to infinity proves the claimed divergence without interchanging an infinite sum and a limit.

For the upper bound, the compact ranges force $x,Ly\ll X^{1/8}$. Thus $n\ll X^{1/16}$, and each numerator at denominator $n$ has $O(X^{1/4}/n^2)$ possible $(x,y)$. There are $O(n)$ numerators. Summing over $n$ gives $O(X^{1/4}\log(2X))$ even before removing repeated fields or nonsquarefree values.

I checked nine rational slopes, 125 distinct fundamental discriminants and nine distinct exact conductor ratios and cross-ratios. PARI checked both least ideals, their cube generators and all nine subgroup elements in every field. For example $v=25/51$, $x=7807$, $y=6$ gives conductors $17{,}075{,}970{,}048$ and $5{,}024{,}835{,}024$, in the exact ratio $45568/13409$. The Lean file now verifies ten algebraic declarations. The uniform count, local-density bound and overlap estimate are written arguments. [PARI checks](check-central-cubic-pair.gp) · [Lean identities](CentralCubicPair.lean)
