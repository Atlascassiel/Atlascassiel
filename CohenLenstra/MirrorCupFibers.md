# A correction at three is necessary for at least two thirds of the cubic fields

For the first missing $C_3^2$ moment, the required arithmetic mean is **four** in the following count. For each cubic field $F$ of negative fundamental discriminant, take the size of a specified 3-torsion subgroup of the sextic field $F(\sqrt{-3})$. Multiply by $1$, $3$ or $9$ using four tests at the primes over three. The lower limiting fraction of cubic fields requiring a multiplier greater than one is at least $2/3$. Dropping the multiplier loses at least $4/3$ in the lower limit of the mean difference. These bounds are unconditional. The corrected mean of four is open.

A bounded weight combining the same four tests with one norm-ideal test has unconditional **mean $2/3$**. The weight can be computed without the imaginary quadratic class group. Its finite sum was 818 over the 1,062 cubic fields through discriminant 10,000. The exact mean gives a check on any proposed joint distribution for the quantities in the open average.

Through quadratic discriminant 10,000 the multiplier was greater than one for 1,000 of 1,062 cubic fields. The corrected sum was 3,354, and the sum before correction was 1,200. The 28 degree-nine fields in this range split into 22 arising from units and six requiring nonprincipal ideals. All counts in the new computation use finite groups, ideal arithmetic and certified class groups. [Run the checks](check-mirror-cup-fibers.gp) · [Earlier independent count of the 28 fields](CubicHeightSigns.md)

## Computing the multiplier

Write $k=\mathbf Q(\sqrt D)$ for the imaginary quadratic field, $E=\mathbf Q(\zeta)$ with $\zeta$ a primitive cube root of unity, $K=FE$, and $c$ for the involution of $K/F$. Put $\pi=1+2\zeta$, so $\pi^2=-3$. A superscript minus means the subspace on which $c$ acts by negation in additive notation or by inversion in multiplicative notation. Define

$$C_F=\mathrm{Cl}(K)[3]^-,\qquad d_F=\dim_{\mathbf F_3} C_F.$$

The subgroup $C_F$ is the kernel of the norm to $\mathrm{Cl}(F)[3]$. Extending a norm back to $K$ acts as $1+c$, and extension from $F$ is injective on 3-torsion since its composite with norm is multiplication by two. Take the virtual units $V=\{\alpha\in K^\times:(\alpha)=I^3\}/K^{\times3}$. The map $[\alpha]\mapsto[I]$ gives the exact sequence

$$0\ \longrightarrow\ (\mathcal O_K^\times/\mathcal O_K^{\times3})^-
 \ \longrightarrow\ V^-\ \longrightarrow\ C_F\ \longrightarrow\ 0.$$

Taking minus parts is exact because two is invertible modulo three. Dirichlet's unit theorem gives dimension three for the full unit quotient in $K$, which has signature $(0,3)$ and contains $\zeta$. Its plus part is the unit quotient of $F$ by extension and norm, of dimension one. The minus unit dimension is therefore two. [Cohen and Morra, virtual units and unit ranks in §§2 and 5](https://arxiv.org/pdf/1003.1869)

At every prime of $K$ above three, $\pi$ is a uniformizer. Indeed a cubic field of fundamental discriminant is either unramified or at most tamely quadratically ramified at three. In the latter case its ramified local factor is quadratic. Its composite with $\mathbf Q_3(\zeta)$ has ramification index two, since a composite of quadratic extensions of $\mathbf Q_3$ has tame cyclic inertia of exponent at most two. This also shows $\zeta$ is not a cube in $K$, as a primitive ninth root has local ramification index six.

At the primes over three adjust a virtual unit by a cube to make its valuations zero there. Weak approximation permits simultaneous adjustment. Let $\lambda$ be the resulting residue map modulo cubes in $(\mathcal O_K/\pi^3)^\times$. It is independent of the adjustment. A local unit $u$ gives an unramified cubic Kummer extension, including the split case, exactly when its reduction modulo $\pi^3$ is a cube. For if $u/v^3=1+\pi^3a$, substitution of $1+\pi x$ into the cube equation gives $x^3-\pi x^2-x=a$. Its reduction is separable, so a root lifts in an unramified extension. Conversely, in an unramified extension containing a cube root, its residue already lies in the original residue field, where cubing is bijective. Divide it by a lift of that residue from the base. Cubing a unit congruent to one modulo $\pi$ yields one modulo $\pi^3$. Intersecting with the base field gives the asserted congruence. At other finite places a virtual unit gives an unramified extension by the usual tame unit criterion. [Algebraic cube identity in Lean](MirrorCupFibers.lean)

The minus residue space $W=((\mathcal O_K/\pi^3)^\times/((\mathcal O_K/\pi^3)^\times)^3)^-$ always has dimension three. The residue fields have total degree three over $\mathbf F_3$. Their multiplicative groups have orders prime to three. The principal units modulo $\pi^3$ have exponent three and two successive quotients isomorphic to $A=\mathcal O_K/\pi$ additively. On the first quotient $c$ acts as minus its action on $A$, and on the second it acts as its action on $A$. Thus their minus dimensions add to $\dim A=3$. The vector $\lambda(\zeta)$ is nonzero since $\zeta-1=\pi(1+\pi)/2$ has valuation one.

Pass to the plane $W/\langle\lambda(\zeta)\rangle$. Its dual has four lines. Let $m_F$ be the number of these lines whose linear functionals vanish on the entire projected image of $V^-$. In coordinates one can test the rows $(1,0),(0,1),(1,1),(1,-1)$. The result $m_F$ is independent of the coordinate choices and belongs to $\{0,1,4\}$.

The unramified Kummer classes in $V^-$ are the unramified cubic characters of $F$. Under Kummer descent, inversion on the radical and inversion on $\zeta$ cancel, so the descended cyclic cubic commutes with the quadratic involution. Unramifiedness descends and ascends because extension by a quadratic field preserves the order-three inertia test. By class field theory $\ker\lambda$ therefore has size $|\mathrm{Cl}(F)[3]|$. If the image in the plane has dimension $j$, the number of annihilating functionals, including zero, is $1+2m_F=3^{2-j}$. Since $\dim V^-=d_F+2$ and $\dim\operatorname{im}\lambda=j+1$,

$$3\,|\mathrm{Cl}(F)[3]|=|C_F|\,(1+2m_F).$$

Put $r=\operatorname{rank}_3\mathrm{Cl}(k)$. Gerth's theorem for this family gives $\operatorname{rank}_3\mathrm{Cl}(F)=r-1$. Thus the corrected value for **each** cubic of discriminant $D$ equals $3^r$. If the class of $I$ in $(\alpha)=I^3$ is trivial, the radical has a unit representative. There are at most three unramified unit classes including the identity, because the two-dimensional minus unit space contains the ramified class of $\zeta$. Consequently **at most one** of the cyclic cubic extensions over $F$ can arise from units. More precisely, let $e$ be the dimension of the unramified unit subspace and let $h$ be the rank of $C_F\to W/\lambda((\mathcal O_K^\times/\mathcal O_K^{\times3})^-)$. Then $e\in\{0,1\}$, $h\le1+e$, and the number of extensions is

$$e+3^e(3^{d_F-h}-1)/2.$$

For each nonzero ideal class in the kernel there are $3^e$ lifts. An extension identifies a lift and its inverse. [Gerth's theorem and the local field correspondence](CubicClassDescent.md#what-a-single-cubic-field-tells-us) · [Nonic count from the cubic extensions](NonicSecondMoment.md)

## Why the cubic fields over one discriminant are linked

Let $k^*=\mathbf Q(\sqrt{-3D})$ be the real mirror, of 3-class rank $s$. There is a bilinear pairing of the unramified cubic character spaces of $k$ and $k^*$ with values in $\mathbf F_3$. Represent a cubic field $F$ by the line spanned by an unramified character $\chi$ of $k$ under Hasse's correspondence. Then

$$d_F=s-\operatorname{rank}(\psi\mapsto B_D(\chi,\psi)).$$

The row has rank zero or one. If the entire pairing has rank $b$, exactly $(3^{r-b}-1)/2$ cubic fields have $d_F=s$. The others have $d_F=s-1$. Each of the $(3^b-1)/2$ nonzero directions in its image occurs for exactly $3^{r-b}$ cubic fields. This counts the kernel and the fibers of a linear map on vectors, then identifies each nonzero vector with its negative.

Here is the construction and proof. Put $B=kE$ and $X=\operatorname{Spec}\mathcal O_B$. Write $\tau$ for the involution fixing $E$ and changing $\sqrt D$ to $-\sqrt D$, and $c$ for the involution fixing $k$ and conjugating $E$. Inflate the two character spaces from their quadratic fields to $H^1(X,\mathbf F_3)$. The cup product of $\chi$ and $\psi$ transforms by the character of $E$, positive on $\tau$ and negative on $c$. Artin–Verdier duality identifies $H^2(X,\mathbf F_3)$ with the dual of the virtual units of $B$, naturally for field automorphisms. The part with this character has dimension one. Indeed its $\tau$-invariants descend to virtual units of $E$ by extension and norm, and $E$ has class number one and units generated modulo cubes by $\zeta$. Evaluation at the pair $(\zeta,0)$ identifies that part of $H^2$ with $\mathbf F_3$ after choosing an identification of its order-three values. This defines $B_D$. [Ahlqvist and Carlson, Corollary 2.15 and Proposition 1.1](https://arxiv.org/pdf/1803.08437)

Let $M/B$ be the cyclic cubic cover defined by $\chi$, put $Y=\operatorname{Spec}\mathcal O_M$, and write $\sigma$ for a generator of its group. The field $M$ is the composite of $E$ and the normal closure of $F$. The involution $c$ acts trivially on the normal closure, and $\tau$ can be lifted as the reflection fixing $F$. On $A=H^1(Y,\mathbf F_3)^{c=-}$, $\tau$ inverts $\sigma$. The $\sigma$-invariants of $A$ identify with the unramified character space of $k^*$. Indeed inflation–restriction from $B$ is an isomorphism on these minus parts, because $c$ acts trivially on the quotient group $\langle\sigma\rangle$ and hence on its cohomology. Among the quadratic components of the class group of $B$, the $c$-minus part comes from $k^*$, as $E$ has class number one. In particular $\tau$ acts negatively on $A^\sigma$. The $\tau$-fixed subspace of $A$ has dimension $d_F$, by extension and norm in $M/K$ of degree two.

Set $T=\sigma-\sigma^{-1}$. Then $T^3=0$, $\tau T=-T\tau$, $\ker T=A^\sigma$ and $\operatorname{im}T=(\sigma-1)A$. The map $T$ carries the $\tau$-fixed subspace bijectively to $\ker T\cap\operatorname{im}T$. It is injective there since $\tau$ acts negatively on its kernel. For fixed $a$, $T^2a$ is fixed and killed by $T$, hence zero. Conversely, for $Ta$ in $\ker T$, its preimage can be chosen as $(a+\tau a)/2$. [Lean proof of the image and uniqueness](MirrorCupFibers.lean)

An invariant character $\psi$ belongs to this intersection precisely when $\chi\smile\psi=0$. To see this, take the rank-two local system with action $(u,v)\mapsto(u+\chi(g)v,v)$. In its extension of two constant rank-one systems, the connecting map sends $\psi$ to $\chi\smile\psi$, up to sign. On $Y$ the coefficients become constant. Inflation–restriction again identifies the $c$-minus part of $H^1$ of this local system on $X$ with the $\sigma$-invariants after restriction to $Y$. Here the two $\langle\sigma\rangle$ cohomology terms have positive $c$-sign since the local system descends from $k$. A lift of $\psi$ therefore exists exactly when a first component $u\in A$ satisfies $(\sigma-1)u=\pm\psi$. This proves the rank formula.

The pairing can also be tested by ideals, independently of the wild residue matrix. Choose $t\in M^\times$ of norm $\zeta^{-1}$ to $B$. Such an element exists by the cyclic Hasse norm theorem, since units are local norms in an unramified extension. Choose a fractional ideal $I$ with $(t)=\sigma I/I$ by solving around each prime orbit. Ahlqvist and Carlson's formula at $(\zeta,0)$ gives $B_D(\chi,\psi)=\psi([N_{M/B}I])$, up to the choice of orientation. The relevant projection of this ideal class modulo cubes is its $k^*$ component. One can take $J/cJ$ for $J=N_{M/B}I$, which doubles that component and preserves the zero test and its projective direction. [Cup-product norm formula, Proposition 1.1](https://arxiv.org/pdf/1803.08437#page=2) · [Cyclic norm theorem](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

## A bounded weight with known mean

Write $q_F=1+2m_F$ and let $j_F$ equal one for a nonzero row of $B_D$, zero for a zero row. Set

$$g(F)=\frac{|C_F|(q_F-3^{j_F})}{|C_F|q_F-1}.$$

The formulas above give $|C_F|q_F=3^r$ and $|C_F|3^{j_F}=3^s$. Thus $g(F)=(3^r-3^s)/(3^r-1)$ and $0\le g(F)\le1$ by Scholz reflection. It vanishes whenever $q_F=1$. More explicitly, Scholz gives $s\le r\le s+1$. One way to see the rank inequality here is to descend the unramified characters of $k$ after adjoining $\zeta$. Their Kummer radicals are the $k^*$-character part of the virtual units of $B$, with the local condition at three. Before that condition this space has dimension $s+1$ by extension and norm from $k^*$ and Dirichlet's theorem. All virtual units of $k^*$ modulo cubes have negative quadratic sign, since their norm is a rational cube up to sign. The local condition imposes at most one equation. Indeed $B/E$ is unramified or split over three, so the $\tau$-negative part of $\mathcal O_B/\pi$ is one-dimensional. In the two successive unit layers the $c$-sign on that line reverses between layers. Exactly one layer contributes to the $k^*$-character part. [Scholz reflection and cubic field counts, Cohen, Rubinstein-Salzedo and Thorne](https://thornef.github.io/ohno-nakagawa3.pdf)

Summing over the $(3^r-1)/2$ cubic fields of a fixed discriminant cancels the denominator of $g(F)$. The sum is $(3^r-3^s)/2$, also when $r=0$, since then $s=0$. Divide the total by the number of cubic fields. The imaginary quadratic first moment tends to 2 and the paired real first moment tends to $4/3$, using the two local families below. Their difference divided by the imaginary first moment minus one tends to **$2/3$**. This also proves the mean on any fixed positive-density family defined by compatible local conditions on $D$. Through 10,000 the cubic sum was 818 and twice this sum agreed with the independent difference 1,636 across the full quadratic families. [Known first moments](https://arxiv.org/pdf/1401.5875#page=3) · [Lean limiting step](MirrorCupFibers.lean)

## The lower bound and the open mean

Let $\mathcal F(X)$ be the cubic fields in this family with $|D|\le X$ and $N(X)$ the number of imaginary quadratic discriminants in the range. Hasse counts $(3^r-1)/2$ cubics per discriminant, and Davenport–Heilbronn gives $|\mathcal F(X)|\sim N(X)/2$. If $m_F=0$, the correction identity says $r=d_F$. The pairing implies $d_F\le s$. Therefore at most $(3^s-1)/2$ cubics above any $D$ can have $m_F=0$.

As $D$ ranges, the real mirror discriminant is $-3D$ for $3\nmid D$ and $-D/3$ otherwise. Apart from $D=-3$, which supplies no cubic field, this gives two real quadratic families with cutoffs $3X$ and $X/3$, partitioned by ramification at three. In each the average of $3^s$ tends to $4/3$ by the Davenport–Heilbronn theorem with prescribed local conditions. Summing the preceding finite bound gives at most $N(X)/6+o(N(X))$ cubics with $m_F=0$. Thus at least $2/3$ in lower limiting proportion have multiplier at least three. On each of them $|C_F|(1+2m_F)-|C_F|\ge2$, proving the lower bound $4/3$ for the mean difference. The same argument works with any fixed compatible local conditions imposed on the quadratic discriminants, by twisting those local conditions by $-3$. [Bhargava and Varma, Corollary 4](https://arxiv.org/pdf/1401.5875#page=3)

Each cubic base has $(|\mathrm{Cl}(F)[3]|-1)/2$ unramified cyclic cubic extensions. The first missing moment asks that their total divided by $N(X)$ tend to $1/12$. The correction identity and the cubic count now turn this into exactly

$$\frac{1}{|\mathcal F(X)|}\sum_{F\in\mathcal F(X)} |C_F|\,(1+2m_F)\longrightarrow 4.$$

There is no generator-height limit to take. The lower bound controls how often the local correction is required. Estimating the size of $C_F$ jointly with this correction across discriminants is still necessary. Counting cubic extensions by a growing *relative* discriminant over a fixed base does not give this conductor-one average over varying bases. The full conjecture also requires other target groups and odd primes. [Earlier moment equivalence](NonicSecondMoment.md#counting-the-fields-with-one-discriminant) · [Fixed-base relative-discriminant results of Cohen and Morra](https://arxiv.org/abs/1003.1869)

## Checks at individual discriminants

| $D$ | Imaginary rank $r$ | Real mirror rank $s$ | Pairing rank $b$ | Cubic fields giving the zero row | Distinct nonzero directions, with multiplicity |
|---:|---:|---:|---:|---:|---|
| $-687$ | 1 | 1 | 1 | 0 | One, once |
| $-3299$ | 2 | 1 | 1 | 1 | One, three times |
| $-4027$ | 2 | 1 | 1 | 1 | One, three times |
| $-34603$ | 2 | 2 | 2 | 0 | Four, once each |

The direct norm-ideal calculation verified these thirteen rows against the independent sextic class groups. At $D=-4027$ the zero row belongs to $x^3-x^2+7x+8$. At $D=-3321607$ a separate certified sextic calculation checked all thirteen cubic fields. One had minus rank two and the other twelve had minus rank one. Twelve of the 52 nonic extensions there arose from units. The four directions and their multiplicities at this last discriminant follow from the pairing theorem; the program does not compute its thirteen degree-twelve norm equations.

The complete scan through 10,000 used all 1,062 cubic fields above the 1,041 negative fundamental discriminants in that range admitting cubic fields. Of these cubics, 62 had $m_F=0$, 979 had $m_F=1$, and 21 had $m_F=4$. The corrected value agreed with the independent imaginary quadratic 3-rank for every field. The six Lean declarations cover the wild identity, the four projective normals, the reflection linear algebra and the limiting arithmetic. The number-field arguments are given above as written proofs. [Exact computation and assertions](check-mirror-cup-fibers.gp) · [Lean declarations](MirrorCupFibers.lean) · [Activity draft](MirrorCupFibersActivity.txt)
