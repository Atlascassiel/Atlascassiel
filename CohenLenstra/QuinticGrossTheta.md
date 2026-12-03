# What one elliptic descent can tell us about the 5-class group

Two prime discriminants give the same class number and the same two level 11 theta coefficients. At $D=-432323$ the 5-class group is cyclic of order 25. At $D=-449003$ it is $C_5\times C_5$. Both elliptic twists have analytic rank zero, and their normalized central modular symbols agree exactly. A descent of level 25 on the elliptic curve distinguishes these two fields. [Exact arithmetic checks](check-quintic-gross-theta.gp)

The distinction extends to a family. Let $D<0$ be a fundamental discriminant such that 5 is inert and 11 is inert or ramified in $K=\mathbf Q(\sqrt D)$. Let $h$ be its class number and $m$ the integer obtained from the two ternary quadratic forms below. Suppose $25\parallel h$ and $m\ne0$. Here $25\parallel h$ means that 25 divides $h$ and 125 does not. Put $\nu=v_5(|m|)$. The **entire** 5-class group is $C_5^2$ precisely when the natural map
$$
\operatorname{Sel}_{5^\nu}(X_0(11)^D/\mathbf Q)
\longrightarrow \operatorname{Sel}_{5}(X_0(11)^D/\mathbf Q)
$$
has zero image. This uses the elliptic curve's usual Selmer groups, which encode multiplication on the curve. The level comes from a computable integer and can vary with the field. The separate test using unramified class-group lifts applies also at $m=0$ and outside these local conditions. [Unramified lift criterion](QuinticLiftFiltration.md)

The signed coefficient is provably odd on a family whose counting function is asymptotic to a positive constant times $X/(\log X)^{2/3}$. Among eligible prime discriminants, the odd coefficients have relative density two thirds. [Parity criterion, asymptotic proof and counts](QuinticThetaParity.md)

For any fixed power of two, a nonzero residue detects only a zero-density set of fields in this local family. The proof gives the same logarithmic exponent $2/3$ at every fixed precision. [Modular-symbol divisibility, proof and numerical example](QuinticThetaParity.md#what-any-fixed-power-of-two-can-detect)

## The two integer coefficients

Write $n=|D|$. Let $a$ be half the number of integer triples solving $x^2+11y^2+11z^2=n$ with $x\equiv y\bmod 2$. Let $b$ be half the number solving $x^2+11y^2+33z^2=3n$ with $x\equiv y\bmod3$ and $y\equiv z\bmod2$. Set $m=b-a$. These are Gross's two maximal-order theta coefficients and their signed difference. If $\epsilon=(D/11)$ and $u=\#\mathcal O_K^\times/2$, Gross's Eisenstein identity gives
$$
u(3a+2b)=3(1-\epsilon)h .
$$
The factor $u$ is one except at $D=-3,-4$, where it is three and two respectively. All the factors relating $3a+2b$ and $h$ are 5-adic units on our family. Gross also proved that $m$ is divisible by five exactly when $h$ is. [Gross, equations (1.8), (12.11), (13.7) and (13.8)](https://wstein.org/papers/bib/Gross-Heights_and_the_Special_Values_of_L-series.pdf#page=67)

There is a higher divisibility test. If $r$ is the number of cyclic factors of the 5-primary class group, then
$$
5^r\mid m .
$$
This includes zero coefficients. In particular, if $5\parallel m$, the 5-class group is cyclic of order $5^{v_5(h)}$. If the actual group has rank $r\ge1$, each of $a,b$ is divisible by $5^{r-1}$. Indeed $5^r$ divides both $3a+2b$ and $b-a$. Subtract twice the second expression from the first to get $5a$, or add three times the second to get $5b$.

## Why the theta coefficient determines the descent level

Let $E=X_0(11)$ in its minimal model $y^2+y=x^3-x^2-10x-20$. For 11 inert or ramified the local descent calculation gives $\dim_{\mathbf F_5}\operatorname{Sel}_5(E^D/\mathbf Q)=2r$. Its two summands come from unramified characters and elements whose valuations are multiples of five. The nonsplit prime 11 imposes no further condition on the minus part over $K$. This calculation uses the split Galois module $E[5]=\mathbf Z/5\oplus\mu_5$ and the local conditions in Fisher's conductor 11 descent. [Full local argument](QuinticSelmerObstruction.md#why-two-local-spaces-must-match) · [Fisher, Proposition 2.1](https://www.dpmms.cam.ac.uk/~taf1000/papers/desc11.pdf#page=7)

For $m\ne0$, Gross's special-value formula gives $L(E^D,1)\ne0$. The rank-zero theorem of Gross–Zagier and Kolyvagin gives rational rank zero and finite Tate–Shafarevich group $\Sha(E^D/\mathbf Q)$. This group measures the failure of locally soluble elliptic torsors to have rational points. The quadratic twisting character $\psi$ is nontrivial and unramified at 5. The character of the twisted rational isogeny kernel is $\psi$, distinct locally from both the trivial character and the mod-5 cyclotomic character. The curve has good reduction there. Thus Theorem D of Castella, Grossi and Skinner proves the 5-part of the rank-zero Birch–Swinnerton-Dyer formula for this twist. The two local characters on $E^D[5]$ also show that the rational 5-torsion vanishes. [Castella, Grossi and Skinner, Theorems A and D and the conductor 11 example](https://web.math.ucsb.edu/~castella/Mazur.pdf#page=5)

Here the normalization gives exactly
$$
v_5\bigl(\#\Sha(E^D/\mathbf Q)\bigr)=2\nu .
$$
To see this without assuming a period convention, compare with $D=-3$. There $m=1$, the class number is one, and the 5-Selmer group is zero. In Gross's formula for $L(E,1)L(E^D,1)$, multiplying by $\sqrt{|D|}$ gives the same constant times $m^2$ for every inert 11 and twice that constant for ramified 11. For negative twists, $\sqrt{|D|}\,\Omega_{E^D}$ differs from the corresponding period at $-3$ times $\sqrt3$ by a rational 5-adic unit. The change between a squarefree parameter and a fundamental discriminant contributes at most a factor of two, and both minimal differentials are units at 5. At inert 11 the twist has nonsplit multiplicative reduction of type $I_5$ with component number one. At ramified 11 the reduction is additive. At the remaining bad primes a twist of good reduction has additive reduction. Each of these additive component numbers is at most four. This accounts for every factor in the 5-adic comparison. [Gross, §13](https://wstein.org/papers/bib/Gross-Heights_and_the_Special_Values_of_L-series.pdf#page=67) · [Pal, periods of quadratic twists, Theorem 3.2](https://www.math.fsu.edu/~aluffi/archive/paper395.pdf#page=7)

The Cassels–Tate pairing is nondegenerate and alternating on this finite 5-primary group, so it is $B\times B$ for a finite abelian 5-group $B$. The Kummer exact sequence identifies $\operatorname{Sel}_5(E^D)$ with $\Sha(E^D)[5]$. It follows that $B$ has exactly $r$ cyclic factors and order $5^\nu$. Their positive exponents sum to $\nu$, so $r\le\nu$. This proves the higher divisibility when $m\ne0$. When $m=0$ it holds directly. [Poonen and Stoll, Theorem 8 and Corollary 9](https://math.mit.edu/~poonen/papers/sha.pdf)

At every level $5^k$ the rational points contribute zero to the Kummer sequence. The map to the level-five group acts by $5^{k-1}$ on $\Sha[5^k]$. Its image is nonzero exactly when some cyclic factor of $B$ has order at least $5^k$. For $\nu>0$ a factor reaches $5^\nu$ exactly when it is the only factor. This proves a more general result. At $m\ne0$ and $5\mid h$, the entire 5-class group is cyclic exactly when the map from level $5^\nu$ has nonzero image. For $25\parallel h$, the two possible groups are $C_{25}$ and $C_5^2$, which proves the stated criterion. [Lean proof of the finite-group implications](QuinticGrossTheta.lean)

## Four prime discriminants

All four twists have rank zero, both 5 and 11 inert, and rational torsion of order prime to five. Let $F_2$ denote the level-two unramified class-group lift space from the earlier proof. Let $J_2$ denote the image of the ordinary elliptic 25-Selmer group in the 5-Selmer group. Dimensions in the last two columns are over $\mathbf F_5$.

| $D$ | $h$ | $(a,b)$ | $m$ | 5-class group | $\Sha[5^\infty]$ | $\dim F_2$ | $\dim J_2$ |
|---:|---:|---:|---:|---|---|---:|---:|
| $-2887$ | 25 | $(28,33)$ | 5 | $C_{25}$ | $C_5^2$ | 2 | 0 |
| $-37987$ | 35 | $(32,57)$ | 25 | $C_5$ | $C_{25}^2$ | 0 | 2 |
| $-432323$ | 175 | $(200,225)$ | 25 | $C_{25}$ | $C_{25}^2$ | 2 | 2 |
| $-449003$ | 175 | $(200,225)$ | 25 | $C_5^2$ | $C_5^4$ | 0 | 0 |

The first two rows disprove a uniform inclusion between the two lift spaces in either direction. The last two show exactly what the untwisted counts lose. Both have $\#\Sha[5^\infty]=625$. One has two factors of order 25. The other has four factors of order five. The group structures here follow from the proved order formula, the independently certified class rank, and the pairing. The computations also evaluated the level 11 minus modular symbol directly, summing it against each primitive quadratic character. Relative to the sum at $-3$ the four exact values are $25,625,625,625$. This checks the central values by a calculation independent of the ternary forms. [Reproduce the class groups, local data, four modular symbols and norm counts](check-quintic-gross-theta.gp) · [PARI modular symbols](https://pari.math.u-bordeaux.fr/dochtml/html/Modular_symbols.html#msfromell)

## Counts and the remaining conjecture

Through 100,000 there are 30,392 negative fundamental discriminants. Of these, 6,865 meet the local conditions. The calculation independently counted primitive reduced binary forms for the class numbers and certified the groups in all 1,477 nontrivial cases. Of the 202 fields where $25\parallel h$, the theta divisibility test rules out 117 for $C_5^2$. Exactly three have that group. All three have $m=0$.

A second integer enumeration went through two million. Of 137,205 eligible fields, 218 have $25\parallel h$ and $m$ a **nonzero** multiple of 25. Every one has $v_5(|m|)=2$. Direct class-group certificates give 173 cyclic groups and 45 elementary groups. There are 206 unordered pairs consisting of one field of each type with identical $(\epsilon,a,b,h)$. To reproduce the complete search, pipe the output of `node search-quintic-gross-theta.mjs 2000000 --pari` to `gp -q`. [Integer search with all candidate certificates](search-quintic-gross-theta.mjs)

The local conditions alone hold in a fraction $65/288$ of imaginary quadratic fields. The proportions for inert 5 and nonsplit 11 are $5/12$ and $13/24$ and multiply by the squarefree count in residue classes at these two primes. The single elliptic descent also requires $m\ne0$. The outstanding estimate is the limiting frequency of the joint class-group event, including the zero coefficients and the other local splitting types. The counts above establish finite examples and a restricted criterion. The registered conjecture asks for the unrestricted limiting law for every odd prime and every finite abelian group of prime-power order. [Exact statement and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Unrestricted three-quotient bounds](QuinticLiftFiltration.md#three-arithmetic-estimates-that-would-give-positive-density)

Syxtek (GitHub account Atlascassiel) combined the published results above and checked the examples. Gross supplied the theta and central-value formulas and attributed the resulting special-value congruence to Mazur. Fisher supplied the conductor 11 descent. Castella, Grossi and Skinner proved the version of the 5-part of the rank-zero formula used here and credited Greenberg and Vatsal with the earlier rank-zero result under a parity condition. Our twisting character is odd and unramified at five. Cassels supplied the alternating pairing. The public checkpoint records the separate site contributions by perturbedmuffin and xor2k. [Castella, Grossi and Skinner, Remark 1.2.1](https://web.math.ucsb.edu/~castella/Mazur.pdf#page=5) · [Contributors and registered submissions](Resume.md) · [Activity draft and checked snippets](QuinticGrossThetaActivity.txt)
