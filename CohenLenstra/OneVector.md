# One shortest vector for the second moment at 3

I next [counted the cyclic subgroups passing the three norm congruences](SubgroupCount.md), including primes dividing the leading coefficient.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I obtain an unweighted count with one candidate up to sign per cyclic subgroup.** It uses all prime powers of the determinant. It needs no estimate for a sum over competing vectors in the same lattice. If the shortest pair fails the integer tests, that subgroup contributes zero.

Here is one choice of parameters. Take $X=B^4$, with $B$ a large positive real, and $R=B$. Let $N(X,R)$ be [the integer count below](#the-integer-count), counting both signs. I get the equivalence
$$
 \boxed{\quad
 \operatorname{mean}_{X\le |D|<2X}\big|\mathrm{Cl}(D)[3]\big|^2\longrightarrow 6
 \quad\Longleftrightarrow\quad
 \frac{N(B^4,B)}{B^7}\longrightarrow\frac{648}{\pi^5} .
 \quad}
 \tag{1}
$$
All discriminants in the mean are negative and fundamental. The right side involves integer quadruples, finite cyclic subgroups, shortest vectors in three dimensions and arithmetic tests. It uses no class-group calculation. **I have not proved that limit.** Even this second moment would be just one statistic of the [full Sylow conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture). A limiting distribution alone need not imply convergence of unbounded moments.

[Successful and failed examples](#examples-and-checks) · [Nine Lean lemmas](OneVector.lean) · [Exact computation](check-one-vector.py) · [Results](OneVectorCheck.json)

This is a written proof for independent review. I use the coordinates of Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17), and the [integer reconstruction](RankTwoReconstruction.md). The separation proof below constructs a quadratic form directly. The comparison is relative to the actual number of triples of classes, so it does not use a second-moment bound. This is another route to the moment studied with [primitive frequencies](RayProjection.md). It gives no estimate of the individual signed shells there.

## The integer count

The following larger parameter range gives the same comparison. Let
$$
 X^{1/6}\le R\le \sqrt X/5,\qquad
 \varepsilon=X^{1/12}/\sqrt R .
$$
The approximation is useful when $\varepsilon\log X\to 0$. For example one can take $R=X^{1/6}(\log X)^4$.

1. Enumerate $Q=(v,a,b,c)\in\mathbb Z^4$ with $v>0$, $abc\ne0$,
$$
 \|Q\|_\infty\le 3R^{3/2}X^{1/4},\qquad
 m=abc-v^3,\quad M=|m|>15R^3 X .
 \tag{2}
$$
Write $q=(a,b,c)$. Indices $i,j,k$ in the triples below run cyclically through $1,2,3$.

2. For each cyclic subgroup $H$ of $(\mathbb Z/M)^3$, form the lattice
$$
 \Lambda_H=\{x\in\mathbb Z^3:x\bmod M\in H\}.
$$
One can skip $H$ unless $q_i t_jt_k-vt_i^2=0\bmod M$ for a generator $t$ and every $i$. These homogeneous tests are independent of the generator. For an explicit enumeration choose $g\mid M$, take primitive triples modulo $M/g$ up to scalar units, and multiply them by $g$ modulo $M$. Primitive means that the three entries and the modulus have gcd one. This lists each subgroup of order $M/g$ once because its generators are related by units modulo its order. The zero subgroup may be skipped. At a prime $p\parallel M$ with $p\nmid v$, any nonzero local generator passing the tests has three unit coordinates. Normalizing the first to 1 gives $(1,l,v/(al))$ with $al^3=b\bmod p$. The enumeration also covers other primes.

3. Find **one** nonzero vector $n=(x,y,z)$ of least maximum norm in $\Lambda_H$. A tie may be settled arbitrarily. Require its residue to generate $H$, all coordinates nonzero and $\|n\|_\infty\le 3R^2\sqrt X$.

4. Use the following part of [the reconstruction test](RankTwoReconstruction.md#the-integer-test). Put
$$
\begin{aligned}
 Y_i&=(q_i n_j n_k-vn_i^2)/m,\qquad h=xyz,\\
 S&=bcx^3+acy^3+abz^3,\qquad
 T=c(xy)^3+b(xz)^3+a(yz)^3,\\
 D&=(S^2-6v^2hS-4mT+3vh^2(4abc-v^3))/m^4 .
\end{aligned}
$$
Require $D=-d$ a fundamental discriminant, $X\le d<2X$, and
$$
 Y_i\in\mathbb Z,\qquad R\sqrt d/2\le Y_i<R\sqrt d .
 \tag{3}
$$
Require $r_i=\gcd(Y_i,|q_i|)$ squarefree, $r_i\mid d$, and $\gcd(Y_i/r_i,d)=1$. There is no reduction condition on an ideal and no exclusion of repeated classes.

5. Add **two** for a success. All tests are unchanged by negating $n$. The [separation argument](#why-one-vector-suffices) shows that if any vector with generating residue passes, it and its negative are the only shortest vectors. Thus this rule also works when a search returns just one minimizer.

This is a finite description. Enumerating all subgroups for every $Q$ could be expensive. A small number of successful vectors per subgroup does not bound the number of subgroups.

## How the count records ideal classes

Fix $D=-d<-4$. Write $T_D=|\mathrm{Cl}(D)[3]|$. The group $\mathrm{Cl}(D)[3]$ consists of ideal classes whose cube is the identity. There are exactly
$$
 (T_D-1)(T_D-2)
 \tag{4}
$$
ordered triples of nonidentity classes $C_i$ in this group with product one. After fixing $C_1$, exclude the identity and $C_1^{-1}$ for $C_2$. Then $C_3$ is determined. This also gives zero for the trivial group. The triples with three equal entries contribute $T_D-1$.

Take primitive integral ideals $I_i$ in these classes with norms $Y_i$ in (3). Primitive means not divisible by a rational integer larger than one. Choose generators
$$
 I_i^3=(\alpha_i),\qquad I_1 I_2 I_3=(\beta),\qquad
 \alpha_1\alpha_2\alpha_3=\beta^3,\qquad
 \alpha_i=(w_i+q_i\sqrt D)/2,\quad\beta=(u+v\sqrt D)/2 .
$$
When $\beta$ is nonreal there is one sign with $v>0$, followed by four compatible sign choices for the $\alpha_i$. A rational $\alpha_i$ would imply $I_i=\overline I_i$, impossible for a nonidentity class of order three. Let $P=Y_1Y_2Y_3$ and put
$$
 \gamma_i=\frac{\beta\overline{\alpha_i}}{Y_i}
      =\frac{t_i+n_i\sqrt D}{2},\qquad
 n_i=\frac{vw_i-uq_i}{2Y_i}.
 \tag{5}
$$
The element $\gamma_i$ is integral since $I_i\overline I_i=(Y_i)$ divides the numerator ideal. In particular $t_i,n_i$ are integers. Norms give $|\alpha_i|=Y_i^{3/2}$, $|\beta|=\sqrt P$ and $|\gamma_i|=\sqrt{P Y_i}$ in the complex embedding. These imply the two upper bounds on $Q,n$ used in the test.

For $vmxyz\ne0$ the [forward calculation](RankTwoReconstruction.md#from-a-plane-back-to-the-integers) gives exactly the formulas for $Y_i,D$ above. Its algebra uses the generator relations and allows equal classes. Conversely the [trace identities](RankTwoReconstruction.md#reconstruct-the-generators) reconstruct
$$
 u=(vS-h(2abc+v^3))/m^2,\qquad w_i=(2Y_i n_i+u q_i)/v .
$$
The [primitive ideal step](RankTwoReconstruction.md#reconstruct-the-primitive-ideals) gives unique $I_i$ from the three tests at $r_i$. Taking cubes of ideals gives $I_1 I_2 I_3=(\beta)$. No class is principal. Indeed $1<Y_i<R\sqrt d\le d/5$, whereas a nonreal generator has norm at least $d/4$ and a primitive rational generator has norm one. This proves the correspondence before choosing the shortest pair. This correspondence includes the triples of equal classes.

## Why one vector suffices

Here is a statement without asymptotic notation. For any nondegenerate triple satisfying the reconstruction conditions with fundamental $D$, put $Y_*=\max_i Y_i$. Then
$$
 \boxed{\quad M>3Y_*\|n\|_\infty
 \quad\Longrightarrow\quad
 \text{the shortest nonzero vectors of }\mathbb Z n+M\mathbb Z^3
 \text{ are exactly }n,-n.\quad}
 \tag{6}
$$
By (3), $3Y_*\|n\|_\infty\le9\sqrt2 R^3 X<15R^3 X$. The subgroup generated by the residue of $n$ has precisely this lattice as its inverse image.

**Construct an integral squared length.** In (5), $|\gamma_i|^2=P Y_i$ and $\gamma_1\gamma_2\gamma_3=P^2$. Take complex numbers $L_i$ with
$$
 |L_i|^2=Y_jY_k,\qquad L_j\overline L_k=\gamma_i .
$$
For example take $L_1=\sqrt{Y_2Y_3}$, $L_2=\overline{\gamma_3}/L_1$, $L_3=\gamma_2/L_1$. The two identities for the $\gamma_i$ give the remaining equations. Define $A(x)=\sum_i x_i L_i$ for real $x=(x_1,x_2,x_3)$. We have
$$
 |A(x)|^2=\sum_{i=1}^3 (Y_jY_k x_i^2+t_i x_jx_k).
 \tag{7}
$$
In particular the squared length is integral on $\mathbb Z^3$. Every nonzero image there has length at least one.

View the $L_i$ as three columns of a real two-row matrix. Its cyclic minors are $-\operatorname{Im}(\gamma_i)=-n_i\sqrt d/2$. Thus its rank is two and the kernel is the real line through $n$. This is the step that ties the integral squared length to the actual lattice.

**Separate different directions.** Write $x=b n+M e$ with $b\in\mathbb Z$, $e\in\mathbb Z^3$. If $A(x)\ne0$ then
$$
 M\le M|A(e)|=|A(x)|\le3Y_*\|x\|_\infty.
$$
Under (6), no such $x$ is as short as $n$.

**Separate multiples on the same line.** Let $g=\gcd(x_0,y_0,z_0)$ for $n=(x_0,y_0,z_0)$. The degree-six formula for $D$ gives $g^6\mid M^4 d$. At each prime, $6\nu_p(g)\le4\nu_p(M)+3$ by fundamentality, so $g\mid M$. Every coordinate of $x$ is therefore divisible by $g$. If $A(x)=0$, the integer vector $x/g$ is parallel to the primitive integer vector $n/g$. Bézout gives $x\in\mathbb Z n$. This proves (6). It also gives $|H|=M/g$ and $[\mathbb Z^3:\Lambda_H]=gM^2$.

## Counting representatives in one class

Use an inverse ideal $J$ for a nonidentity class killed by three. Elements $\xi\in J$ give integral ideals $(\xi)J^{-1}$ in this class. Primitive elements modulo sign correspond exactly to primitive ideals, since the only units are the two signs. As in [the area-one normalization](RadialIdeals.md#one-unit-of-weight-for-every-class), divide $J\subset\mathbb C$ by the square root of its covolume $N(J)\sqrt d/2$. Squared lengths are then $2Y/\sqrt d$, so (3) is the annulus $R\le |z|^2<2R$.

The shortest length $\lambda$ in this area-one lattice satisfies $\lambda\gg X^{-1/12}$. Indeed the cube of any represented ideal has a nonreal generator, giving $Y^3\ge d/4$. Also $\lambda\ll1$ by area. In any angular interval of length $l$ modulo $\pi$ the number of primitive rays in the annulus is
$$
 \frac{3R}{\pi}\frac{l}{\pi}
 +O\left(\frac{\sqrt R}{\lambda}\log(2+\sqrt R/\lambda)\right)
 =\frac{3R}{\pi}\frac{l}{\pi}+O(R\varepsilon\log X).
 \tag{8}
$$
The bound is uniform in the interval and its rotation.

For detail, at linear scale $s$ the count of all points in the corresponding annular sector differs from its area by $O(1+s/\lambda)$. A shortest vector extends to a basis. Reduce the projection of the second vector onto the first to at most $\lambda/2$ in absolute value. Its perpendicular height is $1/\lambda$, so the cell diameter is $O(1/\lambda)$. For $s\ge1/\lambda$ the boundary cells lie within this distance of finitely many segments and arcs of total length $O(s)$, giving the bound. For $s<1/\lambda$ only boundedly many parallel rows with spacing $1/\lambda$ meet the sector, each with $O(1+s/\lambda)$ points. Its area is $O(s/\lambda)$.

Use one angular half-plane for signs. The initial sector has area $lR/2$. Apply Möbius inversion with $s=\sqrt R/k$ up to $k\le\sqrt{2R}/\lambda$. Beyond this bound there are no points. Extending the area series to infinity costs $O(\sqrt R\,\lambda)$ and gives density $1/\zeta(2)=6/\pi^2$. This proves (8), also for either choice of endpoints.

## Removing small determinants without a weight

Fix an ordered triple of the classes in (4). The three ideal elements can be chosen independently, even when the classes agree. After constant rotations of their arguments $\theta_i$ we can take
$$
 \arg\alpha_i=3\theta_i,\qquad
 \arg\beta=\theta_1+\theta_2+\theta_3=S_0 .
$$
Indeed choose constant generators of $J_i^{-3}$ and $(\prod J_i)^{-1}$ with the compatible product relation. Divide the first three phases by three. The remaining ambiguity in their sum is a multiple of $2\pi/3$, removable by changing one chosen third. Multiplication by $\xi_i^3$ and $\prod\xi_i$ then gives the assertion. We may reverse one $\xi_i$ to arrange $v>0$ when $v\ne0$. The conditions on absolute values and on zeros below are invariant under $\theta_i\mapsto\theta_i+\pi$, and under the four compatible changes of generator signs.

Put
$$
 p=\prod_i\sin(3\theta_i),\qquad
 h=p-\sin^3 S_0,\qquad
 |m|=\frac{8P^{3/2}}{d^{3/2}}\,|h|.
 \tag{9}
$$
The coefficient in front of $|h|$ is at least $R^{9/2}d^{3/4}/(2\sqrt2)$. Consequently $M\le15R^3 X$ implies $|h|\le30\sqrt2\,\varepsilon^3$.

**Sublevel estimate.** Uniformly in $\theta_2,\theta_3$, the set $|h|\le t$ in the first angle has length $O(t^{1/3})$ and boundedly many intervals for $t>0$. To see this write $x=\theta_1$, $c=\theta_2+\theta_3$. The third harmonics cancel in
$$
 h(x+s)+h(x-s)-2\cos(3s)h(x)
 =-\tfrac32(\cos s-\cos(3s))\sin(x+c).
 \tag{10}
$$
On a subinterval of length $l\le1$ of the set, take $s=l/4$ and let $x$ run through its quarter and three-quarter points. At least one of the two values of $|\sin(x+c)|$ is at least $|\sin(l/2)|/2$ by the sine subtraction formula. Since $\cos s-\cos(3s)=2\sin(2s)\sin s$, the right side there has size $\gg l^3$. The left side is at most $4t$. Each of $h=t$ and $h=-t$ has at most six roots in a full period, since the first harmonic is nonzero and the degree is three. Splitting intervals into lengths at most one proves the estimate.

For fixed $\theta_2,\theta_3$ the conditions $v=0$ and $n_i=0$ are respectively $\sin S_0=0$ and $\sin(S_0-3\theta_i)=0$. Together they remove only boundedly many first angles. By (8) and (10) the total number of first ideals lost to these zeros and small determinants is $O(R\varepsilon\log X)$, uniformly in the other two ideals. The other rows have $O(R)$ choices each. This last bound also follows directly from the sector count for all points, since $\sqrt R/\lambda\ll R$.

Thus the number of acceptable triples of ideals for each ordered class triple is
$$
 (3R/\pi)^3+O(R^3\varepsilon\log X).
 \tag{11}
$$
Here the product estimate follows by telescoping the three factors, using the $O(R)$ upper bound. No assertion about the distribution of the ideal classes as the field varies is needed.

## Normalization and remaining problem

Let $A(X)=\sum_{X\le |D|<2X}(T_D-1)(T_D-2)$ over negative fundamental discriminants. By the four generator signs, (6) and (11),
$$
 \boxed{\displaystyle
 \left|N(X,R)-\frac{108}{\pi^3}R^3 A(X)\right|
 \ll R^3\varepsilon\log X\,A(X).}
 \tag{12}
$$
Both signs of the shortest vector were already counted by the ordered class and generator data. There is no further factor of two.

Squarefree counting gives $3X/\pi^2+o(X)$ discriminants in the window. For detail, among positive squarefree integers each of the residues $1,2,3\bmod4$ has density $2/\pi^2$ by Möbius inversion over odd squares. Take $d\equiv3\bmod4$ squarefree or $d=4d'$ with $d'$ squarefree in residues 1 or 2. The [Davenport–Heilbronn first moment, stated in Bhargava and Varma, Theorem 1(a)](https://arxiv.org/pdf/1401.5875#page=1) gives mean $T_D\to2$ by differencing. The mean of $(T_D-1)(T_D-2)=T_D^2-3T_D+2$ therefore tends to 2 exactly when the second moment tends to 6. This makes the target $A(X)/X\to6/\pi^2$.

If $\varepsilon\log X\to0$, (12) bounds $N/(XR^3)$ between $(108/\pi^3\pm o(1))A(X)/X$. Thus the two limits imply each other, including in the direction where no a priori upper bound for $A(X)/X$ is given. This proves (1) and its version with $N(X,R)/(XR^3)$ in the larger range. With $R=X^{1/6}(\log X)^4$ the relative error in (12) is $O(1/\log X)$.

### A second check with a determinant weight

One may instead count each accepted sign with weight
$$
 W=\frac{m^2d^3}{64P^3}=h^2 .
$$
The angular mean of this weight equals $3/8$. Indeed for three independent uniform angles on a full period the expectations of $p^2$, $p\sin^3 S_0$ and $\sin^6 S_0$ are $1/8$, $1/32$ and $5/16$. For the middle one, the first harmonic of $\sin^3 S_0$ integrates to zero against $p$. The remaining term is $-\sin(3S_0)/4$, whose product with $p$ has mean $1/32$ by the sine addition formula. The square is periodic modulo $\pi$ in each angle. Partial summation in each coordinate of (8) applies since the angular derivatives are uniformly bounded. The excluded triples were already bounded in (11) and $0\le W\le4$. Consequently the weighted version of (12) has its leading coefficient multiplied by $3/8$. The weighted target is $243/\pi^5$. For $R=B$, the Lean lemma **small_weight** also gives the elementary estimate $W\le14400/B$ when $M\le15B^7$, using just $P\ge B^9/8$ and $d\le 2B^4$.

### What remains to be estimated

Prove or refute the limit in (1). Specifically, one needs the number of cyclic subgroups passing the generator, shortest vector, fundamental discriminant and row conditions, summed over the actual quadruples $Q$. With $R=B$, the target for **subgroups counted once** is $324 B^7/\pi^5$ to leading order. A continuous volume or a count of all subgroups without the shortest-vector test does not establish this. The rule in (6) controls multiplicity after the determinant cut. It says nothing about how often a subgroup supplies a success.

## Examples and checks

At $B=R=7$ and $D=-3299$ take
$$
 Q=(241,9,221,221),\quad n=(4240,-3144,-3144),\qquad
 (Y_1,Y_2,Y_3)=(313,393,393).
$$
Here $M=13557952>15\cdot7^7=12353145$, $g=8$. Starting from the residue $(156880,13441624,13441624)=37n\bmod M$ the solver returns precisely $\pm n$. In this example $n$ is primitive in its own lattice despite its common divisor in the ambient integers.

At the same discriminant, $Q=(49,63,63,175)$ and $n=(1729,1729,2653)$ give $M=576926$. The separation hypothesis fails. The same lattice has a shorter pair $\pm(1358,1358,-252)$. Dropping the determinant cut and keeping only the shortest pair would miss this representation.

Run `python -I -B check-one-vector.py` in the CohenLenstra directory with the adjacent arithmetic scripts and assertions enabled. The test constructs ideals before using the seven integers. It checks the reconstruction identities, the entries and null vector of (7), content, the bound on the weight, and the angular integral by exact Laurent coefficients. For each nondegenerate triple it gives the lattice solver just $M$ and a unit multiple of $n$ modulo $M$. Integer row operations produce a basis. The Lenstra–Lenstra–Lovász (LLL) algorithm shortens that basis using exact rational arithmetic. Cramer's rule then bounds the coefficients for an exhaustive search of the entire cube up to the length of the shortest basis vector, including ties.

| Check | $D=-3299$ | $D=-45131$ |
|---|---:|---:|
| $B=R$ | 7 | 14 |
| Triples of ideals tested | 2,210 | 15,850 |
| Nondegenerate triples sent to the solver | 2,181 | 15,799 |
| Of these with $g>1$ | 895 | 5,821 |
| Satisfying (6) | 1,067 | 10,000 |
| Satisfying the stronger cut (2) | 24 | 534 |
| Failures of shortest-pair recovery under (6) | 0 | 0 |
| Failures outside (6) | 201 | 751 |

Each field has 56 ordered class triples in (4), of which eight have all entries equal. The test uses one representative per orbit under permutation and simultaneous inversion. It enumerates the ideal choices for all eight representative triples per field and one compatible choice of generator signs. Permutations and sign changes preserve the separation test. The two fields test the separation argument only. Their counts do not estimate the limit in (1).

[Lean source](OneVector.lean) was checked with Lean 4.33.1 and the original import at formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It verifies the two minor identities, the kernel relations, the integral-form expansion, the length gap from integrality, separation under that gap, the Bézout step, the finite group count for a fixed first entry, the angular combination given its three moments and the small weight bound. The correspondence, geometric estimates, angular sublevel bound and limiting argument are written mathematics.
