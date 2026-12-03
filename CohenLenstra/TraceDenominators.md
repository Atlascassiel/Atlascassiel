# Which traces can give an unramified cubic extension?

Fix a finite set $S$ of rational primes. For all sufficiently large $X$ there are at least **$c_S\sqrt X$ distinct cubic fields** of negative fundamental discriminant $D$, $|D|\le X$, with one unramified cyclic cubic extension in which the same degree-one primes above every $\ell\in S$ are inert. Each $\ell$ is inert in $\mathbf Q(\sqrt D)$. Thus its degree-one ideal in the cubic represents a noncube class. There are also at least $c_S\sqrt X/4$ distinct sets of four cubics arising from the corresponding Heisenberg extensions. Several sets can have the same quadratic discriminant. The separate lower bound on distinct quadratic discriminants is $\gg_{S}X^{1/3}/\log X$. The target remains a linear-scale count over the full quadratic population. [Four-field correspondence](CommonInertNonics.md) · [Distinct discriminant bound](FixedPrimeTorus.md) · [Exact moment](NormOneNonics.md)

For example, let $\zeta^2+\zeta+1=0$. The trace $(48273+9153\zeta)/8000$ gives a cubic of discriminant $-62{,}920{,}144{,}938{,}667$. Its degree-nine field has group 9T12 and discriminant exactly $D^3$. Both 2 and 3 have residue degrees three and six there. The same two primes pass in each of the four associated cubic fields. [Reproduce the discriminants and prime decompositions](check-norm-one-nonics.gp)

## One denominator ideal detects every tame obstruction

Put $E=\mathbf Q(\zeta)$, $s=1+2\zeta$ and $A=a+bs$. The three torus points $z_i$ have product one and satisfy

$$Z^3-AZ^2+\bar A Z-1=0.$$

For this criterion assume their cubic field $F$ has negative fundamental discriminant. Let $\mathfrak d$ be the denominator ideal of $A$ in $\mathbf Z[\zeta]$, so its exponent at $\mathfrak p$ is $\max(0,-v_{\mathfrak p}(A))$. Form the integral ideal

$$\mathfrak c=\mathfrak d^{\,2}\cap\overline{\mathfrak d}.$$

At every rational $q\ne3$, the extension obtained by taking a torus cube root is unramified over $F$ above $q$ **exactly when** the exponents of $\mathfrak c$ over $q$ are divisible by three. At 3 the same divisibility is necessary. The additional unit test there is the congruence modulo $s^3$ in the earlier proof. This gives an exact test for global unramifiedness. [Local cube criterion at 3](NormOneNonics.md#local-membership-and-the-exact-moment)

Here is the valuation argument. Normalize the valuation on $E$ to take integer values. Let $w_1\le w_2\le w_3$ be its extensions evaluated on the three roots at one place of their splitting field. Their sum is zero. Put $u=-w_1$, $v=w_3$, $m=\max(0,-v_{\mathfrak p}(A))$ and $n=\max(0,-v_{\mathfrak p}(\bar A))$. For zero trace take both denominator exponents to be zero. Then

$$2u=\max(2m,n),\qquad 2v=\max(2n,m).$$

Indeed $m\le u$, with equality for a unique smallest valuation. The inverse roots give $n\le v$, with equality for a unique largest valuation. When the two smallest tie, $v=2u$ and the largest is unique unless all vanish. A tie at the top gives $u=2v$. These cases give both equalities. The splitting field over $E$ has local ramification index one or two. The normal closure of $F$ is unramified over its quadratic resolvent, and adjoining $E$ preserves unramified extensions. Thus $2w_i$ are integers. Divisibility of all normalized local valuations by three is equivalent to divisibility of both $2u$ and $2v$ by three. The second maximum is the first one at the conjugate prime. Away from 3 a cube root of a unit gives an unramified extension, while a valuation prime to three forces ramification. This proves the criterion.

Write $A=(m_0+n_0\zeta)/h$ with $h>0$ and $\gcd(m_0,n_0,h)=1$. At a split prime $q\mid h$ the larger denominator exponent equals $v_q(h)$. The two maxima show it must be divisible by three. At an inert prime the two exponents coincide and give the same conclusion. At 3, if $3\mid h$, the numerator has Eisenstein valuation $\lambda=0$ or $1$ by primitivity. The condition is $3\mid 2v_3(h)-\lambda$. Consequently every everywhere-unramified marking has

$$\boxed{h=d^3\quad\text{or}\quad h=9d^3.}$$

This denominator shape alone leaves local restrictions. At a split prime whose exponents are $m\ge n$, $3\mid m$ is enough if $m>2n$. If $m\le2n$ both exponents must be multiples of three. In the second denominator shape the numerator has valuation one at the prime above 3.

## Size of the set passing the ideal test

Order traces by $\max(|m_0|,|n_0|,h)\le H$. The number passing the ideal cube test at **all** primes is asymptotic to $C H^{7/3}$. This count tests only the ideal. It includes reducible cubics and traces that can still fail at the unit test above 3. An explicit constant is

$$C=4\left(\frac89+\frac{2}{9\sqrt[3]9}\right)
\prod_{q\ne3}(1-1/q)\left(1+\sum_{e\ge1}\frac{f_q(e)}{q^e}\right).$$

For $q\equiv2\bmod3$, set $f_q(e)=1-q^{-2}$. For $q\equiv1\bmod3$, set $y=1/q$, $T=\lfloor3e/2\rfloor$, and

$$ f_q(e)=(1-y)^2+2(1-y)\left[(1-y)
\sum_{\substack{1\le r\le T\\3\mid r}}y^r+y^{T+1}\right].$$

To derive these factors, take $q^e\Vert d$. At an inert prime the numerator must be a unit. At a split prime its two coordinates are independent in $\mathbf Z_q$. Both can be units. If one has positive valuation $r$, the other must be a unit. The maxima above allow precisely $r>T$ or $3\mid r$ for $r\le T$. At 3, for $h=d^3$ there is no restriction if $3\nmid d$, and the numerator must be a unit if $3\mid d$. Its mean local factor is $8/9$. For $h=9d^3$, valuation exactly one gives density $2/9$ at 3, and the upper limit for $d$ is $(H/9)^{1/3}$.

For each $d$, all numerator conditions are periodic modulo an integer at most $3d^2$. At a split prime we need at most $q^{T+1}$, which divides $q^{2e}$. Counting full residue boxes and their edges gives an error $O(Hd^2+d^4)$ per $d$, hence $O(H^2)$ in total. For the main term extend the factors multiplicatively with $f_q(0)=1$. At $q\ne3$ they lie between $(1-1/q)^2$ and one for every $e\ge1$. The absolute sum of the prime-power differences divided by $q^e$ therefore converges over all primes. Convolution with the constant-one function and dominated convergence give the displayed product for the mean. Every factor is positive, and the product is positive. Counting unrepeated normalized classes and ordering by field discriminant are further requirements for the conjecture.

As a finite check, height 80 gives 92,127 qualifying primitive traces with denominators $1,8,9,27,64,72$. The Euler product through 2,000 gives $3.25920660$ for the coefficient with that truncation. Exact residue counts test the split, inert and ramified local factors independently. [Density checks and reproducible truncation](check-trace-denominators.py)

## Counting distinct cubic fields

Take $p_0\ge5$ outside $S$ and the finite auxiliary primes used below. Let $h=64p_0^{3j}$ and choose integer numerators in the rectangle $6h\le m_0\le7h$, $h\le n_0\le2h$. Then $3<|A|\le9$. Three real torus coordinates would give three roots $z_i$ of absolute value one and hence $|A|\le3$. An irreducible cubic in this rectangle has negative discriminant.

At 2 and 3 use the open neighborhoods of the trace $A_*=(3765+2349\zeta)/3136$ which give residue degrees $(3,6)$. The denominator of $A_*$ at 2 is $2^6$, with unit numerator. At 3 the trace is integral. Thus these neighborhoods give nonempty congruence classes on the numerator for every $j$ under consideration, with fixed modulus. At all other primes in $S$ impose the previously constructed integral residues of type $(3,6)$. At two additional primes impose the cubic-irreducible and translation conditions from the group calculation. Together with type $(3,6)$ at 2, these force group 9T12. All these local conditions occupy a fixed positive fraction of the box. At $p_0$ require the numerator to be one modulo $p_0\mathbf Z[\zeta]$. [Small-prime neighborhoods](NormOneNonics.md#the-lower-bound-now-includes-all-rational-primes) · [Auxiliary residues and full-group argument](FixedPrimeTorus.md#the-cubic-and-its-degree-nine-cover)

At every $q\nmid3h$ the two coefficients of the monic cubic in $Z$ are integral and its constant term is a unit. Its roots are units. To prevent total ramification in the base cubic, exclude just the three congruences

$$m_0+n_0\zeta\equiv3h\zeta^i\pmod{q\mathbf Z[\zeta]},\qquad i=0,1,2.$$

Indeed an inertia group acting transitively on the base roots forces their reductions over $E$ to agree. Their common residue is a cube root of unity. Their sum reduces to $3\zeta^i$ and the sum of their inverses to $3\zeta^{-i}$. At a split $q$, the second congruence supplies the conjugate component of the first. At an inert $q$, reduction already takes place in the quadratic residue field. This proves the required exclusion. At $p_0$, $A$ and $\bar A$ both have denominator exponent $3j$. The three root valuations are $-3j,0,3j$, all different. Galois preserves the valuation, so each root is in the local Eisenstein field. The base cubic is unramified at $p_0$, and the cube roots are unramified there as well. The imposed neighborhoods handle 2 and 3. At every remaining prime the cubic is unramified or locally the product of the base field and a ramified quadratic field. Its field discriminant therefore equals the fundamental discriminant of its quadratic resolvent.

These exclusions leave $\gg_S h^2$ integer pairs. For a fixed cutoff $P$, use the Chinese remainder theorem. At an unrestricted prime outside $3h$ the three forbidden points are distinct and remove $3/q^2$ of all residues. Their product of surviving densities converges to a positive number. For $q>P$, each bad pair lies at one of three fixed translates of $q\mathbf Z^2$. The bound is uniform in $j$. Only $q\ll h$ occur because the two differences are $O(h)$ and cannot both vanish in the rectangle. Summing $O((h/q+1)^2)$ gives $O(h^2/P+h\log h+h)$ per translate. First choose $P$ large enough, then let $j$ grow. All surviving nonics are unramified cyclic cubics over their base fields and have the required local types.

It remains to bound how many traces can give the same cubic $F$ at this fixed $h$. One of the roots $\alpha$ belongs to $FE$. Its fractional ideal is supported above 2 and $p_0$. At either prime $q$, $A$ and $\bar A$ have equal negative valuation $-v_q(h)$. The three possible exponents of $\alpha$ are $-v_q(h),0,v_q(h)$, since $FE$ is unramified there. The degree of $FE$ is six, so there are at most $3^{12}$ possible ideals, independent of $j$ and $F$. Two generators of the same ideal differ by a unit. The cubic and its reciprocal have coefficients of absolute value at most nine at every complex embedding. The roots and their inverses have absolute value at most ten. Thus the quotient is an algebraic integer of degree at most six with every conjugate bounded by 100. Its monic minimal polynomial has bounded integer coefficients, so the number of possibilities is uniformly bounded. Each $\alpha$ determines its trace. This gives $\gg_S h^2$ different cubic fields.

After clearing a fixed factor and the denominator $h$, the rational cubic $g_{a,b}$ has integer coefficients $O(h)$. For a cubic $Ax^3+Bx^2+Cx+D_0=0$, the lattice with basis $1,Ax,Ax^2+Bx$ is a ring by the cubic equation, and its discriminant equals the polynomial discriminant. The field discriminant divides it and is $O(h^4)$ here. Consecutive $h$ have fixed ratio $p_0^3$. Taking the largest usable $h$ below a constant multiple of $X^{1/4}$ gives the claimed $\gg_S\sqrt X$ distinct cubic fields.

## The uniform bound when the test primes grow

For each fixed $k$ there are constants $c_k,\eta_k>0$. For sufficiently large $X$, every set of at most $k$ rational primes with product

$$Q_S\le \eta_k\,\frac{\sqrt X}{(\log(2X))^2}$$

has **at least $c_k\sqrt X$ distinct cubic fields** with the simultaneous property above. Both constants are independent of the chosen primes. In particular this includes $Q_S\le X^{1/2-\epsilon}$ for any fixed $\epsilon>0$ and all sufficiently large $X$.

The local density has a direct interpretation. For $q>3$, write $\chi_q=1$ if $q\equiv1\bmod3$, and $-1$ otherwise. Among all $q^2$ trace pairs over $\mathbf F_q$, exactly

$$\frac{q^2-q+\chi_q-1}{3}$$

give squarefree factorization type $(3,6)$. Indeed the base torus triple must have a rational point and a conjugate pair $v,v^q$, where the superscript denotes torus Frobenius. The rational point is $N(v)^{-1}$. The norm from $T(\mathbf F_{q^2})$ onto $T(\mathbf F_q)$ sends a generator to a generator. In a split coordinate Frobenius raises to $q$ in the split case and to $-q$ in the nonsplit case, so the norm has image of order $q-\chi_q$. The two cyclic groups have orders $q^2-1$ and $q-\chi_q$, both divisible by three. Exactly two thirds of the larger group have noncube norm, which forces a noncube in both blocks. Remove the rational $v$ with this property; their norm is their square, so again two thirds qualify. Every remaining unordered conjugate pair occurs twice, and its trace determines the original cubic. The rational point is a noncube and cannot be the identity, so the rational coordinate chart contains the entire fiber.

Across the 16 primes from 5 through 61 the formula gives 6,650 good pairs among 20,464. Factoring the finite-field polynomials reproduced each prime's count, including six of 25 pairs at 5 and fourteen of 49 pairs at 7. [Reproduce all sixteen counts](check-norm-one-nonics.gp)

To pass from one prime to a product, use the numerator box from the proof. Preselect $k+1$ disjoint triples consisting of a denominator prime $p_0$ and two group-generating auxiliary primes. At least one triple avoids $S$. Handle 2, 3 and bounded small prescribed primes with fixed congruences. For the other prescribed primes write $Q$ for their product. Along each line with $b=n_0/(2h)\ne0,\pm3/2\bmod q$, the degree-three parameter map has four simple finite branch points and three simple poles before taking cube roots. The valuation and group calculation is identical for every such $b$. Consequently its genus-19 cover gives $q/3+O(\sqrt q)$ good residues for $a$ and $O(\sqrt q)$ for every nontrivial additive Fourier coefficient, with absolute constants. The finitely many primes below a fixed threshold can use the integral $b=9$ residues from the earlier computation. [Branch calculation, Bombieri bound and Fourier completion over products](FixedPrimeTorus.md#allowing-the-primes-to-grow-with-the-cutoff)

Exclude $n_0\equiv0,\pm3h\bmod q$ for $q\mid Q$. On every progression whose step is coprime to $Q$, inclusion-exclusion gives an interval count with density $\prod_{q\mid Q}(1-3/q)\gg_k1$ and endpoint error at most $4^k$. For each remaining $n_0$, a progression of $m_0$ with step coprime to $Q$ visits the good trace residues with density at least $c^k$ for an absolute $c>0$. Fourier completion gives discrepancy $O_k(\sqrt Q\log(2Q)+1)$, uniformly in $n_0$ and the starting point. The estimate applies because $a=m_0/h-b$ is an invertible affine change at all these primes.

Fix a cutoff $P$ in the three-point exclusion sieve and combine the safe residue pairs at $q\le P$ outside the prescribed primes and fixed conditions. Their density is bounded below independently of $P$ by the positive product of $1-3/q^2$. The fixed congruences and the bounded small prescribed primes also have a positive lower bound depending only on $k$. On each resulting residue pair, apply the two interval estimates. There are a bounded number of such pairs for fixed $k,P$. This gives a main lower bound $\gg_k h^2$ and total endpoint error $O_{k,P}(h(\sqrt Q\log(2Q)+1))$. The earlier absolute bound for excluded primes above $P$ still applies after restricting the box. First fix $P$ large enough in terms of $k$, then take $\eta_k$ small enough. Since the chosen $h\asymp_k X^{1/4}$, the total errors leave a positive multiple of $h^2$. The same bounded-ideal argument converts this to distinct cubic fields.

## A second ideal tests the base cubic

There is also an exact test for the base-field condition at every prime $q\ne3$, even when the cubic field discriminant is not yet known. Write $u=m+n\zeta$, $A=u/h$. Assume the cubic is irreducible and separable, and form

$$P_0=3h\bar u-u^2,\qquad Q_0=-2u^3+9h u\bar u-27h^3,\qquad
\mathfrak g=(P_0^3,Q_0^2)\ \text{in }\mathbf Z[\zeta].$$

The base cubic has **no totally ramified prime over $q$ exactly when $\mathfrak g$ is a cube at every prime above $q$**. Thus away from 3, the base and relative unramifiedness conditions for the degree-nine count can be checked on the two explicit Eisenstein ideals $\mathfrak g$ and $\mathfrak c$.

Translate $Z$ by $A/3$. The cubic becomes $W^3+P W+Q$ with $P=P_0/(3h^2)$ and $Q=Q_0/(27h^3)$. For a local field of residue characteristic different from three, this cubic has transitive inertia exactly when $3v(P)>2v(Q)$ and $3\nmid v(Q)$. If inertia is transitive, all roots have the same valuation $v(Q)/3$. If this were an integer, scaling by a power of the base uniformizer would give three units with the same nonzero residue. Their sum is zero, impossible in this characteristic. Conversely, the stated inequality puts all three roots on one Newton-polygon segment of slope $-v(Q)/3$. The denominator three forces total ramification. The equality case cannot have $3\nmid v(Q)$. Base change to the quadratic Eisenstein field preserves the presence of inertia of order three. Clearing $h$ preserves the inequality and the residue of $v(Q)$ modulo three. The valuation of $\mathfrak g$ is $\min(3v(P_0),2v(Q_0))$, proving the claim. At 3 the wild local checks remain necessary.

For $q\ge5$ and $q\nmid h$, the exact density of integral trace pairs giving total ramification is

$$3(1-q^{-1})\frac{q^{-2}+q^{-4}}{1-q^{-5}}.$$

There are three possible triple-root residues. Multiply the torus roots by a rational torus cube root of unity to move each to the center $A=3$. This rotates the trace by a unit and preserves the base cubic. In that residue class take the reciprocal of the rational torus coordinate. Its monic cubic is $y^3+ry^2+vy+r/3$, where $r=b/(a+1)$ and $v=(a-3)/(3(a+1))$. These two functions give invertible local coordinates near $(a,b)=(3,0)$. After depressing this cubic, the coefficients are $P'=v-r^2/3$ and $Q'=2r^3/27-rv/3+r/3$. Their Jacobian determinant is a unit there. Hensel lifting therefore takes the cusp residue class bijectively and measure-preservingly to $(q\mathbf Z_q)^2$. For $v(Q')=j\ge1$ with $3\nmid j$, total ramification requires $v(P')\ge\lfloor2j/3\rfloor+1$. The two possible residues of $j$ modulo three give the geometric series in the formula. The remaining local measure includes both unramified cubics and cubics with quadratic ramification, as required for fundamental field discriminants. [Finite residue and number-field checks](check-trace-denominators.py) · [Actual tame inertia in cubic fields](check-norm-one-nonics.gp)

## Finishing the test at 3 in one fixed field

Let $W=\mathbf Q_3(\zeta_{21})$. For an irreducible degree-nine trace polynomial $P_{a,b}$ with negative quadratic resolvent, it belongs to the target count exactly when **both Eisenstein ideals are cubes away from 3 and $P_{a,b}$ has nine roots in $W$**. These tests use only the trace, its irreducibility and the fixed local field. The quadratic discriminant is the fundamental discriminant of $\mathbf Q(\sqrt{-3T})$, with $T$ given below.

The two ideal criteria prove the claim away from 3. At 3 the base cubic is allowed ramification index at most two and the relative extension must be unramified. If those conditions hold, all nine local conjugates lie in tame extensions of ramification index at most two. Their normal compositum still has ramification index at most two, since tame inertia is cyclic and its order is the least common multiple of its orders on the conjugates. The ramified quadratic extension $\mathbf Q_3(\zeta_3)$ removes this inertia. Over that quadratic base the remaining Galois extension is unramified and cyclic, with group a subgroup of the trace cover group $\Gamma$. Every element of $\Gamma$ has order dividing six. Its even subgroup has exponent three and the square of every odd element lies in it. The unramified extension of degree six of $\mathbf Q_3(\zeta_3)$ therefore contains all the roots. This extension is $W$, since 3 has multiplicative order six modulo seven. Conversely $W/\mathbf Q_3$ has ramification index two. Nine roots there exclude cubic ramification in both towers. This proves the equivalence. [Cover and exponent calculation](FixedPrimeTorus.md#the-cubic-and-its-degree-nine-cover)

The exact check lifts roots in the residue field of size 729, with uniformizer $\sqrt{-3}$. A simple residue root contributes one Hensel lift. At a repeated root it substitutes the residue lift plus the uniformizer times a new variable and removes the common valuation of the coefficients. The reciprocal chart with residue zero covers the nonintegral roots. The input is separable, so different roots separate at finite precision. Direct cubic ideal decomposition agreed with the base ideal on all 642 irreducible trace triples tested, including 449 instances of total tame ramification across 392 triples. For the full test, 38 of 168 irreducible negative-resolvent traces passed both tame checks and eight passed the local test at 3 as well. The actual absolute degree-nine field discriminant equaled $D^3$ in exactly those eight cases. [Joint membership check](check-norm-one-nonics.gp)

## The field count requires cubic orders of large index

Every nontrivial normalized class has a representative with $|A|\ge4$. Among the three torus roots there is one on the unit circle and a pair of absolute values $r,r^{-1}$ with $r>1$. Indeed the nonrational coordinate generates a cubic with one real embedding. At either complex embedding $(x+s)/(x-s)$ has modulus one only if $x$ is real. Replacing $\alpha$ by $\alpha^{4^j}$ preserves its normalized class, and the absolute trace is at least $r^{4^j}-1-r^{-4^j}$. Thus restricting the search to $|A|\ge4$ still represents every target field.

For a primitive trace $(m+n\zeta)/h$ let $J$ be the index in the cubic maximal order of the ring from the integral binary cubic $2h\,g_{a,b}$. This index differs from the direction index $I$ below. Put

$$U=m^2-mn+n^2,\quad V=2m^3-3m^2n-3mn^2+2n^3,\qquad
T=U^2-4hV+18h^2U-27h^4.$$

The integral cubic coefficients are $n,\,2m-n-6h,\,3n,\,3(2m-n+2h)$. Its discriminant therefore gives the exact identity

$$D J^2=-192T.$$

For $|A|\ge4$, $|T|\asymp H^4$ with absolute constants and $H=\max(|m|,|n|,h)$. Indeed $T/h^4$ is the discriminant of $Z^3-AZ^2+\bar A Z-1$. Any repeated root must have modulus one. Otherwise the inverse conjugate would be a different repeated root of a cubic. Its third root then has modulus one as well, so a repeated root forces $|A|\le3$. On $|A|\ge4$ the discriminant is consequently bounded away from zero on compact sets, and its leading term as $|A|\to\infty$ is $|A|^4$. The norms $h(1+|A|)$ and $H$ are comparable. [Formal discriminant identity](NormOneNonics.lean)

It follows that the number of target degree-nine fields with $|D|\le X$ that admit **any** such representative of index $J\le Y$ is

$$\ll X^{7/12}Y^{7/6},\qquad X,Y\ge1.$$

Each of those fields has a trace of height $O(X^{1/4}Y^{1/2})$, and each trace determines at most one nonic. Apply the $O(H^{7/3})$ bound for admissible traces. Imposing further prime splitting tests can only decrease the count. For any $\omega(X)\to\infty$, the fields admitting $J\le X^{5/14}/\omega(X)$ contribute $O(X/\omega(X)^{7/6})$ uniformly in the test prime. One may discard **all** of them in the linear-scale moment. Conversely, the unconditional lower bound of Lee, Lee and Yoo gives $\gg X^{2/3}$ target fields via the plane correspondence. Hence a proportion tending to one of all actual target nonics has no such representative with $J\le X^{1/14}/\omega(X)$. This identifies a concrete arithmetic obstruction to searches restricted to small orders. The missing task is to count distinct classes from traces for which the quartic $T$ has a large square divisor. At primes $q\ge5$, $v_q(J)=\lfloor v_q(T)/2\rfloor$ because $D$ is fundamental. [Unconditional field lower bound and correspondence](NonicSecondMoment.md) · [Lee, Lee and Yoo](https://doi.org/10.1142/S1793042123500306)

The six explicit traces at $D=-18{,}555$ give $J=5832,5832,64,64,9332856,9332856$, in the published trace order. The two-prime example with $h=8000$ gives $J=1944$. These indices refer to the chosen traces. Other traces can represent the same normalized class. [Exact discriminant checks](check-norm-one-nonics.gp)

## An integer test in plane coordinates

For a nonrational integral direction $t$ in the earlier plane, write $t_1,t_2,t_3$ for its conjugates, $S_1=\mathrm{Tr}(t)$ and $S_2=\sum_{i<j}t_it_j$. Cubing preserves the degree since the cubic is not pure. Define

$$I=[\mathbf Z[t]:\mathbf Z[t^3]]
=\left|\prod_{i<j}(t_i^2+t_i t_j+t_j^2)\right|
=\left|N_{F/\mathbf Q}(S_1^2-S_2-S_1t)\right|.$$

The Vandermonde determinant gives the first product. Each conjugate in the norm gives one of its factors. Let $d_1\mid d_2\mid d_3$ be the positive Smith invariant factors of multiplication by $t$ on the maximal order of $F$, and set $B=d_1^2d_2$. If the class is everywhere unramified, **$I/B^2$ is a cube away from $3D$**. This means that removing the primes dividing $3D$ leaves a rational cube. Also, at every $q\nmid3\,\mathrm{disc}(t)$ the exponent of the norm of the relative discriminant is **four if $3\nmid v_q(I)$ and zero otherwise**. Here $\mathrm{disc}(t)$ is the discriminant of the power basis. [Plane map and duplicate test](NormOneNonics.md#computing-the-normalized-classes-on-a-rational-plane) · [Formal factor identities](NormOneNonics.lean)

To prove these assertions take $q\nmid3D$ and an unramified local field splitting $F$ and $E$. Write $k_i=v(t_i)$, $m_{ij}=\min(k_i,k_j)$ and $e_{ij}=v(t_j-\zeta t_i)-m_{ij}$. The six $e_{ij}$ are nonnegative. Substituting the plane formula into the torus point gives

$$z_i=\zeta\prod_{j\ne i}\frac{t_j-\zeta^2 t_i}{t_j-\zeta t_i},
\qquad v(z_i)=\sum_{j\ne i}(e_{ji}-e_{ij}).$$

An edge $i\to j$ of positive weight $e_{ij}$ requires $k_i=k_j$, and the leading residues of $t_j$ and $t_i$ differ by the factor $\zeta$. In each connected component assign a color in $\mathbf Z/3$ to each residue by its exponent relative to a chosen residue. The color increases by one on each directed edge. Multiplying the three displayed valuations by their colors and summing gives $\sum e_{ij}$ modulo three. If the class is unramified, all three valuations are divisible by three. Therefore $v_q(I)\equiv2\sum_{i<j}m_{ij}\pmod3$. Over the unramified splitting ring the integral multiplication matrix diagonalizes with entries $t_i$. Its three Smith valuations are the sorted $k_i$. Hence $v_q(B)=\sum_{i<j}m_{ij}$ as required.

If $q\nmid3\,\mathrm{disc}(t)$ the three residues are distinct. At most one vanishes. The positive edges are empty, a single edge, or a directed triangle with three distinct nonzero residues. In a triangle the three differences satisfy a linear relation with unit coefficients. Two minimum valuations must tie, so the sum is divisible by three exactly when all three agree modulo three. In a single edge the same test reduces to its weight. Failure gives precisely two torus valuations nonzero modulo three. Over the unramified splitting field the two corresponding blocks are tame ramified cubics, each of discriminant exponent two. The third is unramified. This gives the exact exponent four. More generally a prime $q\nmid3D$ with $v_q(I)=1$ has just one vanishing linear factor of valuation one, so it also has exponent four.

At $D=-18{,}555$, all six least-height representatives passed the corrected-index test. Their cube roots after removing primes above $3D$ were $4,44,14,4,4906,944$. Actual relative discriminants agreed with the exact prime-to-order-discriminant formula on all 48 eligible primitive directions through height two. The direction $(9,-8,-2)$ shows the limit of the cube test. Its corrected index away from $3D$ is $31^3$, while the norm of its relative discriminant is $3^{10}$. The missing local condition at 3 detects this field. [Arithmetic checks](check-norm-one-nonics.gp) · [Six minimum-height certificates](check-norm-one-direction-height.py)

Syxtek (GitHub account Atlascassiel), with Codex. The argument uses the earlier torus parametrization, the unramified class-field correspondence and the cited four-field group calculation. The main term for distinct normalized classes over all cubic fields, the other group shapes and all remaining odd primes are open here. [Exact site statement and contributor Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
