# Four cubic noncube classes at each prescribed prime

Fix any finite set $S$ of rational primes at least 5. For all sufficiently large $X$, there are at least

$$c_S\,X^{1/3}/\log X$$

distinct negative fundamental discriminants $D$ with $|D|\le X$ having the following property. There are **four distinct cubic fields of discriminant $D$** such that, for **every** $\ell\in S$, the prime $\ell$ is inert in $\mathbf Q(\sqrt D)$ and the unique prime ideal of norm $\ell$ in each of the four cubic fields represents a noncube in its ideal class group. The same four cubics work at every prescribed prime. The number of rational primes dividing $D$ can also be bounded in terms of $S$.

At $D=-29{,}185{,}143$ and $\ell=5$, all four cubic class groups have order three and the norm-five ideal is nonprincipal in each. This supplies a lower bound for terms of the cubic count for the $C_3^2$ moment. The missing estimate has order $X$ and concerns a prime sampled from a growing interval. The constant here depends on the fixed set $S$. [Moment being tested](CommonInertNonics.md#computing-the-moment-test-entirely-with-cubic-fields) · [PARI field certificates](check-fixed-prime-torus.gp) · [Independent modular checks](check-fixed-prime-torus.py)

There is also a uniform version. Fix $k$ and $0<\epsilon<1/2$. The same lower bound holds with a single constant $c_{k,\epsilon}>0$ for **every** set of at most $k$ primes at least 5 with product at most $X^{1/2-\epsilon}$. The primes may be chosen after $X$. The same four cubics work throughout each selected set. [Proof of uniformity](#allowing-the-primes-to-grow-with-the-cutoff)

## The cubic and its degree-nine cover

Let $s^2=-3$ and let $T$ be the norm-one torus for $\mathbf Q(s)/\mathbf Q$. Its rational points are the elements of $\mathbf Q(s)^\times$ of norm one. Over $\overline{\mathbf Q}$ it is a copy of the multiplicative group. All three points of $T[3]$ are rational over $\mathbf Q$ as **torus points**. Indeed the cube roots of unity in $\mathbf Q(s)$ have norm one. Set $b=9$. Allow a rational parameter $a$. In a split coordinate $z$ on $T$, take the unordered triple of roots of

$$f_a(z)=z^3-(a+bs)z^2+(a-bs)z-1.$$

Their product is one. Conjugating $s$ interchanges the coefficients and inverts the root coordinates. Thus the triple is defined over $\mathbf Q$ on the torus. The rational coordinate $x=s(z+1)/(z-1)$ gives the cubic

$$g_a(x)=b x^3+(a-3)x^2+3b x+3(a+1).$$

Let $u=y(y^2-9)$ and $v=3(y^2-1)$. Cubing on the torus sends $y$ to $x=u/v$, by expanding $(y+s)^3=u+sv$. The nine preimages of the cubic roots therefore have polynomial

$$P_a(y)=bu^3+(a-3)u^2v+3buv^2+3(a+1)v^3.$$

Choose an ordering of the three original points and one cube root of each with product one. A Galois element permutes the three blocks and translates their three cube roots by exponents of sum zero, since the translations are rational on $T$. The splitting group embeds faithfully into

$$\Gamma=A\rtimes S_3,\qquad A=\{(i,j,k)\in\mathbf F_3^3:i+j+k=0\}.$$

The odd subgroup $P=A\rtimes A_3$ has order 27 and exponent three. The cube of a lift of a three-cycle sums the three rotated translation vectors, which gives zero. The commutators form the diagonal line $Z=\langle(1,1,1)\rangle$, since rotation minus identity has rank one on $A$. Thus $P/Z$ has dimension two, and $Z$ is its Frattini subgroup. A transposition fixes $Z$ and acts by negation on $P/Z$. This is the Heisenberg group with a reflection, in permutation representation 9T12. [Group and four cubic subfields](NonicSecondMoment.md#why-the-group-is-9t12) · [Enumeration of all 54 permutations](check-fixed-prime-torus.py)

For general $b$, the polynomial discriminant of $g_a$ is $-12\Delta_b(a)$ with

$$\Delta_b(a)=(a^2+3b^2)^2-8a(a^2-9b^2)+18(a^2+3b^2)-27.$$

Write $F(a)=\Delta_9(a)=a^4-8a^3+504a^2+5832a+63396$. This quartic is irreducible modulo 11. For the full group, the unique quadratic subfield is $K=\mathbf Q(\sqrt{-3F(a)})$. [Four polynomial identities in Lean](FixedPrimeTorus.lean)

## Arranging the required prime splitting

First work over an algebraically closed field of characteristic zero or greater than 7. The rational map giving the parameter from one root is

$$a=z+1+z^{-1}-bs\,(z+1)/(z-1).$$

It has degree three and three simple poles at $0,1,\infty$. A triple root $r$ in a finite fiber would give $r^3=1$ and $2bs=3(r-r^2)$. For $r=1$ this requires $b=0$. Otherwise $(r-r^2)^2=-3$ and it requires $4b^2=9$. Both alternatives are excluded for $b=9$ in these characteristics. Riemann–Hurwitz gives four finite simple branch points. Their images are distinct because a cubic fiber cannot contain two double roots. The geometric cubic group is transitive and contains a transposition, so it is $S_3$.

At a place over $a=\infty$ in the cubic splitting field, the valuations of the three roots are $1,0,-1$ in some order. All permutations occur among such places. In particular there are places where the first two roots have valuations $(1,0)$ and $(0,1)$. Their classes modulo cubes are independent. Kummer theory gives degree nine for the compatible cube roots over the cubic splitting field. Thus the geometric group has order 54. The group bound from the rational torus gives the same arithmetic group after descent. Over $\mathbf F_q$ for a prime $q>7$, the cube-root translations remain rational torus points, whether or not $-3$ is a square.

At the four finite branch points the roots are units, so the cube-root step is unramified. At infinity it has tame inertia of order three, by the valuations above and the algebraically closed residue field. The smooth projective Galois cover has genus 19, since $2g-2=54(-2+4/2+2/3)=36$. Twist this cover over $\mathbf F_q$ by an element of $\Gamma$ of cycle type $(3,6)$. This changes the Frobenius descent action and preserves the geometric curve and genus. A rational point of the twist off the branch fibers gives the prescribed Frobenius conjugacy class, up to inverse, which has the same cycle type. The Weil bound gives at least $q+1-38\sqrt q$ rational points. At most $5\cdot54$ geometric points lie over branch values. For $q>2500$ this leaves a suitable finite parameter. For all 365 primes $5\le q\le2500$, direct squarefree factorization of $P_a\bmod q$ gives such a residue. This check also excludes $a=1\bmod5$ and $a=2\bmod7$ at the respective primes. The largest least residue was 15, at $q=431$. [Dèbes and Legrand, twisting lemma](https://arxiv.org/pdf/1106.6154) · [Independent check using polynomial powers and gcds](check-fixed-prime-torus.py)

To force the full specialized group, impose two further congruences. At one auxiliary prime require $g_a$ irreducible. At another require $g_a$ to split and $P_a$ to have degrees $(1,1,1,3,3)$. These produce, in $P/Z$, first a vector with nonzero rotation coordinate, then a nonzero vector from $A/Z$. The latter translation fixes three points, whereas a nonzero diagonal translation fixes none. A subgroup of $P$ surjecting onto its Frattini quotient equals $P$. A prime with type $(3,6)$ supplies an element outside it. These conditions force $\Gamma$. Auxiliary primes outside any prescribed list exist by the same genus-19 twist argument, using the two indicated group elements. If $S$ is empty, impose type $(3,6)$ at 5 as well.

For example, $a=55$ gives type $(3,6)$ at 5, an irreducible cubic at 17, and the noncentral translation type at 53. The single congruence $a\equiv55\bmod 1{,}702{,}890$ includes these tests and the local conditions below. For a general finite $S$, combine the tests by the Chinese remainder theorem. Impose $a\equiv1\bmod54$ and the two exclusions at 5 and 7, choosing safe residues there if they are outside $S$. Call the resulting modulus $M$ and a residue $a_0$.

## Ramification at every finite prime

Use $a=m/e^3$ in lowest terms with $e\equiv1\bmod M$ and $m\equiv a_0\bmod M$. Write $C$ for the splitting field. We prove that $C/K$ is unramified. It suffices to show that every inertia group in $C/\mathbf Q$ has order at most two. Its intersection with the odd group $P$ is then trivial.

* For $q>3$ with $q\nmid e$, the constant extension obtained by adjoining $s$ is unramified, and $f_a$ is monic with unit roots. A triple reduction requires $q\mid b$ or $q\mid4b^2-9$. At $5,7$ a primitive triple root also requires $2a=3(r+r^2)=-3$, exactly the excluded residues. Thus there is at most a double root. Over the maximal unramified local extension the remaining simple root lifts, so splitting $f_a$ requires at most a quadratic extension. Adjoining cube roots of units adds only unramified extensions at residue characteristic different from three.
* For $q\mid e$, we have $q\nmid6m$. The Newton polygon of $f_a$ over $\mathbf Q_q(s)$ gives three distinct root valuations $-3v_q(e),0,3v_q(e)$. Each segment has horizontal length one, so each root lies in that local field. Removing these powers of $q$ leaves units. Their cube roots again add only unramified extensions.
* At 2 the constant extension is unramified and $s\equiv1$ modulo 2. Since $a$ is odd in $\mathbf Z_2$, the reduction of $f_a$ is $z^3-1$, which is separable. The cube-root step is unramified there as well.
* At 3 take $U=\mathbf Q_3(i,s)$, with valuation normalized by $v(s)=1$. It has ramification index two and $v(3)=2$. Since $a\equiv1\bmod27$ and $b=9$, $f_a$ agrees with $(z-1)(z^2+1)$ modulo $s^5$. Its three simple residue roots lift to roots congruent to $1,i,-i$ modulo $s^5$. Each of these three approximants is a cube in the fourth roots of unity. A second use of Hensel's lemma lifts their cube roots, since $5>2v(3)=4$. All nine torus coordinates then lie in $U$, which also contains the cube roots of unity. Local inertia in $C$ has order at most two.

For $K$ imaginary there is no infinite prime to check over $K$. Each such full closure gives four nonisomorphic degree-nine fields, each a cyclic unramified cubic extension of its own cubic subfield of discriminant $D_K$. The four cubic subfields have different lines in the two-dimensional elementary quotient. In all four degree-nine actions, a reflection with nonzero central part has type $(3,6)$. The unique degree-one prime in each cubic is inert in its cyclic extension. Its Artin class is nontrivial in a quotient of exponent three, so its ideal class cannot be a cube. This implication also holds when $K$ has 3-rank greater than two. [Subgroup correspondence and discriminants](NonicSecondMoment.md) · [Reflected action in all four fields](CommonInertNonics.md#which-fields-the-prime-counts)

## Counting distinct quadratic fields

Take integers $L\le e\le2L$ and $440L^3\le m\le448L^3$ in the two progressions. Then $55\le a\le448$, so $F(a)>0$ and the quadratic field is imaginary. Homogenize the monic quartic to $F_h(m,n)=n^4 F(m/n)$. The squareclass is $-3F_h(m,e^3)$ and $|D_K|\ll L^{12}$. There are $\asymp_M L^4$ pairs before sieving.

For $q\nmid M$, let $\rho(q)$ count the roots of $F$ modulo $q$. Among pairs $(m,e)\bmod q$, exactly $R(q)=(q-1)\rho(q)+1$ make $F_h(m,e^3)$ vanish. For $e\ne0$ the map from $m$ to $m/e^3$ is a bijection. For $e=0$ only $m=0$ works. Hence $g(q)=R(q)/q^2=\rho(q)/q+O(q^{-2})$. The quartic is irreducible, so the number-field Mertens theorem applied to its root field gives sieve dimension one. Away from the finite bad primes, $\rho(q)$ counts the degree-one prime ideals over $q$. Higher residue degrees have a convergent reciprocal sum. Consequently $\prod_{q<z,\,q\nmid M}(1-g(q))\asymp_M1/\log z$. [Garcia and Lee, number-field Mertens estimates](https://arxiv.org/abs/2007.10313)

For squarefree $h$ coprime to $M$, the number of residue pairs is $R(h)=\prod_{q\mid h}R(q)\le5^{\omega(h)}h$. In the two intervals, counting each residue class differs from its length in progression coordinates divided by $h$ by $O(1)$. Thus the total error in the divisibility count for $h$ is $O_M(5^{\omega(h)}(L^3+L+h))$. Summing up to $L^{1/2}$ costs $O(L^{7/2+o(1)})$. The lower-bound fundamental lemma gives $\gg_M L^4/\log L$ pairs with no prime $q<L^\delta$, $q\nmid M$, dividing the value, for a sufficiently small fixed $\delta>0$. The pair count with a remaining common prime dividing $m,e$ is $O(L^4\sum_{n\ge L^\delta}n^{-2})$, since such a prime is at most $2L$. Removing these pairs preserves the lower bound. Fractions in the remaining set are distinct. Each surviving $D_K$ has a bounded number of prime divisors, since $|F_h(m,e^3)|\ll L^{12}$ and each prime factor outside $M$ is at least $L^\delta$. [Sieve with the two progression lengths](SievedMestreFields.md) · [Fundamental lemma](https://pub.math.leidenuniv.nl/~evertsejh/Fundamental%20Lemma.pdf)

Here is why repeated quadratic fields preserve this order of magnitude. Let $d<0$ be the squarefree radicand. The smooth projective curve $C_0:y^2=-3F(a)$ has genus one. On its Jacobian $J$, the map $\psi(Q)=[2Q-D_\infty]$ uses the rational degree-two divisor above infinity. Over an algebraic closure it is multiplication by two followed by a translation, of degree four. The involution $y\mapsto-y$ negates $\psi$, since the two points in a fiber sum to a divisor linearly equivalent to $D_\infty$. A parameter with squareclass $d$ gives a point $\psi(Q)$ of the twist $J_d(\mathbf Q)$. On a fixed short Weierstrass model $Y^2=x^3+A x+B$ for $J$, its $x$-coordinate is a fixed rational function of $a$. The parameter has multiplicative height $O(L^3)$, so the canonical height of the image is $O(\log L)$. The finitely many poles cause at most a constant loss.

The ranks of the twists arising here are bounded. Over the fixed field $\mathbf Q(J[2])$ the two-torsion is constant for every twist. The 2-descent embeds the points modulo doubling over this field into two copies of its squareclasses of even valuation outside primes above $2d$ and the fixed bad primes of $J$. The fixed field's units and class-group 2-torsion, together with those primes, bound the rank by $C_1+C_2\omega(d)$. This is bounded on the sieved set. The torsion in these groups over $\mathbf Q$ is uniformly bounded by Northcott's theorem applied to points of canonical height zero and degree at most two on the fixed $J$. [Descent over the fixed torsion field](SievedMestreFields.md#bounding-repetitions-of-a-field)

For a nontorsion point on the twist write $x=h/k$ in lowest terms. Its $Y$-coordinate on $J$ is $\sqrt d$ times a rational number. Clearing the square denominator $k^4$ shows that $d$ is the signed squarefree part of $k(h^3+Ahk^2+Bk^3)$, with $A,B$ chosen integral. Hence $\log |d|\le4\log H(x)+O_J(1)$. The fixed-curve height comparison gives $\widehat h\ge(\log|d|)/8-O_J(1)$. All nontorsion points under consideration also have a uniform positive lower bound by Northcott. [Canonical and coordinate heights on quadratic twists, Le Boudec](https://arxiv.org/pdf/1404.7738)

For $|d|\ge L$ the Mordell–Weil lattice has minimum length $\gg\sqrt{\log L}$ and the points counted lie in a ball of radius $O(\sqrt{\log L})$. Disjoint balls of half the minimum length show there are $O(1)$ such points per twist, since the rank is bounded. For $|d|<L$ there are $O(L)$ twists and the uniform positive minimum bounds the count per twist by a fixed power of $\log L$. Torsion translates contribute a bounded factor. The map $\psi$ has degree four. Thus the small twists account for $o(L^4/\log L)$ parameters and each remaining field occurs $O(1)$ times. Taking $L$ a sufficiently small fixed multiple of $X^{1/12}$ proves the claimed lower bound.

## Allowing the primes to grow with the cutoff

Let $B_q$ be the residues $a\bmod q$ for which $P_a$ has squarefree factor degrees $(3,6)$, with the above exclusions at 5 and 7. Write $b_q=|B_q|$. There is an absolute $c>0$ with $b_q\ge cq$ for all primes $q\ge5$. In fact $b_q=q/3+O(\sqrt q)$ for $q>7$. For every conjugacy class of the desired cycle type, take the twist of the Galois cover by its inverse representative $\gamma$. On an unbranched fiber the number of rational points on that twist is $|Z_\Gamma(\gamma)|$ if the Frobenius is in the specified class and zero otherwise. This counts the elements conjugating one representative to another. Divide by the centralizer order and sum over those classes to obtain the indicator of $B_q$. The sum of these weights is $18/54=1/3$. The genus-19 Weil bound and exclusion of the five branch fibers give the stated estimate. The finite check above supplies positivity for all the small primes.

For $q>7$ and $h\ne0\bmod q$, these sets also satisfy a uniform additive character bound

$$\left|\sum_{a\in B_q}\exp(2\pi i h a/q)\right|\ll\sqrt q.$$

On each twist the parameter function has 18 geometric poles above infinity, each of order three. Thus $ha$ cannot be an Artin–Schreier difference plus a constant: a pole of such a difference has order divisible by $q$. Bombieri's bound for additive sums on curves gives at most $(2\cdot19-2+18(3+1))\sqrt q=108\sqrt q$ for the sum over the complement of the poles. Removing the finite branch fibers costs at most $4\cdot54$. Applying the same centralizer weights proves the claim. [Bombieri, *On exponential sums in finite fields*, Theorem 5](https://www.mathnet.ru/eng/mat462) · [Twists and Frobenius fibers](https://arxiv.org/pdf/1106.6154)

Impose the safe type $(3,6)$ at both 5 and 7 permanently, using $a=0\bmod5$ and $a=1\bmod7$. For fixed $k$, prepare $k+1$ disjoint pairs of auxiliary primes outside $\{2,3,5,7\}$ with the two group-generating conditions already proved possible. At least one pair avoids the at most $k$ primes prescribed by the user of the theorem. Use just that pair for the fixed modulus $M_0$, together with $54,5,7$. There are only $k+1$ such fixed moduli and residue choices. Their constants can all be bounded in terms of $k$. Let $Q$ be the squarefree product of the prescribed primes outside $M_0$, let $B_Q$ be the Chinese-remainder product of their good residue sets, and put $\theta_Q=|B_Q|/Q$. Then $\theta_Q\ge c^k$. Empty products use $Q=1$ and $\theta_Q=1$.

For any interval of consecutive indices of length $H$ and affine progression of residues modulo $Q$ with invertible step, the number of terms in $B_Q$ is

$$H\theta_Q+O_k(\sqrt Q\log(2Q)).$$

Indeed the Chinese remainder theorem factors the complete Fourier coefficient at $j$ into prime coefficients. Its absolute value is $O_k(\sqrt{Q}\sqrt{(j,Q)})$, since the local frequency vanishes precisely at primes dividing $j$. A unit step and a shift preserve this bound. The geometric series for an interval, with Fourier inversion, bounds the nonconstant contribution by a constant times

$$\sqrt Q\sum_{1\le j\le Q/2}\frac{\sqrt{(j,Q)}}{j}
 \ \ll\ \sqrt Q\log(2Q)\sum_{d\mid Q}d^{-1/2}\ \ll_k\ \sqrt Q\log(2Q).$$

Take the same box for $m,e$ as before, using the fixed congruences modulo $M_0$. Set $V(m,e)=e^{12}F(m/e^3)$, viewed as an integral polynomial. For squarefree $h$ coprime to $M_0Q$, let $u_h(e)$ count the residues $m\bmod h$ with $h\mid V(m,e)$. At a prime $p\mid h$ the factor is $\rho(p)$ for $p\nmid e$ and 1 otherwise. Consequently $u_h$ has period $h$, is at most $4^{\omega(h)}$, and has mean $R(h)/h$ in the $e$ variable.

Fix $e$ coprime to $Q$. For each of these numerator classes the condition $m/e^3\bmod Q\in B_Q$ is an invertible affine progression as $m$ runs modulo $M_0 h$. The interval estimate incurs $O_k(\sqrt Q\log(2Q)+1)$ per class, independent of its length. To sum the main term over $e$, remove the multiples of primes in $Q$ by inclusion–exclusion. For each divisor of $Q$ the resulting progression still cycles through all residues modulo $h$. Its endpoint error in summing $u_h(e)$ is $O(h4^{\omega(h)})$. There are at most $2^k$ such progressions.

It follows that the joint divisibility count equals

$$W\,\frac{\phi(Q)}Q\,\theta_Q\,\frac{R(h)}{h^2}
  +O_k\!\left(4^{\omega(h)}(L^3+L\sqrt Q\log(2Q))\right),$$

where $W$ is the product of the two interval lengths divided by $M_0^2$. The factor $\phi(Q)/Q$ enforces $(e,Q)=1$ and is bounded below in terms of $k$. The $L^3$ error comes from the endpoints in the $e$ sum, after multiplying by the numerator length divided by $M_0h$. This use of the longer numerator interval is what permits growing primes.

Choose $L\asymp X^{1/12}$ as before. If $Q\le X^{1/2-\epsilon}$ and $0<\eta<\min(1,6\epsilon)$, summing the errors for $h\le L^\eta$ gives $O_{k,\epsilon}(L^{4-\kappa})$ for some $\kappa>0$. The sieve still has dimension one after omitting the at most $k$ primes dividing $Q$. Its upper dimension bound stays uniform, and omitting these factors can only increase the lower bound for the sieve product. The lower-bound fundamental lemma, with level $L^\eta$, again leaves $\gg_{k,\epsilon}L^4/\log L$ pairs. A common prime divisor of $m,e$ lies outside $M_0Q$ and must be at least $L^\delta$ for a small fixed $\delta=\delta(\eta)>0$. The primitivity and twist multiplicity arguments above therefore apply uniformly. At most $k$ primes were omitted in addition to the fixed ones, so the ranks in the height argument are still bounded in terms of $k,\epsilon$. This proves the uniform distinct-field bound.

For example there are 11 good residues at each of 23 and 31, giving 121 joint residues modulo 713. The independent Python check verifies the Fourier phases as exact modular identities. In the number-field example at $D=-29{,}185{,}143$, all four cubics have noncube prime ideals at each of $5,23,31,37,43,59,61,71,97$. PARI checked all 36 classes and all 36 corresponding class-field splittings. The predicted linear-scale moment remains open even for a single test prime in a growing interval. [Exact residue and phase checks](check-fixed-prime-torus.py) · [Class-field checks](check-fixed-prime-torus.gp)

## Worked checks and remaining gap

| Parameter | Fundamental discriminant | Field computation |
|---|---:|---|
| $55$ | $-29{,}185{,}143$ | Quadratic class group $C_{390}\times C_6$. All four cubic groups are $C_3$. The four norm-five ideal coordinates are $1,1,2,1$ in the PARI bases. |
| $35/11^3$ | $-598{,}338{,}608{,}880{,}061{,}383$ | The nonic again has discriminant $D^3$ and type $(3,6)$ at 5. At denominator prime 11 its residue degrees are $1,1,1,2,2,2$, each with ramification index one. |

PARI built the first example's four class fields independently, verified splitting at 5 in all four, and matched the torus nonic to exactly one by field isomorphism. Python repeated all finite modular witnesses and counted the 54 group permutations. Four polynomial identities compile in pinned Lean 4.33.1 with only propext and Quot.sound. The global count is a written proof using the cited results. [PARI reproduction](check-fixed-prime-torus.gp) · [Python reproduction](check-fixed-prime-torus.py) · [Lean source](FixedPrimeTorus.lean)

In the moment sum each resulting discriminant contributes at least $36$ at every $\ell\in S$, since there are at least four cubics and at least four noncube classes. To prove the conjectured moment, the weighted count over **all** eligible fields divided by the full quadratic-field count must tend to $1/4$ in prime probability. Even that would settle only the $C_3^2$ moment at $p=3$. Syxtek (GitHub **Atlascassiel**), working with Codex. The ingredients include Hasse's cubic correspondence, the unramified Heisenberg theory of Nomura and Lemmermeyer, the twisting lemma of Dèbes and Legrand, the lower-bound sieve, and standard elliptic-curve height and descent theory. [Exact remaining estimate](CommonInertNonics.md#computing-the-moment-test-entirely-with-cubic-fields) · [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
