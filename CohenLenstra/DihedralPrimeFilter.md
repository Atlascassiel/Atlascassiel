# Recovering the quadratic rank from a dihedral field

I found a prime-splitting test that works for every odd prime $p$. Take a cyclic unramified degree-$p$ extension of an imaginary quadratic field $K$ and call it $L$. Its Galois group over $\mathbf Q$ is dihedral. Choose a degree-$p$ subfield $F$ of $L$. Among the unramified cyclic degree-$p$ extensions $E/F$, keep those for which the following pattern never occurs. A rational prime splits completely in $F$, then **exactly two** of its $p$ primes split completely in $E$. If $r$ is the $p$-rank of $\mathrm{Cl}(K)$, the exact number kept is

$$\frac{p^{r-1}-1}{p-1}.$$

This determines $r$ from any one such $F$. If $K$ has no such $L$, its rank is zero. At $p=5$ I checked a quintic field with six candidate extensions. Five small rational primes excluded five different candidates. The remaining extension has degree 25 over $\mathbf Q$, discriminant $280847^{10}$ and five real embeddings. [Certified field and prime calculations](check-dihedral-prime-filter.gp) · [Class-two lift used in the proof](ClassTwoCovers.md)

## Why exactly two split primes distinguish the fields

Let $\sigma$ generate $\mathrm{Gal}(L/K)$ and let $\tau$ be the reflection fixing $F$. Extending $E$ to $L$ gives a cyclic unramified character $v:\mathrm{Cl}(L)\to\mathbf F_p$, up to nonzero scalar. It is fixed by $\tau$. Conversely the $\tau$-fixed characters descend to $F$. Indeed on $p$-primary class groups the ideal norm followed by extension multiplies a fixed class by two. Norm after extension on the base also multiplies by two. This identifies $\mathrm{Cl}_p(F)$ with the fixed part and gives the assertion on characters.

Let $C$ be the normal closure of $E$ and $d$ the dimension of the span of $v,\sigma v,\ldots,\sigma^{p-1}v$. The field $C/L$ is the compositum of the corresponding conjugate cyclic extensions. Its Galois group is the dual of that span. Put $\Delta=\sigma-1$. The cyclic span has basis $v,\Delta v,\ldots,\Delta^{d-1}v$ and $\Delta^d v=0$, because $\Delta^p=0$. The last basis vector is fixed by $\sigma$. Reflection sends it to $(-1)^{d-1}$ times itself, since $\tau\Delta\tau^{-1}=-\sigma^{-1}\Delta$. A rotation-fixed character factors through the norm coinvariants of $\mathrm{Cl}_p(L)$, a subgroup of $\mathrm{Cl}_p(K)$ on which $\tau$ acts by negation. It follows that $d$ is even and $2\le d\le p-1$. [Furtwängler's norm theorem, Lemmermeyer Proposition 8](https://arxiv.org/pdf/math/0301387)

Let an unramified rational prime $q$ split completely in $F$. It splits completely in its normal closure $L$. Choose an element $g$ of $\mathrm{Gal}(C/L)$ representing its Frobenius. The $p$ relative Frobenius readings, in cyclic order, are

$$ (\sigma^i v)(g)=\sum_{j=0}^{d-1}\binom{i}{j}(\Delta^j v)(g),\qquad i=0,\ldots,p-1. $$

The number of zeros is exactly the number of primes of $F$ above $q$ that split in $E$. All $d$ coefficients range independently over $\mathbf F_p$ as $g$ varies. The binomial polynomials have distinct degrees $0,\ldots,d-1$ and invertible leading coefficients. Thus the possible lists are the values on $\mathbf F_p$ of **all** polynomials of degree less than $d$. Conditional on complete splitting in $L$, Chebotarev gives uniform counting of group elements for any conjugacy-invariant statistic, including the number of zeros. A nonzero affine polynomial has at most one zero. When $d>2$, the polynomial $i(i-1)$ has exactly two. This proves that the excluded pattern occurs with positive density exactly when $d>2$.

For example, if $Z$ counts these zeros and $0\le k\le p$, then

$$ \mathbf E\binom Zk=\binom pk p^{-\min(k,d)}. $$

Prescribing zeros at a given set of $k$ points imposes $\min(k,d)$ independent linear conditions by interpolation. At $p=5,d=4$ exactly 120 of the 625 polynomials have two zeros, giving probability $24/125$. At $d=2$ the probability is zero. [Exact polynomial counts for 3, 5 and 7](check-class-two-covers.py)

## Why the surviving count determines the quadratic rank

When $d=2$, $\mathrm{Gal}(C/K)$ has order $p^3$ and is nonabelian, because rotation acts nontrivially on the character orbit. Its commutator has order $p$ and is central. It has exponent $p$. Otherwise raising to the $p$-th power gives a nonzero map from its abelianization to its commutator. The class-two power formula makes this a homomorphism since $p$ divides $\binom p2$. Complex conjugation inverts the abelianization of this unramified extension and fixes the commutator. Such a nonzero map is impossible. Therefore this group is the Heisenberg group $N(C_p^2)$. Conversely an extension in the primitive-line action of this group has $d=2$ by its degree over $L$.

The maximal abelian subfield $M$ of $C/K$ is an unramified $C_p^2$-extension containing $L$. Each such $M$ has a unique normal lift $C$ by the class-two argument. For this fixed $L$, the associated primitive line is $\mathrm{Gal}(M/L)$. In the coset description exactly one degree-$p^2$ isomorphism class above the chosen $F$ corresponds to that line. The subgroup over $F$ is generated by this line, the center and a reflection, and the stabilizer is its normal subgroup generated by the line and the reflection. Their quotient is cyclic of order $p$. The relative extension is unramified because any finite inertia over $\mathbf Q$ has order at most two. The fixed $F$ has trivial automorphism group over $\mathbf Q$ since a reflection is self-normalizing in a dihedral group of order $2p$.

It remains to count the fields $M$ containing $L$. In the dual space of dimension $r$, the character line for $L$ must lie in a two-dimensional subspace. Such subspaces correspond to lines in the quotient of dimension $r-1$. This gives exactly $(p^{r-1}-1)/(p-1)$. Equivalently, the dimension of the reflection-fixed part of $\ker(\sigma-1)^2$ in $\mathrm{Hom}(\mathrm{Cl}(L),\mathbf F_p)$ is $r-1$. At $p=3$ all nonzero reflection-fixed characters have dimension two, giving Gerth's rank formula. At $p=5$ the full quintic rank can be larger. [Gerth, Theorem 3.4](https://bibliotekanauki.pl/articles/1393414.pdf) · [Kondo examples and Lemmermeyer's dihedral rank bounds](https://arxiv.org/pdf/math/0301387)

## Replacing an infinite prime test with a finite one

Fix $p$ and $0<\eta<1$. Among negative fundamental discriminants of absolute value at most $X$, at most $O_{p,\eta}(X^\eta)$ quadratic fields can fail the following simultaneous test for sufficiently large $X$. Set $M=p^p$ and

$$Y=\left\lceil(M\log(2X))^{2+2M^2/\eta}\right\rceil.$$

For every $F$ and every $E/F$ above each remaining quadratic field, searching primes $q\le Y$ detects the exactly-two pattern whenever $d>2$. The bound is a uniform existence result. Its exponent is large.

Indeed $[C:K]=p^{d+1}\le M$ and $|\operatorname{Disc} C|=|D_K|^{[C:K]}$ because $C/K$ is unramified. Every nontrivial Galois subfield of $C/\mathbf Q$ contains $K$. To see this, let $P=\mathrm{Gal}(C/K)$. A normal subgroup containing an element outside $P$ contains an involution. All involutions are conjugate. The normal subgroup then contains every commutator $[x,\tau]$, whose images in $P/\Phi(P)$ span this vector space because $\tau$ acts by negation and $p$ is odd. Here $\Phi(P)$ is the subgroup generated by commutators and $p$-th powers. By the finite $p$-group basis theorem these commutators generate $P$. The normal subgroup must be the whole group. Moreover $K$ is the unique quadratic subfield of every such nontrivial quotient, since its odd subgroup has index two.

Use Lemke Oliver and Alexander Smith's Theorem 1.9 with degree bound $2M$, discriminant bound $X^M$ and parameter $\eta/(2M)$. Every exceptional Galois field occurring here marks only its unique quadratic field. The number of marked fields is at most $X^{\eta/2+o(1)}$. For each remaining $C$, Proposition 1.10 gives the Chebotarev estimate for every conjugacy class through $Y$. If $d>2$, the two-zero polynomial yields at least one conjugacy class of density at least $1/(2M)$. For sufficiently large $X$ the relative-to-all-primes error tends uniformly to zero, so a witness prime exists. Conversely a genuine $d=2$ extension has no witness at any prime under consideration. [Lemke Oliver and Smith, Theorem 1.9 and Proposition 1.10](https://arxiv.org/html/2405.08383v1)

## What the quintic example verifies

Kondo's polynomial at $b=39$ is $x^5-2x^4+41x^3-79x^2+39x+1$. Lemmermeyer's table gives its class group and that of the quadratic field of discriminant $-280847$. PARI independently certified them as $C_{55}\times C_5$ and $C_{20}\times C_{20}$. The six lines in the quintic 5-character space therefore give six candidate extensions. Among 227 completely split rational primes through 20,000, the first two-prime witnesses for five lines were $71,373,223,23,397$ in the program's line order. The line $(1,1)$ had 29 primes with zero split blocks, 193 with one, and five with all five. Its uniqueness follows from the rank formula and the five actual exclusions. PARI constructed the corresponding field and verified its degree, signature $(5,10)$, discriminant, five automorphisms and unique quintic subfield. The smaller example at $D=-38047$ passed the same construction. [Field calculations](check-dihedral-prime-filter.gp) · [Published source of the input quintics, §9](https://arxiv.org/pdf/math/0301387)

For a given nontrivial quadratic group, the dihedral fields also supply its index-$p$ subgroups by the norm coinvariants. The recovered rank and those subgroup counts permit the same finite triangular inversion as in the cubic argument. In particular, let $B$ be a fixed abelian $p$-group of rank $s$ and $w_B=\prod_{i\ge1}(1-p^{-i})/|\operatorname{Aut}B|$. Count degree-$p$ dihedral fields with coinvariants isomorphic to $B$, and divide by the **number of quadratic fields** through the cutoff, using the quadratic discriminant for the cutoff. Classify them by the filtered rank above. The exact conjecture at $p$ is equivalent to all of the following limits together:

- Filtered rank $s$ has limiting count $w_Bp^{-s}/(p-1)$.
- Filtered rank $s-1$ has limiting count $w_B(1-p^{-s})/(p-1)$. For $s=0$ this count is zero.
- The proportion of quadratic fields with no unramified dihedral field above them tends to $w_{\{1\}}$.

For a fixed $B$ there are finitely many possible parent groups of size $p|B|$. The endpoint-marked extension count gives the two weights, and inversion in increasing order of the shortest cyclic factor recovers the ordinary frequency of every nontrivial parent. The last limit supplies the trivial target. The finite prime search through $Y$ can replace the infinite test in both joint counts. Even an exceptional quadratic field contributes at most $(p|B|-1)/(p-1)$ dihedral fields to a fixed kernel type, since its class group at $p$ must have order $p|B|$. Dividing by the number of quadratic fields gives an error $O_{p,B,\eta}(X^{-1+\eta})$. An exceptional case in which the surviving line count gives no integer rank may be recorded as unclassified. At $p=3$ the cubic count of Davenport and Heilbronn gives the probability normalization used in the earlier result. [Triangular inversion and extension weights](CubicClassDescent.md)

Syxtek (GitHub **Atlascassiel**), working with Codex. These joint counts and the zero-field frequency remain open in general.
