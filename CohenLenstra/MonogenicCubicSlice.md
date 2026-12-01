# What three equal cubic discriminants give in the maximal quadratic order

Davis, Spearman and Yoo constructed three distinct monogenic cubic fields with the same discriminant. I traced all three to the imaginary quadratic field of fundamental discriminant. In the parameter range below they produce **one** line of order-three classes. The two apparent generators are inverses. In the resulting two-parameter family, the least norm grows like $\sqrt d$ and the raw conductor grows like $d^{1/4}$. There are asymptotically $c\sqrt X$ distinct fields in a fixed sector, with $c>0$. Pairs of different lines both coming from that sector contribute only $O_\epsilon(X^{3/8+\epsilon})$. [Davis, Spearman and Yoo, Theorem 1](https://www.numdam.org/articles/10.5802/jtnb.1061/) · [The full equal-discriminant count still required](CubicCollisionFactors.md)

## Descent to the maximal order

Take positive integers $k,e$ prime to three, with $1/5<e/k<1/3$. Put

$$
 d=3k^4-6k^2e^2-e^4,\quad D=-d,\quad b_0=3k^2+e^2 .
$$

Assume $kd$ is squarefree. Then $\gcd(k,e)=1$ and $k,e$ have opposite parities, since two odd parameters make $4\mid d$. Thus $d=3\bmod4$ and $D$ is fundamental. Davis, Spearman and Yoo's three monic cubics have ordinary discriminant $3^5 k^2d$. Their integer-matrix reduced discriminant is $-9k^2d$. Passing to the quadratic maximal order removes the square $(3k)^2$.

Write $a_j=k+je$ and $\alpha_j=(b_0+6jke+\sqrt D)/2$ for $j=-1,0,1$. These are algebraic integers of norm $3k\,a_j^3$. Each has imaginary coefficient one in an integral basis, so its principal ideal has no rational prime ideal factor of the form $(p)$. All primes dividing $3k$ split. At a prime dividing $k$ this follows from $D=e^4\bmod p$ and $\gcd(k,e)=1$ for odd $p$. At three it follows from $D=1\bmod3$. If $2\mid k$, then $D=1\bmod8$, so two splits also. The three elements agree modulo $3k$. Let $\mathfrak B=(3k,\alpha_0)$, of norm $3k$. Prime ideal factorization then gives

$$
 (\alpha_j)=\mathfrak B I_j^3,\qquad I_j=(a_j,\alpha_j),\qquad N(I_j)=a_j .
$$

Indeed only one prime over a split rational prime can occur in a primitive ideal. Removing $\mathfrak B$ leaves norms with exponents divisible by three. At a ramified prime a primitive ideal has exponent at most one, so none remain. This proves the factorization even when $3\mid a_j$.

The relation $\alpha_0^2-b_0\alpha_0+3k^4=0$ gives an exact identity

$$
 \alpha_{-1}\alpha_0\alpha_1=(\alpha_0-3k^2)^3.
$$

Taking ideals and using the torsion-free ideal group gives $\mathfrak B I_{-1}I_0 I_1=(\alpha_0-3k^2)$. Dividing by $\mathfrak B I_0^3=(\alpha_0)$ proves that the classes $[I_{-1}/I_0]$ and $[I_1/I_0]$ are inverse. Both are killed by three. [Cube identity in Lean](MonogenicCubicSlice.lean)

The ideal $I_{-1}\bar I_0$ represents the first class. Its normalized reduced Hessian has coefficients

$$
 a=k(k-e),\qquad b=k^2-2ke-e^2,\qquad c=k^2-e^2.
$$

To check the middle coefficient, $b=-b_0\bmod 2k$ and $b=b_0-6ke\bmod 2(k-e)$. These specify the two coprime ideal factors, up to simultaneous conjugation. Substitution gives $4ac-b^2=d$, and $0<b<a<c$ in the selected sector. Hence this ideal attains the least norm and is nonprincipal since $a>1$. Its cube has generator $k^3\alpha_{-1}/\alpha_0=k^3-e\bar\alpha_0$ with raw conductor $e$. The unique folded integer-matrix cubic for this mark is

$$
 (A,B,C,E)=(e,\ e-k,\ e-k,\ 2e).
$$

In particular no common ramified prime divides the least norm. The normalized norm $a/\sqrt d$ and conductor $e/d^{1/4}$ are functions of the same parameter $t=e/k$. Their values are $(1-t)/\sqrt{3-6t^2-t^4}$ and $t/(3-6t^2-t^4)^{1/4}$ respectively. Both stay bounded above and away from zero here. [Cubic normalization and conductor](CubicHessianDistribution.md)

## Counting this family and its coincidences

Let $F(k,e)=3k^4-6k^2e^2-e^4$, and further restrict $k=1\bmod6$, $e=2\bmod6$. Write $\Omega=\{(u,v)>0:1<F(u,v)\le2,\ 1/5<v/u<1/3\}$. Define $G(k,e)=kF(k,e)$ and $\rho(p^2)=\#\{(u,v)\bmod p^2:G(u,v)=0\bmod p^2\}$. The number of parameter pairs in $X^{1/4}\Omega$ with $G$ squarefree is asymptotic to

$$
 c\sqrt X,\qquad
 c=\frac{\operatorname{area}(\Omega)}{36}
   \prod_{p\ge5}\left(1-\frac{\rho(p^2)}{p^4}\right)>0 .
$$

The polynomial $t^4+6t^2-3$ is Eisenstein at three, so $F$ is an irreducible quartic and $G$ has distinct irreducible factors of degrees one and four. The squarefree-value theorem for binary forms applies in a box of height $O(X^{1/4})$. To localize to $\Omega$, first impose the finitely many small-prime congruences. Lattice points in the residue classes have the stated area density. The large-prime cost is bounded by the difference of the finite-sieve and squarefree counts in the surrounding box, which tends to zero as a proportion when the prime cutoff increases. The congruences at two and three already exclude their squares, and $G(1,0)=3$ rules out a fixed square at all other primes. At good primes the excluded proportion is $O(p^{-2})$ by smooth lifting of the finitely many projective roots and the common-zero residue. [Xiao, Theorem 1.1 and the binary squarefree-value sieve](https://arxiv.org/html/1505.05587)

For coincidences, the projective quartic surface $F(k,e)=F(k',e')$ is smooth. Indeed, the two partial derivatives of a squarefree homogeneous binary quartic cannot vanish simultaneously except at the origin. On a rational line on this surface, the two pairs of coordinates are linear maps in two parameters. If a projection has rank two then the other must have rank two as well, since a quartic with distinct roots cannot be a pure fourth power. The line is then the graph of a rational linear automorphism of $F$. If both projections have rank at most one, their two linear parameters must be independent for the image to be a line. This would require a rational root of $F$, which does not exist.

The projective rational automorphism group of the roots acts faithfully on the two real roots. A nonidentity rational fractional linear map fixing even one of the roots would give a quadratic equation for a number of degree four. The map $t\mapsto-t$ exchanges the two real roots, so it is the only nonidentity possibility. The rational scalar factors preserving $F$ are $\pm1$. The rational lines therefore only change signs of $k,e$. No such line gives two distinct positive parameter pairs. A rational point on a nonrational line lies also on a distinct conjugate line. There are only finitely many lines on this smooth quartic, giving $O(1)$ such projective points.

All four coordinates are $O(X^{1/4})$. A squarefree value makes the integer coordinates primitive. The quartic surface bound away from its lines is $O_\epsilon(B^{3/2+\epsilon})$ at height $B$. Thus all distinct pairs together contribute $O_\epsilon(X^{3/8+\epsilon})$. Removing repeat parameters costs at most this many, which proves the same $c\sqrt X$ asymptotic for distinct fields. This argument controls actual equal discriminants at the central norm scale inside this particular linear family. It leaves open coincidences with the other cubics in the same field. [Stewart and Xiao, equation (2.5), following Salberger](https://arxiv.org/html/1605.03427)

## An example with other lines in the same field

At $(k,e)=(29,8)$ one has $d=1{,}794{,}803$. PARI gives the class group $C_{174}\times C_3$. The four inverse pairs have the following reduced forms and raw conductors.

| Least norm $a$ | $b$ | $c$ | Raw conductor |
| ---: | ---: | ---: | ---: |
| 77 | 23 | 5,829 | 1 |
| 371 | 131 | 1,221 | 1 |
| 583 | 505 | 879 | 21 |
| 609 | 313 | 777 | 8 |

The descent produces the last row. The first two rows give an actual pair of independent classes with **the same raw conductor one**. Across $k\le500$ the test verified 2,289 reduced marks in 2,289 distinct fields. It computed the full class group for 56 small parameters, eight of which had rank at least two. For eight parameter pairs it also checked all three original cubic field discriminants and every pairwise nonisomorphism. Four Lean identities passed. [PARI code and full four-line enumeration](check-monogenic-cubic-slice.gp) · [Lean identities](MonogenicCubicSlice.lean)
