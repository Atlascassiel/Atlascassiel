# A lower bound for quadratic fields with a quotient of type $C_9\times C_3$

Let $M(X)$ count imaginary quadratic fields of absolute fundamental discriminant at most $X$ whose ideal class groups admit a quotient isomorphic to $C_9\times C_3$. The construction below gives a constant $c>0$ for which

$$M(X)\ \ge\ c\,X^{1/3}$$

for all sufficiently large $X$. The bound also holds with $2,3,7,17$ all required to ramify. I constructed a genus-two curve with two elliptic quotients and checked its local conditions. I combine a class-group specialization theorem of Gillibert and Levin, as stated by Kulkarni and Levin, with Stewart and Top's theorem on squarefree values of binary forms. An independent genus-three construction appears below. The polynomial certificates have Lean proofs. The field count uses the mathematical argument and published theorems cited here. [Lean certificates for the two covers](MixedBielliptic.lean) · [Kulkarni and Levin, Theorem 4.1](https://arxiv.org/pdf/2111.15582) · [Stewart and Top, Theorem 1](https://doi.org/10.1090/S0894-0347-1995-1290234-5)

## A genus-two curve and the exponent $1/3$

Use the smooth projective curve $C$ with affine equation $y^2=J(x)$, where

$$J(x)=-24x^6-1943x^4-52506x^2-472311.$$

Its polynomial discriminant is $-2^{31}3^{19}7^9 17^3$. Consequently $C$ has genus two and has good reduction outside $2,3,7,17$. The polynomial is strictly negative at every real parameter. The following rational functions give maps to two elliptic curves. Each map has degree two since the first coordinate determines $x^2$ and the second then determines $y$ once $x$ is chosen. The rational maps extend over the smooth projective models.

| Elliptic curve | Image of $(x,y)$ | Rational torsion point |
| --- | --- | --- |
| $E_1:\ Y^2=X^3+139941X+543775734$ | $(-5829-216x^2,648y)$ | $P=(-645,-13608)$ of order 9 |
| $E_2:\ Y^2=X^3-1259739X-14699579274$ | $(-17502-472311/x^2,472311y/x^3)$ | $Q=(4107,-222264)$ of order 3 |

The group law gives $2P=(3891,244944)$, $3P=(3,-23328)$, $9P=0$, and $2Q=-Q$. Pulling an elliptic divisor class back along a degree-two map and then pushing it forward doubles that class. Thus pullback preserves the orders of $P$ and $Q$. The involution $(x,y)\mapsto(-x,y)$ fixes the first map and negates the second. Any element in both pulled-back cyclic subgroups would be equal to its own negative. Their orders are odd, so their intersection is trivial. This gives $C_9\times C_3$ in the rational torsion of the Jacobian. The two-map construction uses the approach of Howe, Leprévost and Poonen. Their §3.6 also constructs a family of genus-two Jacobians with this torsion. [Howe, Leprévost and Poonen](https://math.mit.edu/~poonen/papers/large.pdf) · [Exact maps, point orders and field checks](check-mixed-bielliptic.gp)

The curve has no real point. To use it for class groups, I checked nonsplitting directly at each possible bad prime. In this table $v_p$ is the exponent of $p$ in a rational number. An odd exponent makes the number a nonsquare in $\mathbb Q_p$. At 2, an odd unit congruent to 3 modulo 8 is also a nonsquare.

| Prime $p$ | Parameter $t$ | $v_p(J(t))$ | Witness |
| ---: | ---: | ---: | --- |
| 2 | $1/2$ | $-4$ | $2^4J(1/2)\equiv3\pmod 8$ |
| 3 | $1/3$ | $-5$ | odd valuation |
| 7 | $0$ | $3$ | odd valuation |
| 17 | $0$ | $1$ | odd valuation |

The nonsquare condition persists in a neighborhood of each parameter. By weak approximation, choose a rational $t_0$ lying in all four neighborhoods for their respective primes. Apply Theorem 4.1 to the degree-two map $x-t_0$ with $m=3$ and $m=9$. Remove the union of its two exceptional thin sets. A finite union of thin sets is thin. Theorem 1.2 allows this exclusion together with the four local neighborhoods. Each resulting field is imaginary and has just one prime above each bad prime. Its group of units with denominators allowed at the bad primes has rank equal to the number of bad primes. The correction in Theorem 4.1 is therefore zero. In the same fields, the class group has 3-rank at least two and 9-rank at least one. Its invariant factors give a quotient $C_9\times C_3$. [Kulkarni and Levin, Theorems 1.2 and 4.1](https://arxiv.org/pdf/2111.15582)

For height at most $B$, Theorem 1.2 gives at least $c_1B^2/(\log B)^2$ distinct fields. The integer $b^6J(a/b)$ has absolute value at most $c_2 B^6$ after a fixed translation. Thus this first argument gives $M(X)\ge c_3 X^{1/3}/(\log X)^2$. In explicit specializations, $x=8$ gives discriminant $-18{,}082{,}679$ with certified invariant factors $1278,6$. At $x=1/6$ the factors are $486,54,2$ for discriminant $-22{,}104{,}259{,}764$. [Reproduction script](check-mixed-bielliptic.gp)

## Removing the logarithmic factor

Write $L(a,b)=b^6J(a/b)$, a negative definite integral binary sextic. Use the Chinese remainder theorem to impose these four residue classes on $(a,b)$.

| Modulus | Pair $(a,b)$ |
| ---: | ---: |
| $32$ | $(1,2)$ |
| $9$ | $(1,3)$ |
| $7^4$ | $(0,1)$ |
| $17^2$ | $(0,1)$ |

They force the valuations of $L$ at $2,3,7,17$ to be $2,1,3,1$. The odd part $L/4$ is 3 modulo 8. Thus the largest fixed square dividing all the values on this residue class is $14^2$. To see that no other prime $p$ contributes, impose $(a,b)\equiv(1,0)\bmod p$ as well. This gives $L(a,b)\equiv-24\not\equiv0\bmod p$ for every prime outside the four listed.

Stewart and Top's Theorem 1 counts distinct squarefree integers $s$ for which $L(a,b)=14^2 s$ on this fixed residue class. Its hypotheses hold for a form of degree six with nonzero discriminant at $k=2$, including an irreducible sextic factor. Their lower bound is $c_4 Y^{2/6}$ for $|s|\le Y$. Every such $s$ is negative, has $s\equiv3\bmod 8$, and is divisible by $3,7,17$. The corresponding fundamental discriminant is $4s$. [Stewart and Top, §§5–6 and inequality at the end of the proof of Theorem 1](https://doi.org/10.1090/S0894-0347-1995-1290234-5)

It remains to exclude the exceptional parameters in the specialization theorem. Use Theorem 4.1 for the $x$-map itself and take the union of its thin sets for $m=3,9$. For a representation of $s$, the inequality $24\max(|a|,|b|)^6\le |L(a,b)|=196|s|$ bounds the height of $a/b$ by a constant times $Y^{1/6}$. The thin set contains at most $O(Y^{1/6})$ such rational parameters. Each parameter gives a single quadratic square class since $b^6$ is a square. Removing those parameters leaves at least $c_5Y^{1/3}$ distinct fields for large $Y$. Every remaining field meets the four local conditions and both rank inequalities. Taking $Y=X/4$ proves the stated bound. [Kulkarni and Levin, Lemma 3.2 and Theorem 4.1](https://arxiv.org/pdf/2111.15582)

## An independent genus-three construction

Use the smooth projective model of $y^2=F(x)$, where

$$F(x)=64x^7+196x^6+264x^5+216x^4+120x^3+45x^2+10x+1.$$

The polynomial has discriminant $-2^{30}3^6$. Its odd degree gives genus three and one rational Weierstrass point $O$ at infinity. Write $q=x+1$, and set

$$a=18x^4+20x^3+15x^2+6x+1,\qquad b=-6x^4-8x^3-3x^2,\qquad v=4x^3+6x^2+4x+1.$$

The identity $q^2F=a^2+64x^9=b^2+v^3$ supplies both classes. The Jacobian consists of degree-zero divisors modulo divisors of rational functions. A divisor records the zeros and poles of a function with multiplicities. At $O$, the pole orders of $x$ and $y$ are 2 and 7.

* Take $P=(0,1)$. The product $(qy-a)(qy+a)=64x^9$, and $qy+a$ takes value 2 at $P$. The first factor has a zero of order nine at $P$ and its only pole is of order nine at $O$. Thus $9[P-O]=0$.
* For each of the three roots $r$ of $v$, take the point $(r,b(r)/q(r))$. Let $E$ be their sum. The divisor $E$ is rational since its points are stable under Galois conjugation. The roots are simple and $bq$ is nonzero at each root. The identity $(qy-b)(qy+b)=v^3$ gives $3[E-3O]=0$.
* Every function regular away from $O$ has the form $s(x)+y t(x)$ with polynomial $s,t$ over the algebraic closure. Their pole orders have opposite parity. At pole order at most six, only polynomials in $x$ occur. In particular there is no function of pole order exactly three. Consequently $[P-O]$ has exact order nine, and $[E-3O]$ has exact order three.
* To check independence, write $P'=(0,-1)$. The divisor of $x$ gives $[P'-O]=-[P-O]$. If the class of $E-3O$ were either sign of $3[P-O]$, then $E+3P-6O$ or $E+3P'-6O$ would be principal. Its function would be a polynomial in $x$. A polynomial vanishing at $P$ vanishes at $P'$ with the same multiplicity, and $E$ avoids both points since $v(0)=1$. This rules out both signs. The two classes generate $C_9\times C_3$.

I independently added the divisor classes over the rationals using Cantor's algorithm. The 27 sums are distinct. The script also checks squarefreeness, both norm identities and the divisor supports. [Executable verification](check-mixed-curve.gp)

## Getting both ranks in the same quadratic fields

For a finite abelian group $A$, its $m$-rank is the largest $r$ such that $A$ contains $(C_m)^r$. Our Jacobian has 9-rank at least one and 3-rank at least two. Applying two separate existence estimates would leave their intersection undetermined. Instead use the degree-two map to the $x$-line and apply Kulkarni and Levin's Theorem 4.1 for $m=3$ and $m=9$. The union of the two exceptional thin sets is thin. Their Theorem 1.2 permits removal of this one union while imposing the same local conditions on the same fields. [Kulkarni and Levin, §4](https://arxiv.org/pdf/2111.15582)

For this second construction the rational Weierstrass point permits the local conditions in the authors' proof of Theorem 1.3. A real interval selects imaginary fields and each bad prime ramifies. The discriminant now grows at most as a constant times $B^8$. This gives $M(X)\ge c_3X^{1/4}/(\log X)^2$ for sufficiently large $X$. [Kulkarni and Levin, proof of Theorem 1.3](https://arxiv.org/pdf/2111.15582)

In each such class group one cyclic factor has order divisible by nine, and another has order divisible by three. Projection onto these factors and reduction of their orders gives the required quotient. Each qualifying field contributes at least $108$ surjections because $C_9\times C_3$ has $108$ automorphisms. I also checked three individual specializations using certified class groups.

| Parameter $x$ | Fundamental discriminant | Class-group invariant factors |
| ---: | ---: | --- |
| $-41$ | $-45{,}168{,}894{,}395$ | $18360,3$ |
| $-33$ | $-38{,}820{,}819{,}956$ | $9072,6,2$ |
| $-25$ | $-21{,}579{,}314{,}664$ | $2628,6,2,2$ |

## Gap to the Cohen–Lenstra prediction

Let $T_D$ and $U_D$ count the ideal classes killed by 3 and 9. I proved in Lean that $(U_D-T_D)(T_D-3)$ counts the surjections to $C_9\times C_3$, interpreting the product as zero when $T_D=1$. The first factor counts maps onto $C_9$. A second character gives an independent $C_3$ quotient exactly when it does not factor through the first map. My ordinary-moment reduction asks whether the sum of these products is asymptotic to the number of imaginary quadratic fields. The lower bound above grows more slowly. Establishing the corresponding mean for every odd-prime target would prove the full theorem. [Lean counting identity for every prime power](MixedQuotientPairs.lean) · [Exact field-moment implication](ExactOrdinaryCriterion.lean)

Syxtek (GitHub **Atlascassiel**), working with Codex. The use of rational torsion on Jacobians to count quadratic class groups and the quantitative specialization theorems come from the cited authors.
