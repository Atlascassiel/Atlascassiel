# Three specified prime ideals in an imaginary quadratic class group

I constructed an imaginary quadratic family with a quotient $C_3^3$ of the ordinary ideal class group. In this quotient the prime ideals over **13, 19 and 37** form a basis. Inverting these three primes therefore drops the 3-rank of the full class group by exactly three. For some $\eta>0$, the number of distinct fields with these properties and absolute discriminant at most $X$ is

$$\gg X^{1/4}/(\log X)^{1-\eta}.$$

More generally, fix a finite list of sufficiently large primes and assign a vector of $\mathbf F_3^3$ to each. In this same lower bound, each can be required to split with a choice of prime ideal mapping to its assigned vector. Constants can depend on the prescribed primes. The finite test at the end treats small primes directly.

At $s=15/8$ the imaginary field has fundamental discriminant $-281999347707$ and class group $C_{1776}\times C_6\times C_6\times C_2$. Its 3-Sylow group is precisely $C_3^3$. The 13 lines of cubic characters give 13 pairwise nonisomorphic cubic fields with that same negative discriminant. PARI checked all 78 pairwise comparisons and all 39 prime decompositions. [Exact class groups, cubic fields and splitting checks](check-genus-three-classes.gp)

## A family of cubic characters

Use the conic $x^2/(-6)+y^2=1$. Put

$$x=\frac{12s}{1-6s^2},\qquad y=\frac{1+6s^2}{1-6s^2},\qquad u=-x^2/6=1-y^2,$$
$$b=-1712/375,\qquad c=3136/1125,\qquad F=5(u^2+bu+c).$$

Since $u\le0$ on the real line, $F>0$. Set $L=\mathbf Q(\sqrt F)$ and $K=\mathbf Q(\sqrt{-3F})$. The latter is the imaginary quadratic field of interest. The genus-three source has equation $w^2=F$. Removing a rational square gives the octic

$$P(s)=63504s^8+27000s^6-2403s^4+750s^2+49,\qquad F=\left(\frac{8}{15(1-6s^2)^2}\right)^2P(s).$$

Exact polynomial factorization shows $P$ is irreducible over $\mathbf Q$ and its discriminant has prime support $2,3,5,7,11$. Put $d_1=-30,d_2=5,d_3=-30$. Use the same three map formulas as in the first construction,

$$X=(d_1u,d_2(1-u),d_3c(1/u-1)),\qquad Z=(d_1x,d_2y,d_3cxy/u^2).$$

Writing $Y_i=Z_iw$, the points $(X_i,Y_i)$ lie on $Y^2=X^3+A_iX^2+B_iX$. Each row gives a point $(U_i,V_i)$ of order three and its tangent slope $m_i$.

| $i$ | $A_i$ | $B_i$ | $U_i$ | $V_i$ | $m_i$ |
|---|---:|---:|---:|---:|---:|
| 1 | $3424/25$ | $12544/5$ | $16$ | $1408/5$ | $68/5$ |
| 2 | $962/75$ | $-175/9$ | $25/9$ | $-220/27$ | $-23/5$ |
| 3 | $-2272/75$ | $-87808/45$ | $784/9$ | $-68992/135$ | $-76/5$ |

Let $L_i=V_i+m_i(X_i-U_i)$ and $\alpha_i=Z_iw-L_i$. Then $\alpha_i\bar\alpha_i=(U_i-X_i)^3$. Each $\alpha_i$ has every ideal valuation divisible by three outside $2,3,5,7,11$ by the tangent argument. At $15/8$ factorization of the three principal fractional ideals verifies divisibility at these five primes as well. This persists on small neighborhoods of the parameter at these primes. [Tangent and valuation argument](GenusThreeClasses.md) · [Symbolic and ideal checks](check-genus-three-classes.gp)

At the following three primes all $\alpha_i$ are units. The entries are their cubic characters for the indicated root of $F$ and primitive cube root $\zeta$. They persist at the chosen places when $s$ stays near $15/8$ locally.

| $q$ | $\sqrt F\bmod q$ | $\zeta$ | $e_1$ | $e_2$ | $e_3$ |
|---:|---:|---:|---:|---:|---:|
| 13 | 1 | 3 | 0 | 1 | 1 |
| 19 | 8 | 7 | 2 | 2 | 1 |
| 37 | 3 | 26 | 1 | 1 | 1 |

The matrix has nonzero determinant mod three. Thus the three $\alpha_i$ are independent modulo cubes in $L^\times$. This detects any cube relation directly, including in a real quadratic field with units of infinite order.

## Descent to unramified extensions of the imaginary field

Put $M=L(\zeta_3)=K(\zeta_3)$. The three classes remain independent over $M$ because $[M:L]=2$. Kummer theory gives a group $G=(\mathbf Z/3)^3$ over $M$ by adjoining their cube roots. The involution of $M/K$ inverts $\zeta_3$ and sends each $\alpha_i$ to its inverse times a cube. It acts trivially on $G$. The extension over $K$ is abelian, with a unique subgroup of order two. Its fixed field gives a Galois extension of $K$ with group $G$.

At primes away from three, cubical valuations make the Kummer extension unramified. Any ramification of order three over $K$ would persist after the quadratic base change to $M$. At three, put $N_i=U_i-X_i$. The three cubic polynomials

$$T^3-3N_iT+2L_i$$

have quadratic resolvent $K$. Indeed $\sqrt[3]{\alpha_i}+N_i/\sqrt[3]{\alpha_i}$ is a root and the discriminant is $-27(\alpha_i-\bar\alpha_i)^2$. At $15/8$ all three number fields have fundamental discriminant $-281999347707$. Equality with the quadratic resolvent discriminant means that the cyclic cubic extensions of $K$ are unramified, including above three. The three local cubic algebras and the quadratic algebra are constant on a sufficiently small 3-adic neighborhood by Hensel's lemma, or equivalently local constancy for separable polynomials. Thus the whole $G$-extension is unramified for every parameter with the prescribed local behavior. Class field theory gives the required quotient of the ordinary class group. [Hasse's correspondence and its local form, Belabas, Bhargava and Pomerance, Lemma 3.1](https://math.dartmouth.edu/~carlp/BBPnew23.pdf)

The 13 cubic fields correspond to nonzero character vectors up to sign. A test prime splits in one of these fields exactly when its row has scalar product zero with the character vector. Otherwise it is inert. The three rows form a basis, so four fields split at none of the three primes, six split at one, and three split at two. The thirteen fields together account for every cubic field of this fundamental discriminant in the displayed example, by its certified 3-rank. For other parameters the full class group can have higher rank. The prime classes themselves have independent images already in the quotient $G$, hence are independent in $\mathrm{Cl}(K)/3\mathrm{Cl}(K)$. Passing to the class group with these primes inverted kills exactly their three-dimensional span.

The homogeneous octic $e^8P(a/e)$ bounds the absolute discriminant of $K$ by a constant times $H^8$ for $|a|,e\le H$. The irreducibility, genus, finite local conditions and field repetition argument in the first construction apply here to the twist $-3P$. They give the stated lower count. They also give $\gg_j X^{1/4}(\log\log X)^j/\log X$ with bounded ramification for each fixed $j\ge0$. [Counting proof](GenusThreeClasses.md)

## Prescribing more prime ideals

Consider the same construction over $\mathbf Q(s)$ and the mirror curve $C':v^2=-3F$. The three tangent functions have divisors divisible by three even over the algebraic closure. Their divisor classes divided by three are independent. Indeed, each is the pullback of a nonzero 3-torsion point under a degree-four map. Changing the signs of $x$ and $y$ gives the three distinct nontrivial sign characters, as in the first construction. Each nontrivial product therefore defines a nontrivial geometric Kummer extension. Descent gives a geometrically connected, unramified cover $Y\to C'$ with constant Galois group $G$. Its genus is $1+27(3-1)=55$. [Degree and independence proof](GenusThreeClasses.md)

Outside a fixed finite set of primes the smooth curves, the cover and this action have good reduction. Fix such a prime $q$ and $g\in G$. Twist the cover over $\mathbf F_q$ by the homomorphism sending Frobenius to $g$ (or $-g$ under the inverse convention). The twist has genus 55 and remains geometrically connected. The Weil bound gives at least $q+1-110\sqrt q$ rational points on it. A constant independent of $q$ bounds the points over the finitely many excluded values of $s$, since the map to the parameter line has degree 54. For sufficiently large $q$ a rational point survives. Its image on $C'$ gives a split quadratic prime and Frobenius $g$ at one of its two places. Each finite congruence on $s$ can be combined with all the others by the Chinese remainder theorem. The count above holds with the combined conditions. [Dèbes and Legrand, twisting covers and prescribed Frobenius](https://pro.univ-lille.fr/fileadmin/user_upload/pages_pros/pierre_debes/A51-DebesLegrand2.pdf)

A direct residue calculation found all 27 vectors at 365 of the 425 primes from 13 through 3000, including every prime from 701 through 3000. At 691 the tested affine parameters gave 26. When $q\equiv1\bmod3$, reduce the $\alpha_i$ at a chosen square root of $F$. If a value vanishes, its conjugate is a unit and has the opposite cubic logarithm, by the norm identity. When $q\equiv2\bmod3$ and $-3F$ is square, calculate over $\mathbf F_{q^2}$, writing $\delta^2=-3$, $\zeta=(-1+\delta)/2$, and $w=\sqrt{-3F}/\delta$. Frobenius over that residue extension is twice the Frobenius at the split place of $K$, so multiply the three cubic logarithms by $2\bmod3$ to recover the vector. Conjugating the place negates it. [Finite-prime enumeration of the affine parameters with defined coordinates](check-three-class-primes.py)

## A family where both mirrors have rank at least three

For the negative $F$ in my first construction, apply the same cubic procedure at $s=13/28$. The original imaginary field has discriminant $-19654992378692$ and class group $C_{24060}\times C_6\times C_6\times C_2$. Its real mirror has discriminant $58964977136076$ and group $C_{12}\times C_6\times C_6\times C_2$. Both 3-Sylow groups are exactly $C_3^3$. Thirteen independently tested cubic fields have the positive discriminant. The prime rows at 31, 37 and 73 are $(2,0,0),(2,0,1),(2,2,1)$ for the choices in the certificate.

All three source ideals are cubes locally, including at three, as checked at the center. These conditions, the three independent residues, the nonsplitting of 2 in the imaginary field, and the three unramified local cubic algebras at three persist. The ideal argument gives three ordinary classes in the imaginary field. The Kummer argument gives an unramified $C_3^3$ quotient over the real mirror. An odd-order Galois group cannot ramify at a real place. The counting argument gives the same lower bound for **pairs** of mirror fields in which both ranks are at least three. In the positive-source example at $15/8$ the real mirror instead has rank two and the imaginary field has rank three. [Independent certificates for both pairs](check-genus-three-classes.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex. The field counts, geometric cover and specialization are written arguments. The finite certificates establish the exact examples and prime behavior. The limiting frequency for each fixed original 3-Sylow group remains open.
