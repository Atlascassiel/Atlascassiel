# The first prime that reveals a larger 3-group

In a family with two known independent cubic characters, an additional prime can prove that the class group has a third independent direction or a cyclic factor of order at least nine. For each larger group, at least two thirds of the primes splitting in both marked cubics give one of these witnesses, in the prime-density limit for that field. In a complete window of 9,172 fields, every one of the 4,708 larger groups has a witness through **1,237**. I also obtained the limiting distribution of the first prime that splits in the two cubics as the *field* varies. The remaining question concerns its ideal class and those of the other commonly split primes. [Certified class groups](SexticFullGroups.md) · [Extension to every target in the original question](MarkedQuotientFilter.md)

## Which fields and which primes?

Use distinct fields $K=\mathbf Q(\sqrt D)$ with $X<|D|\le2X$, $D=-3F(s,v)$ and

$$F(s,v)=s^6-56s^3v^3+676v^6.$$

Take $s,v>0$ odd, $1\le s/v\le12/5$, $3\nmid s$, $3\parallel v$, $v>3$, $5\mid s+v$, $5\nmid v$, and $F(s,v)$ squarefree. The two cubics $f_i(z)=z^3-3a_i z-b_i$ with $(a_1,b_1)=(sv,s^3-26v^3)$ and $(a_2,b_2)=(3sv,s^3+26v^3)$ have field discriminant $D$. Their Galois closures are independent unramified cyclic cubics over $K$. The prime classes above 2 and 5 span their common quotient $C_3^2$. Call an unramified rational prime **commonly split** if both cubics split completely there. Its two ideal classes in $K$ are inverses. Membership in a power subgroup is the same for either choice. [Field discriminants, independence and local behavior at 2, 3 and 5](FirstPrimeTwoPairs.md)

Write $A=\mathrm{Cl}(K)$ additively. Let $r=\dim_{\mathbf F_3}(A/3A)$, and let $t$ count its 3-primary cyclic factors with order at least nine. For the kernel $B$ of the two marked characters, $9A\subset3A\subset B$. A commonly split prime represents a class in $B$. The group indices give the following limiting fractions among these primes in each fixed field.

| Class of a prime ideal | What it proves | Fraction |
|---|---|---:|
| Outside $3A$ | The rank exceeds two | $1-3^{2-r}$ |
| In $3A$ and outside $9A$ | A cyclic factor has order at least nine | $3^{2-r}(1-3^{-t})$ |
| In $9A$ | The prime passes both power tests | $3^{2-r-t}$ |

Indeed $[A:B]=9$, $[A:3A]=3^r$ and $[A:9A]=3^{r+t}$. Chebotarev in the corresponding unramified class fields gives densities $1/18$, $1/(2\cdot3^r)$ and $1/(2\cdot3^{r+t})$ among rational primes. Take the differences and divide by $1/18$. Thus $A_3=C_3^2$ exactly when every commonly split prime represents a ninth power. Otherwise a witness has rational-prime density at least $1/27$.

There is also a growing cutoff across fields. For fixed $0<\epsilon<1/3$ take $Y=\lceil(9\log(4X))^{2+162/\epsilon}\rceil$. Outside $O_\epsilon(X^\epsilon)$ fields in the window, each of the three rational-prime proportions through $Y$ differs from its field density by $o(1)$ uniformly. For $3A,9A$ this follows from the averaged dihedral character estimate already applied to these very power subgroups. For $B$ the same orthogonality argument uses the nine characters of the marked quotient. The two-dimensional constituents have cyclic rotation order at most nine and a unique quadratic subfield. The division by the quotient size bounds the summed errors uniformly. Since the family has order $X^{1/3}$ fields, its exceptional share tends to zero. In particular, for almost all its larger groups at least $(1/27-o(1))\pi(Y)$ primes give witnesses. [Details of the uniform character estimate](SplitPrimeReadings.md) · [Lemke Oliver and Smith, Definition 1.8 and Theorem 1.9](https://arxiv.org/abs/2405.08383)

## The first commonly split prime as the field varies

For a prime $q>5$, count directions $[s:v]\in\mathbf P^1(\mathbf F_q)$. Let $n_q$ count those with both cubics split into three distinct roots; let $r_q$ count zeros of $F$. At each good prime $q\ne13$, define $\alpha_q=n_q/(q+1-r_q/q)$. Set $\alpha_2=\alpha_3=\alpha_5=0$ and $\alpha_{13}=n_{13}/13$. These are exact local probabilities. Above 5 a squarefree value requires a primitive pair. Every non-root direction has equal weight. At a simple root exactly $1/q$ of its lifts modulo $q^2$ are discarded. At 13 the only root direction is $s=0$, since 4 is a noncube modulo 13. All lifts in that direction have $13^2\mid F$. [Local squarefree sieve and collisions](SexticCharacterDigits.md)

If $L(K)$ is the first commonly split prime, its limiting probability at $q$ is

$$\Pr(L=q)=\alpha_q\prod_{\ell<q}(1-\alpha_\ell).$$

Indeed the Chinese remainder theorem makes any fixed collection of the local conditions independent in the squarefree parameter count. The established squarefree sieve transfers the result to distinct fields. In the exceptional case of two different representations choose the lexicographically first pair; the number of such coincidences is $o(X^{1/3})$. In fact the sieve through $T=\lfloor(\log X)/40\rfloor$ has error $O((\log X)^{-1/2})$ in total variation for these same residue pairs. Requiring $3\parallel v$ changes only a fixed local modulus. The integral point count and square-divisor error apply to every union of residue classes simultaneously. The estimates below give $\alpha_q=1/18+O(q^{-1/2})$. Therefore the limiting tail satisfies

$$\frac{\log\Pr(L>T)}{\pi(T)}\longrightarrow\log(17/18).$$

Every finite factor has $\alpha_q<1$. At a good prime, the bound below gives $18 n_q\le q+1+20\sqrt q-9r_q<18(q+1-r_q/q)$ since $20\sqrt q<17(q+1)$. The factors at 2, 3, 5 and 13 are explicit. The limiting mass beyond the sieve cutoff is smaller than any power of $1/\log X$ for large $X$. Truncating both distributions there shows the law of $L$ converges in total variation at rate $O((\log X)^{-1/2})$. [Squarefree estimate of Xiao](https://arxiv.org/abs/1505.05587) · [Collision bound of Stewart and Xiao](https://arxiv.org/abs/1605.03427)

| Prime cutoff | Limiting fraction with a common prime by the cutoff | Observed in 9,172 fields |
|---:|---:|---:|
| 7 | 0.12500000 | 1,113 |
| 13 | 0.19230769 | 1,640 |
| 31 | 0.34274038 | 3,008 |
| 97 | 0.66276436 | 6,057 |

Here $\alpha_7=1/8$ and $\alpha_{13}=1/13$. A common prime certifies only the splitting condition. Its ideal class must still be tested against $3A$ and $9A$.

## Four curves for the local factor

Work in characteristic zero or over an algebraically closed field of characteristic $q>3$ with $q\ne13$, taking the algebraic closure for the geometric calculation. Put $t=s/v$ and $P=t^6-56t^3+676$. The curve $C:y^2=P$ has genus two, since $P$ has six distinct roots. Write $P_\pm=(0,\pm26)$ and label $\infty_\pm$ by the sign of $y/t^3$. Set

$$u=(t^3-26+y)/2,\qquad v_0=(t^3+26+y)/2.$$

Their norms to the $t$-line are $t^3$ and $27t^3$. Each has its only pole, of order three, at $\infty_+$. Its only zero, also of order three, is $P_+$ for $u$ and $P_-$ for $v_0$. The divisor classes $P_\pm-\infty_+$ are independent of order three. Each is nonzero since a degree-one map from a genus-two curve to a line is impossible. Their difference is represented by $P_+-P_-$, also nonzero. Their sum is represented by $\infty_- -\infty_+$ by the divisor of $t$, again nonzero. This rules out all four possible dependent directions. A cubic power relation between $u$ and $v_0$ would give one of those trivial divisor classes.

Kummer theory now gives degree nine on adjoining their cube roots. Every valuation of their divisors is a multiple of three, so the cover is unramified in this characteristic. Riemann–Hurwitz gives genus $9(2-1)+1=10$. The roots of each original cubic are $\zeta^j U+\zeta^{-j}a/U$ for $j=0,1,2$, where $U$ is its chosen radical and $\zeta$ a primitive cube root of unity. Conversely the three roots recover $U$ by the discrete Fourier formula over the geometric base. The geometric group over the $t$-line thus has order 18. The two equal discriminants force the arithmetic group to lie in the group of pairs in $S_3^2$ with equal signs, also of order 18. Equality gives a regular splitting field. Its quadratic curve over $\mathbf F_q$ is $C':w^2=-3P(t)$. [Kummer theory](https://stacks.math.columbia.edu/tag/09I6) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

The four cubic quotients have projective plane models $E_i:z^3-3a_i z-b_i=0$ with these coefficients:

| $i$ | $a_i$ | $b_i$ |
|---:|---|---|
| 1 | $sv$ | $s^3-26v^3$ |
| 2 | $3sv$ | $s^3+26v^3$ |
| 3 | $3v^2$ | $s^3-28v^3$ |
| 4 | $3s^2$ | $28s^3-676v^3$ |

At $v=1$ the extra radicals have cubes $u v_0/t^3=(t^3-28+y)/2$ and $u\bar v_0=14t^3-338+13y$. They give the sum and difference of the two characters. To see descent when $\zeta\notin\mathbf F_q$, adjoin $\zeta$ to the original splitting field. Its possible nonidentity automorphism fixing all original roots interchanges each Fourier radical $U$ with $a/U$. It interchanges the product or quotient radical with its corresponding norm partner as well. Hence it fixes each root of the two additional trace cubics. Their roots already belong to the original field. The four cubics have discriminant proportional to $-3F$ by a nonzero square. Each gives a smooth genus-one plane cubic. For the first two, the partial derivative equations for $z^3+B s^3+C v^3-3\lambda zsv$ require $\lambda^3=BC$ for a singular point with nonzero coordinates, which here differs by 27 or one. A coordinate zero cannot be singular. The other two have the form $s^3=z^3-9zv^2+28v^3$ or $676v^3=28s^3+9s^2z-z^3$ with separable binary cubic on the right. [Kernel-checked radical and discriminant identities](SexticPrimeWitnesses.lean)

At a rational direction, count distinct roots of the four cubics. For a reflection all four have one root and $C'$ has none. A nonidentity rotation lies in exactly one of the four character kernels, giving three roots in one cubic and zero in the other three; $C'$ has two points above the direction. The identity gives twelve roots and two points. At a rational discriminant root, $C'$ has one point and each cubic has one double and one simple rational root. These are distinct since $s,v$ and each $a_i$ are nonzero there. Adding the contributions gives

$$18 n_q=\#C'(\mathbf F_q)+2\sum_{i=1}^4\big(\#E_i(\mathbf F_q)-(q+1)\big)-9r_q.$$

The Hasse–Weil bounds imply $|18n_q-(q+1)+9r_q|\le20\sqrt q$. For $q\equiv2\bmod3$, cubing is bijective. The quadratic character sum of $u^2-56u+676$ over $\mathbf F_q$ is $-1$; the infinity term cancels it after the twist. Thus $\#C'=q+1$ and $r_q=1+(3/q)$. The third and fourth plane cubics each have $q+1$ points by solving for the unique cube root above each projective direction $[z:v]$ or $[z:s]$. [Weil, *Numbers of solutions of equations in finite fields*](https://doi.org/10.1090/S0002-9904-1949-09219-4)

## Why a third unramified cover cannot work uniformly on this curve

I tried to produce another class character by adjoining a third abelian cover of the same parameter curve $C':w^2=-3P(t)$ over $\mathbf Q$. The maximal finite quotient of its **geometric** abelian fundamental group on which $\mathrm{Gal}(\overline{\mathbf Q}/\mathbf Q)$ acts trivially is exactly $C_3^2$. The two explicit covers attain it. This rules out both a third independent regular unramified cyclic cubic and a regular unramified cyclic lift to order nine over this parameter curve. Here “regular” requires the covering curve to remain connected over $\overline{\mathbf Q}$, and the abelian deck transformations must be defined over $\mathbf Q$. The result allows extra class characters on individual specialized number fields.

Let $J$ be the Jacobian of $C'$, the abelian variety of degree-zero divisor classes. For a prime $\ell$, the abelian geometric fundamental group on its $\ell$-part is the Tate module $T_\ell J$ by Abel–Jacobi. This identification respects Galois action; geometrically changing the base point translates the Jacobian and induces the same map on the abelian fundamental group. A finite constant quotient $H$ of exponent $\ell^a$ consequently factors through $J[\ell^a]$. At a good prime $q\ne\ell$ prime-to-$q$ torsion specializes equivariantly. Frobenius $F_q$ must act trivially on $H$. Therefore $H$ is a quotient of $J[\ell^a]/(F_q-1)J[\ell^a]$. On any finite group the orders of the kernel and cokernel of an endomorphism agree. The kernel here is $J(\mathbf F_q)[\ell^a]$. Hence $|H|$ divides $\#J(\mathbf F_q)$. [Fargues, geometric Abel–Jacobi, §§2–3](https://webusers.imj-prg.fr/~laurent.fargues/ICBS.pdf#page=3) · [Sutherland, good reduction and Frobenius, §3](https://swc-math.github.io/aws/2016/2016SutherlandNotes.pdf#page=27)

| Good prime $q$ | $\#C'(\mathbf F_q)$ | $\#C'(\mathbf F_{q^2})$ | $\#J(\mathbf F_q)$ |
|---:|---:|---:|---:|
| 5 | 6 | 28 | 27 |
| 7 | 4 | 52 | 27 |
| 11 | 12 | 166 | 144 |

To check the last column, write $N_1,N_2$ for the middle entries. The number of rational effective degree-two divisors is $(N_1^2+N_2)/2$. Each degree-two divisor class has one effective representative except the canonical class, whose representatives form a projective line. Riemann–Roch gives this description, and translation by the canonical class identifies $\mathrm{Pic}^2$ with $J$. Thus $\#J=(N_1^2+N_2)/2-q$. For $\ell\ne3$, one of 5 and 7 is different from $\ell$ and gives the order 27, so the $\ell$-quotient is trivial. For $\ell=3$, the orders at 5 and 11 have gcd nine. This bounds every finite quotient by nine. The known regular compositum over $C'$ has constant deck group $C_3^2$. Combining it with any other constant quotient again gives a constant quotient of order at most nine, proving maximality.

Three separate checks give the middle columns. The Python code counts square roots directly over both fields. PARI computes the Frobenius polynomials $x^4+x^2+25$, $x^4-4x^3+9x^2-28x+49$ and $x^4+22x^2+121$. Their values at one give the last column. Lean enumerates integer residues using the norm from the quadratic finite field; the number of roots of $y^2=z$ equals the number of roots of the norm equation $b^2=N(z)$ in the prime field. Both counts are one at zero, and both distinguish squares by the quadratic character elsewhere. Two points lie at infinity over the quadratic field. The three nonsquares used to generate these extensions are 2, 3 and 2. [Lean point certificates](SexticFrobeniusCounts.lean) · [Full Python and PARI checks](check_sextic_prime_witnesses.py) · [PARI hyperelliptic Frobenius](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Hyperelliptic_curves.html)

The first two possible prime tests now give specific arithmetic targets after this obstruction. The only commonly split direction at 7 and 13 is $[1:0]$, and 11 has none. Hence $L=7$ exactly when $7\mid v$, and $L=13$ exactly when $7\nmid v$ and $13\mid v$. In the 1,113 fields with $L=7$, the prime class was a noncube in 110, a cube outside $9A$ in 287, and a ninth power in 716. Those 716 include 179 larger groups. In the 527 fields with $L=13$, the corresponding counts were 53, 128 and 346, including 87 larger groups in the last count. The open arithmetic input is the density of these power conditions within the prescribed parameter congruences. [Field-by-field data](SexticPrimeWitnesses.tsv)

## What the classes show in the complete window

| First qualifying prime | Fields with a witness of this kind | By 97 | By 499 | Largest least prime |
|---|---:|---:|---:|---:|
| Common splitting alone | 9,172 | 6,057 | 9,112 | 1,019 |
| Common splitting and a noncube | 1,573 | 785 | 1,505 | 1,237 |
| Common splitting and a cube outside $9A$ | 3,794 | 1,722 | 3,433 | 4,493 |
| Either witness to a larger group | 4,708 | 2,446 | 4,529 | 1,237 |

There are 914 fields with only extra rank, 3,135 with only a longer factor, and 659 with both. At $D=-1053502504890303431110071$ the prime classes above 2 and 5 have true 3-primary orders 9 and 3. Both have order three in $A/9A$. The first common prime is 127 and its ideal class is a cube outside $9A$. The first commonly split noncube occurs at 619. Nineteen fields exhibit the same loss of marked-order information in $A/9A$.

The table also records the largest $k$ for which each of four marked order-three characters lifts to an order-$3^k$ character. The character basis is dual to PARI's choices of prime forms above 2 and 5; its remaining two lines are their sum and difference. The first original cubic has line $(1,\texttt{cubic1_slope})$ in this basis, and the second has the first coordinate line. Of the 9,172 fields, 5,806 have no marked line lifting to nine, 3,270 have one and 96 have all four. In 428 fields a longer factor exists although none of the marked lines lifts to nine. At $D=-1000917942153852912948111$ the least noncube witness is 7 and the least cube outside $9A$ is 2,729. Every marked lift stops at order three.

Run **python3 -I -B check_sextic_prime_witnesses.py** in this directory with PARI/GP and a C++17 compiler. The verifier repeats the original full class-group certificates, including the integer index bound. One method finds prime coordinates by extracting their successive base-three digits. The second lists the full cube and ninth-power subgroups in a different generating basis and checks the prime minima with direct polynomial root counts. It also tests the four character lifts on the actual $3^{k-1}$-torsion. A lift exists exactly when the character vanishes there, by decomposition into cyclic factors. Zero in a witness column means its condition is impossible in that certified group. [Complete 13-column table](SexticPrimeWitnesses.tsv) · [Verifier](check_sextic_prime_witnesses.py) · [PARI calculations](sextic_prime_witness.gp)

Syxtek (GitHub **Atlascassiel**) with Codex. The construction uses Craig's norm identities, Hasse's cubic correspondence, Xiao's squarefree-value theorem, the work of Stewart and Xiao on repeated values, Weil's bounds, and Lemke Oliver and Smith's character estimates. The site discussion by **perturbedmuffin** identifies the missing group-distribution information beyond the first moment. The prime tests, four-curve count, limiting first-prime law and verified table above are the contributions described here. [Problem Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
