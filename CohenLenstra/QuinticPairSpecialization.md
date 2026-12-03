# Two independent direct factors of order five

There is a constant $c>0$ such that, for all sufficiently large $X$, at least $cX^{1/7}/\log X$ distinct imaginary quadratic fields of absolute discriminant at most $X$ have a **direct summand** $C_5\times C_5$ in their ideal class group. In each field two specified ideal classes generate that summand. No nonzero combination of them has a fifth root. The 5-primary group in this subfamily is exactly $C_5\times C_5$ if and only if its 5-rank is two. Thus the remaining test in this family is whether a *third* independent class exists.

At discriminant $-28{,}066{,}264{,}254{,}395$ the two classes generate the whole 5-part. At discriminant $-20{,}603{,}178{,}316{,}136$ they generate a direct summand and the complement in the 5-part is $C_{625}$. The preceding construction gave a direct factor of order five using one marked point. Here two points in the same field supply a two-by-two test. [Single-point proof](QuinticDirectFactor.md) · [PARI verification of both whole groups](check-quintic-pair.gp)

## Putting both points in one quadratic field

The two abscissae below are the specialization of Jean-François Mestre's rank-two twist construction given by Karl Rubin and Alice Silverberg in Theorem 3.7. Mestre and Michel Raynaud also supplied the earlier unramified-isogeny method for quadratic class groups. Here the additional calculation pairs two such characters with two *ideal classes* and checks that the pairing splits both classes off as direct factors. The family has an exact restriction on its possible ramification primes. [Mestre on twists](https://arxiv.org/abs/alg-geom/9206007) · [Rubin and Silverberg, Theorem 3.7](https://www.math.uci.edu/~asilverb/bibliography/ranksQt.pdf#page=6) · [Mestre's class-group paper and Raynaud's lemma](https://arxiv.org/pdf/alg-geom/9206006) · [Which primes can ramify](QuinticPairRamification.md)

Use the isogeny $\phi:X_1(11)\to X_0(11)=E$ and the point $T=(5,5)$ from the single-point proof. Write $Y=2y+1$, $d(x)=4x^3-4x^2-40x-79$. The equation of $E$ is $Y^2=d(x)$. Translating $x=z+1/3$ gives $4z^3-(124/3)z-2501/27$. For $t=r/s\ne0$ in lowest terms put
$$
 L=-\frac{2501(t^4+t^2+1)}{1116(t^2+1)},\qquad
 x_1=\frac13+L,\qquad x_2=\frac13+\frac{L}{t^2}.
$$
Then $d(x_1)=t^6 d(x_2)$. The cubic terms cancel after scaling by $t^6$ and the displayed $L$ solves the remaining linear equation. In $K=\mathbf Q(\sqrt{d(x_1)})$ select ordinates with $Y_1=t^3Y_2$. Either simultaneous sign works. Let $P_i=(x_i,(Y_i-1)/2)$, let $\chi_i$ be the character of $\phi^{-1}(P_i)$ and define $I_i^5=(f(P_i))$, where $f=(x-4)y-(4x^2-30x+55)$. [Shared-square and field identities in Lean](QuinticPairSpecialization.lean)

At every prime other than 11 the isogeny is étale over the local integers. At $t=2$ the two abscissae reduce to $9,8\bmod11$ and both $d(x_i)$ are units. The fiber polynomial
$$ U(z)-x z^2(z-1)^2,\qquad U(z)=z^5-2z^4+3z^3-2z+1, $$
has discriminant $d(x)^2$ as a polynomial in $z$. Its splitting field is unramified at 11 in this neighborhood. Over $K$, an abscissa specifies the unique lift of $P_i$ above it, since $P_i\ne-P_i$. Thus both characters are unramified. The norm identity from the single-point proof gives fractional ideals $I_i$. At 11, $x_i-5$ and the norms are units. The same tests hold at our second numerical seed $t=5$.

## A nonsingular Artin matrix

Use the matrix $M_{ij}=\chi_i([I_j])$ over $\mathbf F_5$. For $x_j=a_j/b_j$ reduced, the positive ideal factors occur over the primes dividing $a_j-5b_j$. At the contributing prime $P_j$ reduces to $T$. The multiplicity is $v_q(a_j-5b_j)$. Denominators give zero in **either** character. Over a split denominator prime the two negative exponents are equal and the product is a rational principal ideal power. At an inert prime its class is trivial, and at a ramified prime its class has order dividing two.

For $t=2$ the two abscissae are $-5629/620$ and $-5009/2480$. Their positive supports have norms $8729=7\cdot29\cdot43$ and $17409=3\cdot7\cdot829$. At the support of $I_j$, the other ordinate is given by $Y_i=11t^{3(j-i)}$. The following are the two Frobenius translations at each prime, in units of $S=(0,0)$ on $X_1(11)$. The verifier constructs a lift over $\mathbf F_{q^5}$ and adds $S$ until it reaches arithmetic Frobenius of the lift. [Check each table entry](check-quintic-pair.gp)

| Marked ideal | Rational prime | $(\chi_1,\chi_2)$ on the prime ideal |
|---|---:|---:|
| $I_1$ | 7 | $(2,2)$ |
| $I_1$ | 29 | $(2,1)$ |
| $I_1$ | 43 | $(0,2)$ |
| $I_2$ | 3 | $(4,3)$ |
| $I_2$ | 7 | $(2,2)$ |
| $I_2$ | 829 | $(4,2)$ |

The column sums give $M=\left(\begin{smallmatrix}4&0\\0&2\end{smallmatrix}\right)$ and $\det M=3$ in $\mathbf F_5$. The maps $\mathbf F_5^2\to\mathrm{Cl}(K)$ defined by the two ideals and $\mathrm{Cl}(K)\to\mathbf F_5^2$ defined by the characters compose to $M$. Composing the first map with $M^{-1}$ gives a section of the second. This proves the direct-summand assertion at the seed. Direct PARI ideal arithmetic independently gives 25 distinct images modulo fifth powers. At $t=5$ the matrix is $\left(\begin{smallmatrix}2&4\\0&4\end{smallmatrix}\right)$, also of determinant three. At $t=1$ the two abscissae coincide, so simply taking two marks without checking their matrix fails.

## Why a congruence preserves the whole matrix

I claim that some integer $m>0$ has the following property. Every primitive integer pair $(r,s)\equiv(2,1)\bmod m$, with $rs\ne0$ and the indicated imaginary fiber, gives the **same matrix** as $t=2$. The congruence is on the numerator and denominator as a pair.

The homogeneous numerator of $x_1-5$ before reducing the fraction is $-N_1(r,s)$, where
$$
 N_1(r,s)=2501r^4+7709r^2s^2+7709s^4,\qquad N_2(r,s)=N_1(s,r).
$$
The respective denominators are $1116s^2(r^2+s^2)$ and $1116r^2(r^2+s^2)$. The polynomials $N_j(Z,1)$ are separable irreducible quartics and have no common root with each other or with $Z(Z^2+1)$. For each $j$, fix a root $\xi_j$ and set $B_j=\mathbf Q(\xi_j)$. At $t=\xi_j$ the branch with $P_j=T$ gives a point $P_i^{(j)}$ over $B_j$, with $Y_i=11\xi_j^{3(j-i)}$. Let $\eta_{ij}$ be the character of $\phi^{-1}(P_i^{(j)})$ over $B_j$. Its image is cyclic of order one or five. These are **fixed** characters of number fields independent of $r,s$.

Choose a finite set $\mathcal S$ of rational primes containing $2,3,5,11$, the bad primes of the displayed polynomials, and the prime divisors of their leading coefficients, denominators, discriminants and the resultants preventing the stated common roots. Enlarge it so the quartic generators give the full ring of integers away from $\mathcal S$, and to include any conductors of the four fixed characters. Such a set exists by clearing the finitely many denominators and indices. Outside $\mathcal S$ both homogeneous fractions have no common numerator and denominator factor at a primitive pair.

For $q\notin\mathcal S$ dividing $N_j(r,s)$, the residue of $s$ is a unit. The root $r/s\bmod q$ singles out a unique degree-one prime $\mathfrak q$ of $B_j$ dividing $r-s\xi_j$. Its valuation on $r-s\xi_j$ is $v_q(N_j(r,s))$. This follows from factorization modulo $q$ with the discriminant and leading coefficient inverted, or from the norm and uniqueness of the prime. Conversely every prime dividing $r-s\xi_j$ outside $\mathcal S$ arises this way. At the prime of the quadratic fiber where $P_j$ reduces to $T$, the reduction of $P_i$ agrees with $P_i^{(j)}\bmod\mathfrak q$. Specialization of the same étale isogeny gives exactly the Frobenius value $\eta_{ij}(\mathfrak q)$. Thus the **entire sum** outside $\mathcal S$ in $M_{ij}$ is the Artin value on the part of the principal fractional ideal $(r-s\xi_j)$ away from $\mathcal S$.

Now take $r,s$ sufficiently close to $2,1$ at each prime of $\mathcal S$. The ratio $(r-s\xi_j)/(2-\xi_j)$ becomes arbitrarily close to one at every prime of $B_j$ above $\mathcal S$. Each local character has open kernel. Global Artin reciprocity on this principal ratio shows that the outside sum equals the seed's outside sum. At archimedean places characters of order five are trivial. [Artin reciprocity and ray class fields](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

The finitely many contributions **inside** $\mathcal S$ also persist. At the seed none of $d(x_i),f(P_j)$ vanishes, and all coordinates are finite. In a sufficiently small neighborhood identify the quadratic local algebras by taking the square root near one of $d(x_1(t))/d(x_1(2))$. This works at 2 as well. Then both points vary continuously, each valuation of $f(P_j)$ is fixed, and the fiber character of $P_i$ is locally constant. Indeed the image of an isogeny on points over a nonarchimedean local field of characteristic zero is open by the inverse function theorem at the origin. Two sufficiently close points therefore have the same connecting character. Apply this in both factors when the local quadratic algebra splits. At 11 retain the unit-discriminant condition above. These finitely many neighborhoods contain the asserted congruence class for some $m$. This argument proves existence of $m$ without evaluating its least value.

## Counting distinct discriminants

The field has squareclass $-77531(r^2+s^2)H(r,s)$, with
$$
\begin{aligned}
H(r,s)={}&6255001(r^{12}+s^{12})+18765003(r^{10}s^2+r^2s^{10})\\
&+24660294(r^8s^4+r^4s^8)+18045583r^6s^6.
\end{aligned}
$$
The coefficient $77531$ is $31\cdot41\cdot61$. Every nonzero real pair gives a negative squareclass. The value of $H$ modulo $r^2+s^2$ is $2501^2s^{12}$. In particular, if a large prime divides $r^2+s^2$ exactly once in a primitive pair, it ramifies in $K$. This rational quadratic factor supplies a count without a squarefree-value assumption on the degree-twelve factor. [Exact form and modular checks](QuinticPairSpecialization.lean)

Take rational primes $q$ in $[Y,2Y]$ that split completely in the normal closure of the ray class field of $\mathbf Q(i)$ modulo $m\mathbf Z[i]$. Exclude the finitely many primes dividing $2\cdot5\cdot77531m$. Chebotarev gives $\gg_m Y/\log Y$ such primes. A degree-one prime above each $q$ is generated by some $\pi\equiv1\bmod m\mathbf Z[i]$. Write $r+is=(2+i)\pi$. Then $(r,s)\equiv(2,1)\bmod m$ and $r^2+s^2=5q$. Since $5q$ is squarefree, $r,s$ are coprime and neither is zero. Every resulting field has the seed's nonsingular matrix and ramifies at $q$. Since $|r|,|s|\le\sqrt{10Y}$, its absolute fundamental discriminant is at most $C Y^7$ for an absolute constant $C$. A field below this bound can ramify at at most seven primes from $[Y,2Y]$ once $Y>C$. This bounds the repetitions. Taking $Y=(X/C)^{1/7}$ proves the stated field count. [Chebotarev and the ray class correspondence](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

## The first missing count

There is a way to count precisely what can go wrong with the target group $C_5^2$. The two characters cut out an unramified extension $L_0/K$ with group $C_5^2$. It contains six cyclic quintic extensions of $K$. Let $e(K)$ count the unramified extensions of $K$ with group $C_5^3$ that contain this particular $L_0$. If the 5-rank of the class group is $2+h$, class field theory gives
$$
e(K)=\frac{5^h-1}{4},\qquad \#\{\text{unramified cyclic quintic extensions of }K\}=6+25e(K).
$$
Indeed, quotient the space of unramified characters by the two-dimensional space spanned by the marks. Each line in the quotient extends the marked space to dimension three. That space contains 25 lines outside the marked space. Every such line identifies one cyclic quintic extension and belongs to exactly one of the three-dimensional spaces through the marks. [Class field correspondence](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

The full 5-primary group equals $C_5^2$ precisely when $e(K)=0$, since the two marked classes already split off. In a finite set $\mathcal F$ of these marked fields, the number with exact group $C_5^2$ is at least $|\mathcal F|-\sum_{K\in\mathcal F}e(K)$. The seeds give $e(K)=0,1$ and six and 31 cyclic quintic extensions respectively. The first missing arithmetic estimate in this family is a bound on the additional extensions as $K$ varies. The original Cohen–Lenstra statement also requires a limiting count over *all* imaginary fundamental discriminants for every odd prime and every finite abelian target group. [Exact problem and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

Syxtek (GitHub **Atlascassiel**), working with Codex. The construction uses the classical conductor-eleven isogeny, Artin reciprocity and Chebotarev. **perturbedmuffin** supplied the earlier first-moment observation. **xor2k** holds the earlier R3.H3 submission. The Lean file covers the algebraic identities and the seed matrix. The reciprocity argument and distinct-field lower bound are written proofs.
