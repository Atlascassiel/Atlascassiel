# One inert prime tests the cubic fields of a common discriminant

Fix a negative fundamental discriminant $D$ and a rational prime $\ell$ inert in $K=\mathbf Q(\sqrt D)$. In each cubic field $F$ of discriminant $D$, exactly one prime ideal above $\ell$ has residue degree one. Count the fields in which that ideal class is a cube. Call the count $m$. If $r$ is the quadratic 3-rank, then

$$2m+1=3^s,\qquad 0\le s\le r,\qquad s\equiv r\pmod 2.$$

The passing fields are precisely the lines of one $s$-dimensional subspace. For rank two all four cubics pass together or all four fail. For rank three either one or all thirteen pass. These simultaneous tests estimate the unknown fraction $P_0(X)$ of fields with trivial 3-Sylow group. A bounded count using only the outcomes $m=0,4,40$ has upper limiting bias **0.000121 percentage points**. Evaluating its mean as the discriminant grows remains open. [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Certified field checks](check-inert-cubic-radicals.gp) · [Independent matrix checks](check-inert-cubic-radicals.py)

## The common subspace

Let $p$ be odd, let $A$ be the $p$-primary class group of $K$, and put $V=A/pA$, $W=\bigwedge^2 V$. The unramified class-two extension used here has Galois group $N(V)=V\times W$ over $K$. Its product adds the coordinates and adds $\tfrac12 x\wedge y$ to the second one. Complex conjugation acts by $\tau(x,z)=(-x,z)$. In a Koch–Venkov presentation of the unramified tower, conjugation inverts the generators and relators. Send each generator to the unique inverted lift $(x,0)$ of its image in $V$. Each relator maps into $W$ and is both fixed and inverted there, hence trivial. The image contains $W$ by commutators. This gives the claimed extension. [Presentation and lifting proof](ClassTwoCovers.md) · [Boston, Bush and Hajir on the Koch–Venkov theorem](https://arxiv.org/pdf/1111.4679)

For a line spanned by $\lambda\ne0$ in $V^*$, put $U=\ker\lambda$. Its degree-$p$ dihedral field $F_\lambda$ is fixed by $(U\times W)\rtimes\langle\tau\rangle$. This stabilizer maps onto $W/\bigwedge^2 U$ by its central coordinate. Products only introduce wedges of elements in $U$. The resulting elementary abelian extension of $F_\lambda$ is unramified. All inertia over $\mathbf Q$, including at real places, has order at most two and has trivial image in this odd quotient. The quotient has dimension $r-1$.

For $p=3$, Hasse identifies these lines with the cubic fields of fundamental discriminant $D$. Gerth's Theorem 3.4 gives cubic 3-rank $r-1$. Hence the extension just constructed contains **all** unramified elementary abelian 3-extensions of $F_\lambda$. By class field theory a prime ideal splits completely in it exactly when the ideal class is a cube. For other odd primes we test the specified quotient. [Hasse correspondence in Klagsbrun, Proposition 2.1](https://arxiv.org/pdf/1701.02834) · [Gerth's rank theorem](https://doi.org/10.4064/aa-30-4-307-322) · [Identifying the quotient at larger primes](DihedralPrimeFilter.md)

Frobenius at an inert rational prime has the form $(x,z)\tau$. Conjugating by $(y,0)$ replaces $x$ by $x+2y$ and leaves $z$ fixed. The two cross terms cancel by alternation. Thus the conjugacy class has the unique representative $(0,z)\tau$ of that form. Its action on the $p$ embeddings of $F_\lambda$ fixes one point. The degree-one prime splits in the specified extension exactly when $z\in\bigwedge^2 U$. Equivalently $\lambda$ belongs to the radical of the alternating form

$$B_z(\lambda,\mu)=(\lambda\wedge\mu)(z)\quad\text{on }V^*.$$

The radical consists of vectors that pair to zero with every vector. If it has dimension $s$, it contains $(p^s-1)/(p-1)$ lines. Alternating forms have even rank. Each $z$ occurs on exactly $|V|$ elements over the reflection, so conditional on inert primes Chebotarev gives the uniform distribution on alternating forms. The subspace and parity conclusions hold at every inert prime. [Formal cross-term cancellation](InertCubicRadicals.lean)

## Inverting the test

Put $q=1/p$, $\eta_n=\prod_{i=1}^n(1-q^i)$, $\delta_n=\prod_{i=1}^n(1-q^{2i})$, and $o_n=\eta_{2n}/\delta_n$. Empty products are one. Conditional on input rank $r$, nullity $s$ has probability zero unless $r-s=2k\ge0$. In that case its probability is

$$P(s\mid r)=q^{\binom s2}\eta_r/(\eta_s\delta_k).$$

Choose the radical, then a nondegenerate alternating form on the quotient. In dimension $2k$ those forms are indexed by changes of basis modulo the symplectic group. Choosing a nonzero vector, a partner pairing to one, then a symplectic basis on their orthogonal complement gives $\prod_{i=1}^k(p^{2i}-1)p^{2i-1}$ symplectic bases for each form. Division by the number $p^{\binom r2}$ of alternating forms gives the formula.

Write $G_t(n,j)$ for a Gaussian binomial coefficient. At $t=p$ it counts the $j$-dimensional subspaces of an $n$-space. A fixed $d$-space lies in the radical with probability $p^{-dr+d(d+1)/2}$ by counting independent matrix entries constrained to vanish. Thus

$$\mathbb E[G_p(s,d)\mid r]=q^{\binom d2}G_q(r,d).$$

Give $s=2j$ the score $w_0(s)=\prod_{i=1}^j(1-p^{2i-1})$, and give odd $s$ score zero. More generally put $w_a(s)=p^{\binom a2}G_p(s,a)w_0(s-a)$ for $s\ge a$ and zero otherwise. Then

$$\mathbb E[w_a(s)\mid r]=\mathbf1_{\{r=a\}}.$$

Indeed $w_0(n)=\sum_d(-1)^dG_p(n,d)$. The product follows by setting $u=-1$ in the recurrence $H_{n+1}(u)=(1+u)H_n(u)-(1-p^n)uH_{n-1}(u)$ for $H_n(u)=\sum_dG_p(n,d)u^d$, which follows coefficientwise from the Gaussian Pascal identity. Expand $w_a$ using the identity for nested subspaces and take expectations. At $r\ge a$ this gives $G_q(r,a)$ times $\sum_{j=0}^{r-a}(-1)^jq^{\binom j2}G_q(r-a,j)$. The sum is one for $r=a$ and zero for $r>a$. [Finite Gaussian cancellation and remainder in Lean](InertCubicRadicals.lean)

## A bounded count

Keep $w_0(s)$ for $s\le2J$ and set it to zero otherwise. This bounded score $w_{0,J}$ has the exact mean on odd ranks and on ranks through $2J$. For $r=2k>2J$ its mean is

$$(-1)^J o_k\,q^{J(J+1)}G_{q^2}(k-1,J).$$

The $s=2j$ summand is $o_k(-1)^j(q^2)^{\binom j2}G_{q^2}(k,j)$. The partial Gaussian sum telescopes. The absolute mean divided by $p^{2k}-1$ is largest at $k=J+1$. With $t=q^2$ its successive ratio is $(1-q^{2k+1})t(1-t^k)^2/[(1-t^{k-J})(1-t^{k+1})]<t/(1-t)<1$. Thus the bias across fields has sign $(-1)^J$ and magnitude at most

$$\frac{o_{J+1}q^{J(J+1)}}{p^{2J+2}-1}\left(\frac1N\sum_D p^{r(D)}-1\right).$$

The coefficient is attained by a population supported on ranks zero and $2J+2$. At $p=3$, Davenport–Heilbronn gives $\frac1N\sum_D3^{r(D)}\to2$ over negative fundamental discriminants. The upper limiting absolute biases in percentage points are $0.089164$ at $J=1$ (lower estimate), $0.000120468$ at $J=2$ (upper estimate), and $0.00000001834$ at $J=3$ (lower estimate). [Mean 3-torsion, Theorem 1.2](https://arxiv.org/pdf/2107.12819) · [Exact rational bounds](check-inert-cubic-radicals.py)

Concretely, at $J=2$ give each $D$ with $\ell$ inert weight $1$ when $m=0$, $-2$ when $m=4$, and $52$ when $m=40$. Give all other cases weight zero. Multiply the sum by $2/N$. The factor two accounts for inert-prime density. The bias bound applies to the mean over primes.

## Using the same prime in every field

At fixed $X$, let $\widehat P_0(\ell;X)$ be the last construction with the full score $w_0$. Its prime mean is exactly $P_0(X)$. Distinct quadratic fields give pairwise independent Frobenius measurements. Every nontrivial Galois subfield of one cover contains its quadratic field. Indeed its group is solvable and its abelianization is $C_2$, because commutators kill $W$ and conjugation kills $V$ in the abelianization. Thus the covers for two distinct quadratic fields have trivial intersection. The group of their compositum is the direct product.

The second moment $h(r)=\mathbb E[w_0(s)^2\mid r]$ is zero for odd $r$, and $h(2k)=p^ko_k$. Substitution reduces this to $\sum_jG_{q^2}(k,j)p^jo_j=p^k$. In the Pascal recurrence the two terms combine since $p^{j+1}o_{j+1}+(q^2)^jp^jo_j=p\cdot p^jo_j$. The initial sum is one. At $p=3$, pairwise independence gives

$$\lim_{Y\to\infty}\frac1{\pi(Y)}\sum_{\ell\le Y}
  \big(\widehat P_0(\ell;X)-P_0(X)\big)^2
  =\frac{1}{N^2}\sum_D\big(2h(r(D))-\mathbf1_{\{r(D)=0\}}\big)
  \ \le\ \frac{11/8+o(1)}{N}.$$

Here $\ell$ ranges over rational primes. The $o(1)$ is as $X\to\infty$. For positive even $r=2k$ set $u=3^k$. Then $h(r)\le2u/3$ and $(u-3)(9u-5)\ge0$ gives $2h(r)\le1+\tfrac38(3^r-1)$. The bound on the variance contribution also holds at rank zero and odd ranks. Average it and use Davenport–Heilbronn. Equality in the linear estimate holds at ranks zero and two. The published rank totals through $2^{40}$ give a prime root mean square error of **0.00013824 percentage points** around the actual finite frequency. [Mosunov and Jacobson, Table 9](https://arxiv.org/pdf/1502.07953) · [Source counts and table discrepancy](LargeRankCensus.md) · [Second-moment convolution in Lean](InertCubicRadicals.lean)

For every fixed bounded score $w_{0,J}$ there is a simultaneous limit. Take $Y\ge\exp((\log\log(3X))^2)$ and sample one rational prime uniformly from $[Y,2Y]$. Its score across the fields differs from its prime mean at cutoff $X$ by a quantity tending to zero in probability.

To prove this, first keep ranks $\le R$. Their covers have degrees bounded in terms of $R$. A compositum above two different bases has bounded degree $d=d(R)$ and discriminant at most $X^d$ by the compositum discriminant inequality. Every nontrivial Galois subfield contains a quadratic field because its group is a nontrivial solvable quotient. The only possible quadratic characters are the two base characters and their product. Lemke Oliver and Smith's Theorem 1.9 supplies $O_d(X^{1/2})$ possible exceptional Galois fields using parameter $1/(4d)$. Choose a quadratic subfield of each relevant exception. Each such subfield excludes $O(N)$ pairs, since fixing one character and the product determines the other. For each remaining pair Proposition 1.10 gives its product mean with error $O_d(\exp(-c_d\sqrt{\log Y}))$, including for each individual factor. The displayed $Y$ eventually exceeds every fixed power of $\log X$. Expanding the variance gives $o_R(1)$. The discarded rank tail contributes $O_J((\overline{3^r}-1)/(3^{R+1}-1))$ uniformly in the prime, by boundedness. Send $R$ to infinity. The estimate controls sampling error. The limiting arithmetic mean of the cubic count remains open. [Lemke Oliver and Smith, Theorem 1.9 and Proposition 1.10](https://arxiv.org/html/2405.08383v1) · [Earlier pairwise-compositum argument](TypicalPrimeQuotients.md)

## Scope for the full target

### Many fields have simultaneous noncube witnesses

For almost every rational prime $\ell\in[Y,2Y]$, there are $\gg X^{2/3}$ different quadratic discriminants through $X$ at which $\ell$ is inert and its degree-one ideals are noncubes in at least **four** distinct cubic fields of that discriminant. There are also $\gg X^{1/4}$ discriminants with at least **twelve** such cubics, and $\gg X^{1/5}/(\log X)^2$ with at least **forty**. Here $Y$ may be any quantity above a sufficiently large fixed power of $\log(2X)$. Each count is unconditional. The ratio of excluded primes to all primes in the interval tends to zero.

Choose a quotient of dimension $b=2,3,4$ over each field in the corresponding lower-bound family, before choosing the prime. In this quotient the respective probabilities for inert Frobenius and a radical of minimum dimension are $1/3$, $13/27$ and $26/81$. The restrictions then fail on $4,12,40$ projective lines. Failure in the selected central quotient forces a noncube in the full cubic class group, even when the quadratic rank exceeds $b$. For this fixed $b$ all the Galois groups have bounded order. The pair argument above applies to each family of size $M\gg X^a$, using exceptional parameter $\eta/(2d)$ with $0<\eta<a$. The discarded proportion of pairs is $O(X^\eta/M)$. Thus the fraction in the family where the specified quotient has the indicated Frobenius tends in prime probability to the stated positive number. For example the last probability is one half of $468/729$, the fraction of nonsingular alternating $4$-by-$4$ matrices over $\mathbf F_3$. [Lee, Lee and Yoo's $X^{2/3}$ bound](https://pure.ewha.ac.kr/en/publications/infinite-families-of-class-groups-of-quadratic-fields-with-3-rank/) · [Three-dimensional family](SplitQuarticThreeClasses.md) · [Four-dimensional family and its sources](FourThreeClasses.md)

### Other odd primes and higher cyclic powers

For each layer $j\ge1$ take the image $U_j$ of $\operatorname{Hom}(A,C_{p^j})$ in $\operatorname{Hom}(A,C_p)$ under reduction. Its dimension $r_j$ counts the cyclic factors of length at least $j$. Apply the construction to the quotient $V_j=U_j^*$, with its own fields and specified central quotients. Use independently sampled rational primes at the finitely many layers under test. For each field, $2\mathbf1_{\rm inert}w_{a_j}$ has mean $\mathbf1_{\{r_j=a_j\}}$. The product therefore has mean equal to the indicator of the joint rank profile, including the first zero after the target exponent. This profile determines the group.

The product can be made bounded with uniformly vanishing bias at every fixed target. Truncate $w_a$ at $s\le S$. Uniformly in $r$, the nullity probability is $O_p(p^{-\binom s2})$. For $s\ge a$ the absolute score is $O_{p,a}(p^{a(s-a)+(s-a)^2/4})$. Their product is summable in $s$ and its tail tends to zero uniformly. Multiplying finitely many conditional means preserves this approximation. This gives a criterion for the exact group question at any odd prime. The general criterion takes the prime limit at each fixed discriminant cutoff. The simultaneous $Y(X)$ estimate above uses the known first moment at three.

## Arithmetic checks

PARI certified the quadratic and cubic class groups. To label cubics independently, the program tests primes split in the quadratic field. Complete splitting in a cubic identifies the vanishing of its character. At an inert prime the program computes the degree-one ideal's class coordinates and tests divisibility by three. It then checks that the passing labels exhaust the lines of their span.

| $D$ | Cubic fields | Inert primes tested | Observed passing counts |
|---:|---:|---:|---|
| $-4027$ | 4 | 330 through 5,000 | None at 220 primes, all four at 110 |
| $-3321607$ | 13 | 352 through 5,000 | One at 338 primes, all thirteen at 14 |
| $-653329427$ | 40 | 2,609 through 50,000 | None at 1,690 primes, four at 913, all forty at 6 |

In the last row 5,197 was the first prime where all forty passed. All 130 possible two-dimensional passing subspaces occurred. The rank-four discriminant also appears in the table of Bagshaw and coauthors. Across all 3,043 quadratic fields through 10,000, precisely 2,002 have trivial 3-part. For the 669 rational primes through 5,000 the observed mean square error was $3684/11536013$, against the infinite-prime prediction $2030/9259849$. At the single prime 2 the estimate was only $1326/3043$. A chosen small prime can give a substantial error. [Published high-rank examples, Table 5.2](https://web.maths.unsw.edu.au/~cbagshaw/Paper_High_n_Rank.pdf) · [Reproducible field census](check-inert-cubic-radicals.gp)

Syxtek on GitHub account **Atlascassiel**, working with Codex. The field-theoretic and analytic inputs are credited above. The Lean file checks the algebraic identities. The arithmetic argument is given here in writing.
