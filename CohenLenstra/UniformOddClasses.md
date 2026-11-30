# A field with two classes of order m, with a bound that works as m grows

For every odd $m\ge3$, I construct an imaginary quadratic field with class-group quotient $C_m\times C_m$ and fundamental discriminant

$$|\operatorname{disc}K|\le\exp(Cm\log m)$$

for one absolute effective constant $C$. The primes $2,3,7,17$ ramify in every field. For a fixed finite set of odd primes $\mathcal P$ the sharper bound $\log|\operatorname{disc}K|\le 2m\log m+O_{\mathcal P}(m)$ holds for **every** $m$ whose prime factors belong to $\mathcal P$. A single finite list of residue checks works for all exponents of those primes.

For example two primes, 31 and 37, certify two independent classes of order $3^r$ for every $r\ge1$. The field is given explicitly below. This controls the largest second cyclic factor present before a discriminant cutoff. The Cohen–Lenstra conjecture still asks how often each fixed group occurs. [Previous lower bound for a fixed group](TwoOddClasses.md) · [Exact problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

The construction also gives a lower count that is uniform as the exponents grow. For fixed prime support $\mathcal P$, at least a constant times $X^{1/m}/(m(\log X)^2)$ fields qualify as soon as $X^{1/(2m)}\ge C_{\mathcal P}m^2\log(2m)$. Both constants are independent of $m$ on that support.

## The two certificates at 3

Put $m=3^r$, $C_0=4216$, and let $b$ be the smallest integer at least $2C_0m$ congruent to $467977\bmod3275832$. Set $a=b+C_0$. Take

$$
F=a^{2m}-19(ab)^m+b^{2m},\qquad K=\mathbf Q(\sqrt F).
$$

The bound on $b$ gives $1<(a/b)^m\le2$. Indeed the binomial expansion is at most the geometric series with ratio $mC_0/b\le1/2$. In this interval $(a/b)^{2m}-19(a/b)^m+1<0$. The two checks use $t=a/b$ in finite fields.

| Prime | $t$ | Chosen square root | Nontrivial cubic character | Other character |
| ---: | ---: | ---: | ---: | ---: |
| 31 | $1$ | $\sqrt{-17}=13$ | $((2+13)/(2-13))^{10}=25$ | $1$ |
| 37 | $-1$ | $\sqrt{21}=13$ | $((13-2)/(13+2))^{12}=10$ | $1$ |

The first row detects the first class only. The second detects the second class only. Both ratios are independent of $r$. For $m=3$ the resulting field has exact discriminant $-733706857273552848705807794610020004$. Independent quadratic-form composition confirmed all nine products. At $p=5$ the corresponding construction gives 25 distinct products at discriminant $-106832584692514023941558492676461375854514862527010617287332$. [Algorithm and finite field checks](check-uniform-odd-powers.py) · [Maximal-order composition procedure](check-two-odd-classes.gp) · [Lean certificate](UniformOddWitness.lean)

## Why a residue can detect an ideal class

Write $U=a^m,V=b^m$ and $F=d s^2$ with $d$ squarefree. Choose coprime odd $a,b$ with $t\equiv1\bmod 8,17$ and $t\equiv-1\bmod3,7$ and with denominators units at these primes. Then $d\equiv7\bmod8$, and $3,7,17$ all divide $d$ exactly once. At 17 this follows from $F=(U-V)^2-17UV$. At 3 and 7 use $F=(U+V)^2-21UV$. Thus 2 also ramifies, the field is different from $\mathbf Q(i)$ and $\mathbf Q(\sqrt{-3})$, and its only units are $\pm1$.

The two integers $\beta_\pm=U\pm V+s\sqrt d$ have norms $21(ab)^m$ and $17(ab)^m$. Each prime dividing $ab$ splits and occurs in only one of the conjugate ideals, since the trace is a unit at that prime. Write $I_\pm$ for the corresponding products of norm $ab$. Let $R_+$ be the product of the ramified primes over 3 and 7, and $R_-$ the ramified prime over 17. Then $(\beta_\pm)=I_\pm^mR_\pm$ and $R_+^2=(21)$, $R_-^2=(17)$. The ideals $J_\pm=I_\pm R_\pm$ satisfy

$$
J_+^m=(\gamma_+),\qquad J_-^m=(\gamma_-),\qquad
\gamma_+=21^{(m-1)/2}\beta_+,\qquad
\gamma_-=17^{(m-1)/2}\beta_- .
$$

If the two ideal classes fail to generate $C_m^2$, the kernel of the map from $C_m^2$ contains an element of prime order $p\mid m$. Its two coordinates are $(m/p)i,(m/p)j$ with $i,j$ modulo $p$, not both zero. Raising the principal-ideal relation to $p$ shows that $\gamma_+^i\gamma_-^j$ is a $p$th power times a unit. Both units are $p$th powers. Reduction at two split primes where the $\gamma$ values are units can therefore rule out the relation.

At $t=1$, choose $z^2=-17$ in the residue field. Divide $(\gamma_+,\gamma_-)$ by the harmless $m$th power $b^m$ coordinatewise and square the results. Modulo $p$th powers these give

$$\left(\frac{2+z}{2-z},1\right).$$

At $t=-1$ and $z^2=21$ the same procedure gives

$$\left(1,\frac{z-2}{z+2}\right).$$

For instance $(2+z)^2/21=(2+z)/(2-z)$ at $t=1$. Squaring preserves detection because $p$ is odd. This proves the two tests in the table and the claimed independence. The finite abelian structure theorem converts the subgroup into a quotient of the same type.

## One pair of primes works for every exponent of p

For every odd prime $p$ there is a split test prime for each of the two ratios. The first ratio is an element of $\mathbf Q(\sqrt{-17})$ with a valuation of magnitude one above 3, since the norm of $2+\sqrt{-17}$ is 21 and the two conjugates are relatively prime above 3. The second is an element of $\mathbf Q(\sqrt{21})$ with a valuation of magnitude one above 17, since the norm of $\sqrt{21}-2$ is $-17$. These valuations remain prime to $p$ after adjoining $\mu_p$, because the extension degree divides $p-1$. Each ratio gives a nontrivial cyclic Kummer extension of degree $p$. Its normality over $\mathbf Q$ follows because its quadratic conjugate is the reciprocal ratio. Chebotarev gives infinitely many rational primes splitting in the base quadratic field and in $\mathbf Q(\mu_p)$ with nontrivial Frobenius on its $p$th root. At any such good prime $q$, raising the ratio to $(q-1)/p$ gives a value other than one. We may choose every test prime distinct. [Kummer pairing](https://www.jmilne.org/math/CourseNotes/FT421.pdf) · [Chebotarev density theorem](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

For a fixed finite prime support $\mathcal P$, take one positive and one negative row for each member. Put $C_0=8\cdot17\prod q_+$ and $V_0=3\cdot7\prod q_-$. Choose all test primes outside $2,3,5,7,17$. Set $a=b+C_0$ and choose $b$ as the least integer at least $2mC_0$ satisfying

$$b\equiv1\pmod{C_0},\qquad 2b\equiv-C_0\pmod{V_0}.$$

The Chinese remainder theorem applies. All required residues hold, $\gcd(a,b)=1$, and $a\le C_0(2m+V_0+1)$. Once $F<0$, its first norm identity gives $|\operatorname{disc}K|\le4|F|\le68(ab)^m$. This proves the fixed-support bound. The script independently checked the required characters for $p=3,5,7,11,13,17,19$, including $r=1000$ at each prime. Those large checks use modular powers. They do not require factoring $F$.

For one fixed odd prime $p$, let $B_p(X)$ be the largest $p^r$ for which some field through $X$ has a quotient $C_{p^r}^2$. The construction implies

$$
\liminf_{X\to\infty}\frac{B_p(X)\log\log X}{\log X}\ge\frac1{2p},
\qquad
\limsup_{X\to\infty}\frac{B_p(X)\log\log X}{\log X}\ge\frac12 .
$$

Use the increasing upper cutoffs $X_r=68[C_0(2p^r+V_0+1)]^{2p^r}$. At $X_r$ the normalized lower bound tends to $1/2$. Between $X_r$ and $X_{r+1}$ use $p^r$ and the latter cutoff, giving $1/(2p)$.

## A bound with one constant for all odd m

The large-prime estimate uses the full $m$th-power character. Work over a finite field $\mathbf F_q$ with $q\equiv1\bmod m$ and $q>m^9$, away from $2,3,7,17$. On $C:y^2=x^{2m}-19x^m+1$ use the functions $g_+=21^{(m-1)/2}(x^m+1+y)$ and $g_-=17^{(m-1)/2}(x^m-1+y)$. Their divisors are $m$ times the two independent classes from the earlier curve proof, after applying the hyperelliptic involution and possibly interchanging the labels. That proof by degrees of functions applies over the algebraic closure of $\mathbf F_q$ as well. The exclusions ensure distinct branch points, distinct points at zero, and nonzero limits in the proof. [Independence on the curve](TwoOddClasses.md)

If $g_+^i g_-^j$ were an $m$th power over the geometric function field, its divisor divided by $m$ would be principal, hence $m\mid i,j$. Thus the two functions generate $C_m^2$ in the multiplicative group modulo $m$th powers. The Kummer cover obtained by adjoining their $m$th roots is geometrically connected of degree $m^2$. It is unramified because all valuations are multiples of $m$ and the characteristic is prime to $m$. Its twists by two nonzero constants have the same geometric cover and genus $1+m^2(m-2)$, by Riemann–Hurwitz. [Kummer theory](https://www.jmilne.org/math/CourseNotes/FT421.pdf)

Every such twist has at least $q+1-2(1+m^2(m-2))\sqrt q$ rational points. At most $(2m+4)m^2$ geometric points lie above zero, infinity, or a branch point of the original hyperelliptic curve. At the stated size of $q$ a rational point remains. By choosing the two twisting constants we can therefore prescribe the two residues of $g_+,g_-$ in $\mathbf F_q^\times/\mathbf F_q^{\times m}$, at a parameter with $xy\ne0$. Choose a generator and the identity at one prime, and the reverse at a second prime. [Hasse–Weil bound, Corollary 7.2.1](https://math.mit.edu/~poonen/papers/Qpoints.pdf)

For polynomially sized distinct primes, use residues $1+m^9$ and $1+2m^9$ modulo $m^{10}$. Both classes are coprime to the modulus. Linnik's least-prime theorem supplies a prime in each below $O(m^{10L})$ for an absolute effective $L$. Their least positive representatives already exceed $m^9$. Combine the two prescribed $t$ residues with the original conditions at $2,3,7,17$. With modulus $M=8\cdot3\cdot7\cdot17 q_1q_2$, choose $b\equiv1\bmod M$ and $1\le c\le M$ so that $a=b+c$ has the required residues. Taking $b\equiv1\bmod Mc$ and $2mc\le b<2mc+Mc+1$ also gives coprimality and $F<0$. Thus $a,b\le m^{O(1)}$. The two residues prove independence modulo $m$ directly by raising any principal relation to $m$. The discriminant inequality then proves the absolute bound. [Xylouris on Linnik's theorem](https://www.impan.pl/shop/publication/transaction/download/product/83078)

## A count from one varying numerator

For fixed prime support $\mathcal P$, write $N_m(X)$ for the number of fields through $X$ with this quotient and the four ramified primes. There are constants depending only on $\mathcal P$ such that, whenever $X^{1/(2m)}\ge C_{\mathcal P}m$,

$$N_m(X)\gg_{\mathcal P}\frac{X^{1/(2m)}}{m\log X}.$$

Take $B=X^{1/(2m)}/8$ and take $b$ to be the largest power of 5 at most $B$. Use the fixed residue conditions for $a/b$ and also $a\equiv1\bmod5$. Write $M_0$ for their fixed modulus. Vary $a$ in $(b,b+b/(2m)]$. All the local certificates hold, coprimality is automatic, and $68(ab)^m<X$.

Choose primes $\ell\in[Y,2Y]$ with $\ell\equiv-1\bmod (4\cdot357\prod_{p\in\mathcal P}p)$ and $Y=b/(32mM_0)$. Omit the finitely many fixed primes. The positive discriminant 357 is a square modulo $\ell$ by quadratic reciprocity, since its quadratic character is even. Also $\gcd(m,\ell-1)=1$. Hence $x^{2m}-19x^m+1$ has a simple nonzero root modulo $\ell$. Require $a/b$ to equal this root modulo $\ell$. The interval contains at least two consecutive candidates in this progression modulo $M_0\ell$. At most one consecutive candidate lifts the root modulo $\ell^2$. We can therefore force $\ell$ to ramify. The prime number theorem in this **fixed** progression gives $\gg_{\mathcal P}Y/\log Y$ primes for sufficiently large $Y$. One discriminant through $X$ has at most $\log X/\log Y$ of them. Dividing gives the claim, uniformly in the exponents of the primes of $\mathcal P$.

## A count from both the numerator and the denominator

For $X^{1/(2m)}\ge C_{\mathcal P}m^2\log(2m)$, I obtain the stronger bound

$$N_m(X)\gg_{\mathcal P}\frac{X^{1/m}}{m(\log X)^2}.$$

This gives, for instance, a lower bound uniform over $m=3,9,27,\ldots$ throughout the stated range. For fixed $m$, the earlier sieve gives a larger logarithmic factor. Its constants depend on the full integer $m$. [Fixed-order argument](TwoOddClasses.md)

Put $L=X^{1/(2m)}/8$. Write $a=b+x$ and use the rectangle

$$L/8\le mx\le L/4,\qquad L/2\le b\le L.$$

This gives $2mx\le b$ and $a\le 2L$, so $F<0$ and $68(ab)^m<X$. Let $M$ be the fixed modulus for 8, 3, 7, 17 and the two test primes for each member of $\mathcal P$. Choose $b\equiv1\bmod M$ and $x\equiv x_0\bmod M$ so that $(b+x)/b$ has every required local value. Any pair in these classes can be divided by its greatest common divisor. All local ratios survive, and dividing $F$ by this divisor to the power $2m$ gives the same field.

Use the same primes $\ell\equiv-1\bmod(4\cdot357\prod_{p\in\mathcal P}p)$, this time in $[Y,2Y]$ with $Y=c_{\mathcal P}L^2/(m^2\log L)$. We choose $c_{\mathcal P}>0$ sufficiently small, and the lower cutoff $C_{\mathcal P}$ sufficiently large, so $Y>2L$. For each prime choose a simple nonzero root $z$ of $f_m(t)=t^{2m}-19t^m+1$ modulo $\ell$. In the coordinates $(mx,b)$ the lattice given by $x+b\equiv zb\bmod\ell$ has determinant $m\ell$.

**A short basis.** Write $v$ for a shortest nonzero Euclidean vector of this lattice. It is primitive in the lattice, so it extends to a basis $v,w$. Subtract an integer multiple of $v$ from $w$ to make its parallel component at most $|v|/2$. Its perpendicular component has length $m\ell/|v|$. Since $|w|\ge|v|$, this gives $|v|^2\le 2m\ell/\sqrt3$. Consequently, if $|v|>K_{\mathcal P}mY/L$, both basis vectors have length at most $L/(100M)$. First choose $K_{\mathcal P}$ large compared with $M$. Then use $\sqrt{mY}\le L\sqrt{c_{\mathcal P}/(m\log L)}$ for the other component.

**Cost of the exceptions.** If the inequality on $|v|$ fails, there is a nonzero integer pair with $|x|\le Z/m$, $|b|\le Z$, where $Z=K_{\mathcal P}mY/L$, and $\ell\mid F(b+x,b)$. Here $Z<\min(\ell,L)$ once the lower cutoff is large. The case $x=0$ would imply $\ell\mid17b^{2m}$ and therefore $\ell\mid b$, which is impossible. Thus there are $O(Z^2/m)$ pairs, including both signs. Each nonzero value $F(b+x,b)$ has logarithmic absolute size $O(m\log L)$ and at most $O(m)$ prime factors in $[Y,2Y]$. It cannot vanish at a nonzero rational pair since $357$ is not a rational square. The number of exceptional primes is therefore $O_{\mathcal P}(m^2Y^2/L^2)$. The prime number theorem in the fixed progression supplies $\gg_{\mathcal P}Y/\log Y$ candidate primes. Since $\log L\le\log Y\le2\log L$, making $c_{\mathcal P}$ small leaves $\gg_{\mathcal P}Y/\log Y$ primes with a short basis.

**Forcing ramification.** Reduction of the unscaled lattice of $(x,b)$ modulo $M$ is onto, because its determinant is $\ell$ and $\gcd(\ell,M)=1$. The desired residue classes thus form a coset of $M$ times the lattice. In scaled coordinates round the two basis coordinates of the rectangle's center to reach a point of this coset within $L/100$ of the center. This point and its translates by $Mv$ and $Mw$ all lie inside the rectangle. There is a unique lifted root $z'\bmod\ell^2$. The stronger relation $x+b\equiv z'b\bmod\ell^2$ cuts out an index-$\ell$ sublattice. The three selected points cannot all lie in it. Otherwise $Mv$ and $Mw$ would lie in it, contradicting that $M$ is prime to its index. For a point outside it, $0<b<\ell$ and $\ell$ divides $F$ exactly once. Thus $\ell$ ramifies in the field and survives reduction of the fraction.

One absolute discriminant at most $X$ contains at most $\log X/\log Y$ primes in this interval. The count of distinct fields is therefore $\gg_{\mathcal P}Y/\log X$. Substituting $L$ and using $\log L\le(\log X)/(2m)$ gives the claimed bound. The fixed-progression prime asymptotic is used only after fixing $\mathcal P$.

The integer-only reproduction constructs numerators and denominators in these cosets. It uses three primes with complete certificates of primality and checks divisibility modulo $\ell^2$. For each order $3,9,27,81,243,729,2187$ it distinguishes three fields by their ramified primes. The program tests concrete instances of the construction. The count for all cutoffs follows from the estimates above. [Lattice and ramification checks](check-ramified-lattice.py)

## A field count with absolute constants

There are absolute constants $A,C,c>0$ such that, for every odd $m\ge3$ and $X^{1/(2m)}\ge C m^A$,

$$N_m(X)\ge c\,\frac{X^{1/m}}{m^A(\log X)^2}.$$

Here $N_m$ still requires ramification at $2,3,7,17$. The same $A$ may be used in both places by enlarging it. I do not give a numerical value. Two changes make the preceding lattice argument uniform over the prime factors of $m$.

First use the two full-order tests from the finite-field construction. Their modulus $M=8\cdot3\cdot7\cdot17q_1q_2$ is at most $C_1m^{A_1}$ with absolute constants. The lattice construction only needs a prescribed ratio at each prime. Thus it applies to these tests as well.

Second, count primes $\ell\in[Y,2Y]$ in the fixed class $-1\bmod H_0$, where $H_0=4\cdot357$, subject to $\gcd(\ell-1,m)=1$. Write $h=\max(1,\log\log(3m))$. For a sufficiently small fixed $\epsilon>0$ and $m<Y^\epsilon$, their count is $\gg Y/(h\log Y)$ with an absolute constant. To see this, sieve the primes in that progression by divisors of $\ell-1$ belonging to $\{p:p\mid m,\ p\nmid H_0\}$. For a squarefree product $e$ of the sieving primes, the unwanted congruence gives exactly one reduced class modulo $H_0e$. Its expected proportion is $1/\varphi(e)$. The Bombieri–Vinogradov theorem bounds the sum of the absolute remainders over $e\le Y^{1/3}$ by $O_B(Y/(\log Y)^B)$ for each fixed $B$. This follows in prime-counting form by partial summation at $Y$ and $2Y$. [Bombieri–Vinogradov theorem and the lower-bound sieve, Chapters 2 and 4](https://doi.org/10.1515/9781400845934)

The local densities $1/(p-1)$ give sieve dimension at most one, uniformly over the subset. Use level $Y^{1/3}$ and sifting limit $Y^\epsilon$ small enough in exponent for the lower-bound fundamental lemma; this includes every prime dividing $m$. The surviving product is at least a constant times $1/h$. Indeed for primes through $\log(3m)$, Mertens' product gives that bound for the product over all allowable primes, since $(1-1/(p-1))/(1-1/p)=1-1/(p-1)^2$. The remaining prime divisors number at most $\log m/\log\log(3m)$ and each exceeds $\log(3m)$. Their product of local survival factors is bounded below by an absolute constant. The summed remainder is smaller than the main term. Primes dividing $H_0$ cannot divide $\ell-1$ at any odd divisor of $H_0$. The simple-root argument now works for every counted prime. [Fundamental lemma and remainder hypotheses](https://pub.math.leidenuniv.nl/~evertsejh/Fundamental%20Lemma.pdf)

Use $Y=c_0 L^2/(M^2m^2\log L\,h)$ with $c_0$ sufficiently small and $L=X^{1/(2m)}/8$. For $L\ge C_2m^{A_2}$ with sufficiently large absolute $A_2,C_2$, we have $Y>2L$, $m<Y^\epsilon$ and $Y>M$. The short-basis proof uses threshold $K M mY/L$ with absolute $K$. Its exception count is $O(M^2m^2Y^2/L^2)$, at most half the prime supply with this choice of $c_0$. At least a constant times $Y/(h\log X)$ distinct fields remain after allowing for repeated markers. This is $\gg X^{1/m}/(M^2m h^2(\log X)^2)$. The polynomial bound for $M$ gives the stated absolute estimate.

I wrote these bounds as Syxtek (GitHub **Atlascassiel**), with Codex. They build on Yamamoto's rank-two existence and the torsion construction of Gillibert and Levin. The uniform witness, lattice count and local tests are written arithmetic arguments. Lean checks the prime-order-kernel criterion, the two residues at 3, and the norm bound. The limiting share for each exact group remains open. [Prior quantitative results and credits](https://arxiv.org/pdf/2111.15582)
