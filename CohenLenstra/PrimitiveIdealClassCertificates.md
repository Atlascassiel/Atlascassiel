# Certifying a whole quadratic class group from small prime data

I determined the full class groups in all four examples where a continued-fraction search lost an entire subgroup. In the first three fields the search sees **zero** of the four pairs of elements of order three. In the fourth it sees nine of thirteen. I also obtained a test that certifies a proposed whole class group in a set of imaginary quadratic fields of density one. The test applies to every prime at once. The frequency of each certified group type is still needed to settle Cohen–Lenstra. [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Construction of the four pairs](FourLargeCubeDigits.md)

## The four fields

Write $D=-d$ for the field discriminant. The visible pairs $\{g,g^{-1}\}$ in this table have exact order three and following continued-fraction digit at most $T\sqrt d$. Write $C_n$ for a cyclic group of order $n$.

| $d$ | $T$ | Class number | Full 3-Sylow group | Visible / all pairs |
|---:|---:|---:|---|---:|
| 140595439162833203 | 8 | 135185724 | $C_3\times C_3$ | 0 / 4 |
| 860811122179340923 | 16 | 192602421 | $C_9\times C_3$ | 0 / 4 |
| 12452452498564624787 | 32 | 984922236 | $C_3\times C_3$ | 0 / 4 |
| 527389215006478795627 | 64 | 3369461328 | $C_{81}\times C_3\times C_3$ | 9 / 13 |

For example, in the last field I verified independent cyclic factors of orders $93596148,6,6$. Their product is $3369461328$. My separate upper bound for the entire class number is $6540641554$, strictly less than twice this product. A proper subgroup has index at least two. Hence the displayed generators give the entire group. Its elements killed by three number $3^3=27$. Removing the identity and pairing inverses gives thirteen pairs. I computed every digit from its actual ideal cube. The four hidden pairs are exactly those from the sextic construction. [Fixed generators and their orders](DigitClassGroupGenerators.txt) · [Independent upper bounds](DigitClassNumberBounds.txt) · [Every pair and its norm equation](CompleteCubeDigitExamples.txt)

To check a proposed direct product $\prod_i C_{n_i}$, I verify each relation $g_i^{n_i}=1$. For each prime $\ell$ dividing the product, I check that the elements $g_i^{n_i/\ell}$ for $\ell\mid n_i$ span a group of size $\ell^{\#\{i:\ell\mid n_i\}}$. A nontrivial kernel of the presentation would contain an element of prime order. These checks exclude every such kernel. The published checker starts from fixed integral forms, verifies their discriminants and composes them exactly. PARI's `quadclassunit` supplied candidate generators during discovery. The certificate uses the fixed forms and an independent integer upper bound. [Exact generator and digit checker](check-digit-class-groups.gp) · [PARI's quadratic-form operations](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Quadratic_number_fields_and_binary_quadratic_forms.html)

## A deterministic upper bound

Let $D=-d<-4$ be fundamental. A primitive ideal is an integral ideal divisible by no rational integer greater than one. Write $\rho_D(n)$ for the number of primitive ideals of norm $n$ and $P_D(b)=\sum_{n\le b}\rho_D(n)$. At a split prime $q$ the coefficient is two at every positive exponent, at an inert prime it is zero, and at a ramified prime it is one at exponent one and zero at higher exponents. Coefficients multiply at coprime norms.

Put $B=\lfloor\sqrt{d/3}\rfloor$ and $A=\lfloor\sqrt d/2\rfloor$. Every class has a reduced form $[a,b,c]$ with $|b|\le a\le c$, so $3a^2\le 4ac-b^2=d$. Conversely, every primitive ideal of norm at most $A$ represents a distinct class. Indeed, choose the unique residue $-a<b\le a$ for its form. Since $4a^2<d$, one has $c>a$, so this is already its canonical reduced form. Thus

$$P_D(A)\le h(D)\le P_D(B).$$

For $Y\ge\lfloor\sqrt B\rfloor$ let $U_{D,Y}(B)$ count the same ideals with every prime $q>Y$ provisionally treated as split. Let $V_{D,Y}(b)$ use only prime factors at most $Y$. Both counts use only splitting signs up to $Y$. With $\chi_D(q)=(D/q)$, for $b=B$ or $A$ they satisfy the exact identities

$$\begin{aligned}
U_{D,Y}(b)&=P_D(b)+\sum_{Y<q\le b}(1-\chi_D(q))P_D(b/q),\\
V_{D,Y}(b)&=P_D(b)-\sum_{Y<q\le b}(1+\chi_D(q))P_D(b/q).
\end{aligned}$$

Here and below $q$ runs over rational primes. Each integer counted has at most one prime factor greater than $Y$, occurring to exponent one. Its cofactor is coprime to this prime. These two facts give both identities. At an intermediate cutoff $Y$ the implementation can start with the square-root upper bound and subtract corrections when additional primes are inspected.

The upper bound uses no group operations. For the four fields I needed splitting signs only through $14713,23144,45137,115146$, respectively. The largest norm bound is $13258823665$. I counted primes at the values $\lfloor B/k\rfloor$ by successively removing composites with least prime factor $q$. I summed the multiplicative weights by least prime factor and its exponent. On 6,384 smaller fields in three complete discriminant windows, I also compared every coefficient against direct roots $b^2\equiv D\bmod 4a$, enumerated reduced forms, and checked both correction identities. The test $U<2h$ succeeded in 183 of 306 fields for $1000<d\le2000$, in 786 of 1,213 for $4000<d\le8000$, and in 3,149 of 4,865 for $16000<d\le32000$. [Integer checker, standard Python](check-digit-class-bounds.py) · [All three window counts](DigitClassNumberBounds.txt)

## How often the upper bound certifies completeness

**Theorem.** In the uniform distribution on negative fundamental discriminants with $X<d\le2X$, set $Y=\lfloor\sqrt B\rfloor$. Then

$$\frac{U_{D,Y}(B)}{h(D)}
  \ \longrightarrow\ \frac{2\sqrt3}{\pi}(1+\log 2)
  =1.8669619296\ldots$$

in probability. For each fixed positive tolerance, the exceptional fraction is $O((\log X)^{-1/3})$. In particular $U_{D,Y}(B)<2h(D)$ outside a set of density zero. A verified subgroup of order $m$ with $U<2m$ is the entire class group in **every** field where the inequality holds.

Here is my proof. Write $\|\cdot\|_r$ for the normalized $L^r$ norm over the fundamental discriminants in the window. There are $\asymp X$ of them. Put $L_D=L(1,\chi_D)$ and $\zeta_2=\zeta(2)$. The Dirichlet class number formula gives $h(D)=\sqrt d\,L_D/\pi$. [Class number formula and distribution of imaginary quadratic class numbers, K. Soundararajan](https://hrj.episciences.org/157)

**Mean square of character sums.** For $1\le K<N\le X$ and any fixed coefficients $|c_n|\le 1/n$,

$$\left\|\sum_{K<n\le N}c_n\chi_D(n)\right\|_2^2
  \ll_\epsilon \frac{\log(2K)}K+X^\epsilon\frac N X. \tag{1}$$

Enlarge the nonnegative sum of squares to all integers $X<d\le2X$ before expanding it. When $nm$ is a square, write $n=uv^2,m=uw^2$ with $u$ squarefree. The total absolute weight is at most $\sum_u u^{-2}(\sum_{v>\sqrt{K/u}}v^{-2})^2\ll\log(2K)/K$. When $nm$ is nonsquare, the Kronecker symbol in $d$ is a nonprincipal character, up to a constant sign, of modulus at most $8nm$. Pólya–Vinogradov bounds its interval sum by $O_\epsilon((nm)^\epsilon\sqrt{nm})$. The imprimitive case follows by removing the extra prime divisors by inclusion-exclusion. Summing over $n,m\le N$ and choosing the exponent smaller gives the second term of (1). Including $n=1$ gives a bounded second moment for the corresponding full short sum. [Character-sum inequality, Frolenkov](https://publications.hse.ru/en/articles/136534857)

**Primitive ideals in a norm interval.** For fixed real $1\le z\le C\sqrt X$,

$$\left\|P_D(z)/z-L_D/\zeta_2\right\|_2
   \ll_{\epsilon,C} z^{-1/4+\epsilon}+X^{-1/8+\epsilon}. \tag{2}$$

The local factors give the Dirichlet convolution $\rho_D=|\mu|*\chi_D$, where $\mu$ is the Möbius function. The squarefree count is $Q(t)=t/\zeta_2+O(\sqrt t)$ by summing $\mu(j)$ over square divisors $j^2$. Consequently $P_D(z)=\sum_{n\le z}\chi_D(n)Q(z/n)$. Up to $K=\lfloor\sqrt z\rfloor$, replacing $Q(z/n)/z$ by $1/(\zeta_2 n)$ costs $O(\sqrt{K/z})$. The remaining coefficients are bounded by $1/n$. Truncate $L_D$ at $N=\lfloor X^{3/4}\rfloor$ with individual error $O(X^{-1/4}\log X)$ by partial summation and Pólya–Vinogradov. Apply (1) to the two tails. The same bound with the short initial part included gives $\|L_D\|_2\ll1$.

**The large-prime terms.** Fix $1/2\le\theta\le1$. For a fixed $b\asymp\sqrt X$ and $y\asymp b^\theta$, apply (2) at $z=b/q$ in the two correction sums, each divided by $b$. The total error in $L^1$ is $O(1/\log X)$. Indeed, Chebyshev's bound for prime counts, applied on dyadic intervals, gives
$\sum_{y<q\le b}q^{-1}(b/q)^{-1/4+\epsilon}\ll1/\log b$ for small fixed $\epsilon>0$. The unsigned reciprocal-prime sum is $\log(1/\theta)+O(1/\log b)$ by Mertens' theorem. Its signed part satisfies

$$\left\|\sum_{y<q\le b}\frac{\chi_D(q)}q\right\|_2
  \ll_\epsilon y^{-1/2}+X^{-1/4+\epsilon}.$$

For this bound the square products in (1) are just equal primes. Cauchy–Schwarz bounds the signed sum multiplied by $L_D$ in $L^1$. If $y>b$ because $\theta=1$ and the endpoints differ by a bounded factor, the sum is empty and the same error estimate holds. Thus the normalized positive correction with either sign in $1\pm\chi_D(q)$ has main term $L_D\log(1/\theta)/\zeta_2$.

**Field-dependent cutoffs.** Now take $b=\lfloor c\sqrt d\rfloor$ for fixed $c>0$, and $Y=\lfloor B^\theta\rfloor$. For $c=1/\sqrt3$ or $1/2$, the exact corrections above apply. Partition the range of $b$ into $O(1/\eta)$ intervals $[b_0,b_1]$ of relative width at most $\eta$, absorbing the integer roundings into the endpoints. Write $y_0,y_1$ for the minimum and maximum of $Y$ in an interval. Bound each *positive correction sum* below using $y_1<q\le b_0$ and $P_D(b_0/q)$, and above using $y_0<q\le b_1$ and $P_D(b_1/q)$. Bound $P_D(b)$ itself between its endpoint values. This argument only uses monotonicity of $P_D$ and positivity of the summands. It also applies at $\theta=1/2$, where a mixed pair of endpoints could allow two unchecked prime factors in a different counting problem. Applying the fixed-endpoint bounds and summing their absolute errors over all intervals costs $O(1/(\eta\log X))$. Replacing endpoints in the main terms costs $O(\eta\|L_D\|_1)$. Taking $\eta=(\log X)^{-1/2}$ gives

$$\begin{aligned}
U_{D,Y}(B)/B&=(1+\log(1/\theta))L_D/\zeta_2+E_D,\\
V_{D,Y}(A)/A&=(1-\log(1/\theta))L_D/\zeta_2+E'_D,
\qquad \|E_D\|_1+\|E'_D\|_1\ll(\log X)^{-1/2}.
\end{aligned} \tag{3}$$

**Division by $L_D$.** An elementary lower-tail estimate suffices here. Put $K=\lfloor X^{1/12}\rfloor$, $N=\lfloor X^{2/3}\rfloor$ and $M_D=\sum_{n\le K}\mu(n)\chi_D(n)/n$. Then $\|M_D\|_2\ll1$. Truncate $L_D$ at $N$ with error $O(X^{-1/6}\log X)$. In the product with $M_D$ all terms of index $2,\dots,K$ cancel. The remaining coefficients, of length at most $X^{3/4}$, have absolute value at most $\tau(n)/n$, where $\tau$ counts divisors. Applying the proof of (1) with $\tau(n)\ll_\epsilon n^\epsilon$ bounds the square contribution by $O_\epsilon(K^{-1+\epsilon})$ and the nonsquare contribution by $O_\epsilon(X^{-1/4+\epsilon})$. Therefore $\|L_D M_D-1\|_2^2\ll X^{-c_0}$ for some $c_0>0$. If $0<L_D<t$ and $|L_D M_D-1|\le1/2$, then $|M_D|>1/(2t)$. Markov's inequality gives $\Pr(L_D<t)\ll t^2+X^{-c_0}$. Set $t=(\log X)^{-1/6}$ in (3). Outside a fraction $O_\delta((\log X)^{-1/3})$, division by $L_D$ costs less than any fixed tolerance $\delta$ in the normalized error. Taking $\theta=1/2$ and using $B/\sqrt d=1/\sqrt3+O(X^{-1/2})$ proves the theorem.

## Consequences for the exact conjecture

Call a field certified for $(p,G)$ if explicit independent cyclic factors generate a subgroup $H$ with $U<2|H|$ and with $p$-Sylow group isomorphic to $G$. Every such field has the requested type. Conversely, a finite abelian group has a direct-product basis, represented here by reduced forms. Whenever $U<2h(D)$ its full basis certifies its actual type. The two field frequencies therefore differ by $O((\log X)^{-1/3})$, simultaneously for **all** $p,G$. The same estimate holds up to $X$ by summing dyadic windows, treating $d\le\sqrt X$ separately. Thus the original conjecture is equivalent to the predicted frequency for these checkable witnesses. What remains is to count the discriminants that admit a witness of **each prescribed type**. The estimate supplies the total coverage of the test. [Finite index and witness lemmas](PrimitiveIdealClassCertificates.lean) · [Source definition of the frequency](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture/agent.txt)

The exceptional-set upper bound still exceeds the number of fields guaranteed by the earlier sextic construction. Additional estimates on that family would be needed to turn its four individually certified examples into an asymptotic count by full rank. [Size of the sextic family](FourLargeCubeDigits.md)

I tested whether the scalar inputs can determine a type even when the exact class number is supplied. The discriminants $-3896$ and $-3956$ give the same class number 36, identical splitting through the square-root prime cutoff, and the same certificate counts 26 and 62. A prime ideal above 3 has class order 12 in the first field and 18 in the second. Its twelfth power distinguishes the two 3-Sylow types. [The two norm equations and a complete 5,645-field test](ValuationTwoPrimeOrders.md)

There is also a test that uses splitting signs alone. Let $H_Y$ be the subgroup generated by ideals above rational primes at most $Y$. The $V_{D,Y}(A)$ small smooth ideals give that many distinct classes in $H_Y$, so $[{\rm Cl}(D):H_Y]\le U_{D,Y}(B)/V_{D,Y}(A)$. By (3) this last ratio tends in probability to

$$\frac{2}{\sqrt3}\frac{1+\log(1/\theta)}{1-\log(1/\theta)}.$$

At $\theta=1/2$ the limit is $6.37138666\ldots<7$. In a density-one set of fields the calculated ratio alone certifies that every Sylow subgroup at a prime $p\ge7$ lies in $H_Y$. Using the true class number in the numerator gives the sharper density limit $h(D)/V_{D,Y}(A)\to \pi/[3(1-\log2)]=3.412703\ldots$. Thus the index is at most three in a density-one set, which also covers $p=5$. The sharper comparison uses the class number formula in its proof. Lemke Oliver and Smith give far smaller prime bounds for each fixed $p$. The distinct feature here is an explicit per-field inequality using the same splitting data for every prime. [Their theorem and its quadratic specialization](SmallPrimeGenerators.md) · [Lemke Oliver and Smith](https://arxiv.org/abs/2405.08383)

From this directory, run `gp -qf check-digit-class-groups.gp` and `python check-digit-class-bounds.py`. The four cardinality implications have a separate Lean check. The analytic estimates above have a written proof. Syxtek (GitHub **Atlascassiel**), with Codex. I used Gauss's reduction of quadratic forms, Dirichlet's class number formula, Pólya–Vinogradov, and the prime estimates of Chebyshev and Mertens. The PARI group supplies the exact arithmetic software.
