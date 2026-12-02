# How many splitting signs certify a class number?

A complete set of generators for an imaginary quadratic class group can be certified by knowing the splitting of considerably smaller primes than the square root of the norm bound. The result below holds outside $O_\epsilon(X^\epsilon)$ fields in each discriminant window, for any fixed $\epsilon>0$. This is small enough to apply inside a family containing at least a fixed positive power of $X$ distinct fields. A separate integer calculation certifies **every one of the 9,172 fields** in the published window. [Finite certificates and examples](SexticFullGroups.md) · [Earlier square-root cutoff](PrimitiveIdealClassCertificates.md)

## The limiting constant

Let $D=-d<-4$ be fundamental and $X<d\le2X$. Put $B=\lfloor\sqrt{d/3}\rfloor$. Fix $u\ge1$ and put $Y=\lfloor B^{1/u}\rfloor$. Write $U_{D,Y}(B)$ for the number of primitive ideals of norm at most $B$ when every prime above $Y$ is provisionally treated as split. The true count uses the quadratic character $\chi_D$ at every prime. Gauss reduction gives $h(D)\le U_{D,Y}(B)$.

Define $W(u)=1$ on $0\le u\le1$ and, for $u>1$, put

$$
W(u)=1+\sum_{1\le k\le u}\frac1{k!}
\int_{\substack{t_1,\ldots,t_k\ge1\\t_1+\cdots+t_k\le u}}
             \frac{dt_1\cdots dt_k}{t_1\cdots t_k}.
$$

**Theorem.** For each fixed $\epsilon>0$ one can remove $O_\epsilon(X^\epsilon)$ discriminants from the window so that, uniformly on the rest,

$$
\frac{U_{D,Y}(B)}{h(D)}=\frac{2\sqrt3}{\pi}W(u)+o_{\epsilon,u}(1).
$$

Suppose explicit form classes generate a verified subgroup $J$ of order $m$ and their genus characters span the quotient by squares. Then $h(D)/m$ is odd. The deterministic test $U_{D,Y}(B)<3m$ therefore certifies the whole class group. When the proposed generators are a full basis, the theorem guarantees success outside the exceptional set as soon as $W(u)<\pi\sqrt3/2$. Above that threshold the test fails on full bases outside the exceptional set. This threshold concerns this specific upper bound and index test. The elementary group frequency in the Cohen–Lenstra conjecture still requires an arithmetic count of the certified types.

For example, $u=3.84=96/25$ works. Only the signs through $B^{25/96}$ are needed in this asymptotic test. This is a discriminant exponent of $25/192$. The earlier result at $u=2$ has constant $(2\sqrt3/\pi)(1+\log2)$. For the fixed-slope sextic construction there are $\gg X^{1/3}$ distinct fields in the window. Taking $\epsilon<1/3$ gives density-one coverage even after restricting to that family. [Count of the squarefree values and distinct fields](FourLargeCubeDigits.md) · [Additional local restrictions in this family](SexticPeriodTerms.md)

## A uniform estimate on the nonexceptional fields

Write $\ell=\log X$ and $L_D=L(1,\chi_D)$. Choose a fixed $0<\delta<\min(1/8,\epsilon/12)$. Remove all characters of conductor at most $2X$ with a zero in $\operatorname{Re}s\ge1-\delta$, $|\operatorname{Im}s|\le4X$. Bombieri's zero-density theorem in the form quoted by Granville and Soundararajan bounds their number by $O((4X)^{6\delta}(\log X)^C)$. Each negative fundamental discriminant gives one primitive character. This costs $O_\epsilon(X^\epsilon)$ fields. No assumption about zeros on the critical line is required. [Granville and Soundararajan, proof of Proposition 2.2 and Lemma 2.1](https://arxiv.org/pdf/math/0206031#page=7)

Here are the uniform bounds used below. Take $y=\ell^{8/\delta}$ and $\eta=\delta/512$. On $1-2\eta\le\sigma\le2$ and $|t|\le 2X$, Lemma 2.1 approximates $\log L(\sigma+it,\chi_D)$ by its sum of $\Lambda(n)\chi_D(n)/(n^{\sigma+it}\log n)$ through $y$. Here $\Lambda$ is the von Mangoldt function. Its error is
$O_\delta(\ell(\log y)^2 y^{-\delta+2\eta})=o(1)$. The interval of heights in the lemma fits inside the stated zero-free rectangle, and $2X\le3d$. The sum has absolute value $O_\delta(y^{2\eta})$. Thus $|L(s,\chi_D)|\le\exp(O_\delta(\ell^{1/16}))$ there. At $\sigma=1,t=0$, the prime powers of exponent at least two contribute $O(1)$. Mertens' reciprocal prime sum bounds the negative prime contributions by $\log\log y+O(1)$. Consequently $L_D\gg_\delta1/\log\log X$. Cauchy's estimate on disks of radius at most $\eta/2$ also gives $|L'/L|\ll_\delta\ell^{1/16}$ on the smaller strip used in the next contour.

For $\exp(\ell^{1/6})\le x\le X^{3/4}$, Perron's formula gives, uniformly on these fields,

$$
\left|\sum_{n\le x}\chi_D(n)\right|+
\left|\sum_{n\le x}\Lambda(n)\chi_D(n)\right|\ll_\delta x^{1-\eta/2}.
\tag{1}
$$

Indeed, take a half-integer endpoint with the same integer part, height $X$, and starting line $1+1/\log x$. For both series the truncation error is $O(x\log^3 X/X)$ by summing reciprocal distances from the endpoint. Move the line to $1-\eta$. The horizontal integrals are $O_\delta(x\exp(O_\delta(\ell^{1/16}))/X)$ and the vertical bound is $O_\delta(x^{1-\eta}\exp(O_\delta(\ell^{1/16}))\log X)$. The lower endpoint of the $x$ range absorbs this last factor. There are no poles in the intervening rectangle. The same Perron argument for character sums appears in the proof of Lemma 4.5 of the cited paper. Here the zero-density exception supplies the strip. [Perron integral and truncation in the original paper](https://arxiv.org/pdf/math/0206031#page=20)

Write $P_D(z)$ for the true number of primitive ideals of norm at most $z$ and set $Z=\exp(\ell^{1/4})$. For $Z\le z\le C\sqrt X$, with $C$ fixed, one has

$$
P_D(z)/z=L_D/\zeta(2)+O_\delta(z^{-c_\delta}+X^{-1/4}\log X)
\tag{2}
$$

for some $c_\delta>0$. The coefficient of norm $n$ is $(\mu^2*\chi_D)(n)$, by the local factors at split, inert and ramified primes. For $m\le\sqrt z$, sum the squarefree counts at $z/m$. Replacing each by $z/(m\zeta(2))+O(\sqrt{z/m})$ costs $O(z^{3/4})$. For $m>\sqrt z$, sum first over the squarefree cofactor $a\le\sqrt z$. The inner character sum is the difference of the sums at $z/a$ and $\sqrt z$. Formula (1) bounds their combined contribution by $O_\delta(z^{1-\eta/4})$. To extend $\sum_{m\le\sqrt z}\chi_D(m)/m$ to $L_D$, use (1) by partial summation up to $X^{3/4}$. Pólya–Vinogradov gives $O(X^{-1/4}\log X)$ for the rest. In these applications $\sqrt z\ge\exp(\ell^{1/6})$ once $X$ is large. Also $P_D(z)/z\le 1+\log z$ for $z\ge1$, by domination by the ordinary divisor function.

## The primes whose signs are omitted

For $p>Y$ and every $j\ge1$ put $a(p^j)=1-\chi_D(p)$. Put $a(1)=1$, put $a(p^j)=0$ for $p\le Y$, and extend multiplicatively. Dividing the provisional local series $(1+x)/(1-x)$ by the true local series gives exactly $1+\sum_{j\ge1}a(p^j)x^j$. This holds for inert and ramified primes as well as split ones. Hence

$$
U_{D,Y}(B)/B=\sum_{m\le B}\frac{a(m)}m\frac{P_D(B/m)}{B/m}.
\tag{3}
$$

Each nonzero $a(m)$ has only primes above $Y$, with at most $u+o(1)$ factors counted with multiplicity. The total weight $\sum a(m)/m$ is bounded in terms of $u$ by the reciprocal prime sum on $(Y,B]$. The shell $B/Z<m\le B$ has weight $O_u((1+\log Z)/\log Y)$. To see this, list the prime factors in an order, fix all but the last and drop the ordering constraints. The last prime lies above $Y$ in an interval of endpoint ratio at most $Z$. Mertens' estimate gives the asserted bound on its reciprocal sum, also when the interval meets $Y$. Sum freely over the other finitely many coordinates. The elementary bound on $P_D(z)/z$ shows that this shell contributes $O_u((1+\log Z)^2/\log Y)=o(1/\log\log X)$ to (3). Use (2) off the shell. Removing the shell from the prospective main term changes its weight by $o(1)$. The lower bound for $L_D$ makes the resulting error $o(L_D)$.

For every fixed $1\le a<b\le u+1$, uniformly in interval endpoints there,

$$
\sum_{Y^a<p\le Y^b}\frac{1-\chi_D(p)}p=\log(b/a)+o_{\delta,u}(1)
$$

when the upper endpoint is at most $B$ (or a fixed multiple of $B$). Mertens' theorem supplies the unsigned sum. Remove higher powers from the second sum in (1), at a cost $O(\sqrt x\log^2 x)$. Partial summation then gives a vanishing signed sum uniformly above $Y$. For the integral below one can equivalently cap the measures at $B$, where $\log B/\log Y\to u$.

Tuples with repeated primes have total reciprocal weight $O_u(\sum_{p>Y}p^{-2})$. For $k$ distinct primes there are $k!$ orderings. In the coordinates $t_i=\log p_i/\log Y$, the product of these weighted prime measures tends to $\prod_i dt_i/t_i$ on the bounded box. Rectangle approximation suffices because the boundary $\sum_i t_i=u$ has measure zero. This gives $\sum_{m\le B}a(m)/m=W(u)+o(1)$. Combine (2) and (3) with Dirichlet's formula $h(D)=\sqrt d\,L_D/\pi$ and $\zeta(2)=\pi^2/6$ to obtain the theorem. [Class number formula in Soundararajan's work](https://hrj.episciences.org/157)

Differentiation of the simplex integrals gives $uW'(u)=W(u-1)$ for $u>1$. On their outer face write $u=\sum_i t_i$. By symmetry each term cancels one factor in the denominator and leaves the $(k-1)$-dimensional integral up to $u-1$. The initial condition and $W(u)\ge1+\log u$ give a unique threshold for $W(u)=\pi\sqrt3/2$. Integrating the delay equation on intervals of width $1/10000$ with outward integer rounding and monotonic endpoint bounds gives
$2.717372174560\le W(3.84)\le2.717531611441$ and
$2.722984746475\le W(3.85)\le2.723144748854$.
These bounds bracket $\pi\sqrt3/2$ strictly. [Reproducible rational enclosures](check_sextic_full_groups.py)

## Certificates for the odd-prime types in the original question

Fix an odd prime $p$. If $U<p|J|$ for a verified subgroup $J$, the index $h(D)/|J|$ is a positive integer smaller than $p$. Its prime factors all differ from $p$. Thus the $p$-Sylow group of $J$ is the full $p$-Sylow group of the field. This test for the $p$-part uses neither a genus calculation nor a prior class number.

For each field count a type $G$ exactly once if some verified $J$ passes this test and has $p$-part $G$. Every such field has the registered type. In the reverse direction a complete basis gives a witness whenever $U<ph(D)$. For exact prime counts and $W(u)<\pi p/(2\sqrt3)$, the witness count through $X$ therefore differs from the site's exact count by **at most $O_{\epsilon,u}(X^\epsilon)$ fields**, for every fixed $\epsilon>0$. The error bound holds simultaneously over target groups $G$. Sum the bounds over dyadic windows to get the cumulative count, and absorb the finitely many small exceptions. With $u=3.84$ the same set of discriminants works for all odd primes at once. A field with several successful witnesses is counted only once. Lean checks the two field-level implications against the registry's actual predicate and the error inequality for its actual finite set of radicands. The bound on the size of the exceptional set comes from the written proof above. The open problem is to count the fields admitting each prescribed witness type. [Formal count comparison](OddPrimeClassCertificates.lean) · [Site's exact theorem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture/agent.txt)

There is an explicit choice $u=19p/12-1$ for every odd prime. In particular, splitting data through $B^{12/(19p-12)}$ suffice outside the exceptional set. For the proof write $F(u)=W(u)/(u+1)$. On $[1,2]$ we have $W(u)=1+\log u$ and $F(u)<4/7$. Indeed the largest value of $1+\log u-4(u+1)/7$ is $\log(7/4)-4/7<0$, as follows already from the first four terms of the series for $\exp(4/7)$. For every integer $n\ge2$ and $n\le u\le n+1$ the delay equation gives

$$
F(u)=\frac{n+1}{u+1}F(n)+\frac1{u+1}\int_n^u F(t-1)\,dt.
$$

This is a weighted average of values on $[n-1,n]$. By induction $W(u)<4(u+1)/7$ for all $u\ge1$. At the stated choice it is smaller than $19p/21<\pi p/(2\sqrt3)$. For instance one may use $\pi>3.1415$ and $\sqrt3<1.733$ to verify the last inequality.

In fact the prime-dependent threshold $u_p$, defined by $W(u_p)=\pi p/(2\sqrt3)$, satisfies

$$
u_p=\frac{\pi e^\gamma}{2\sqrt3}p-1+o(1)
\qquad(p\longrightarrow\infty).
$$

Here $\gamma$ is Euler's constant. To see this, the ranges of $F$ on successive unit intervals are nested. The weight of the integral in the displayed average is at most $1/(n+2)$. Measuring deviations from $F(n)$ on each side shows that the diameter of the new range is at most $1/(n+2)$ times the previous diameter. Thus $F$ tends to a constant $c$ with factorially decreasing error. To identify $c$, integrate the simplex formula term by term with the weight $s e^{-su}$ for $s>0$. Positivity gives

$$
s\int_0^\infty e^{-su}W(u)\,du
=\exp\!\left(\int_s^\infty e^{-t}\frac{dt}{t}\right).
$$

The integral in the exponent is $-\log s-\gamma+o(1)$ as $s\downarrow0$, by integration by parts and $\int_0^\infty e^{-t}\log t\,dt=\Gamma'(1)=-\gamma$. Multiplying by $s$ and passing to the limit on the left gives $c$, by the substitution $v=su$ and the linear bound. Thus $c=e^{-\gamma}$. The interval estimate yields $W(u)=e^{-\gamma}(u+1)+o(1)$, which proves the threshold formula. This describes the limiting constant as $p$ grows. The field-count estimate above takes $p$ and $u$ fixed as $X$ grows.

In the complete 9,172-field window, the following counts use the actual integer upper bound and the group relations. The inequality $U<p|J|$ alone certifies each recorded $p$-part. All 9,172 pass at $p=11$ with signs only through 13, at $p=7$ through 50, and at $p=5$ through 500.

| Largest prime cutoff | Certified at $p=3$ | At $p=5$ | At $p=7$ | At $p=11$ |
|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 | 711 |
| 5 | 0 | 1 | 448 | 5,775 |
| 13 | 0 | 58 | 5,174 | 9,172 |
| 50 | 0 | 3,414 | 9,172 | 9,172 |
| 100 | 0 | 9,046 | 9,172 | 9,172 |
| 500 | 0 | 9,172 | 9,172 | 9,172 |
| 2,000 | 4,103 | 9,172 | 9,172 | 9,172 |
| 10,000 | 9,172 | 9,172 | 9,172 | 9,172 |

Run the published verifier with the option `--prime-cutoffs` to reproduce all 32 entries. The verified subgroup orders and the splitting bound are separate inputs. The last row also gives full class groups because each subgroup was separately verified to span the genera. [Verifier](check_sextic_full_groups.py) · [Full field data](SexticFullGroups.tsv)

## The integer bound used in the published table

For the finite computation take $b=16$ and assign a prime $p$ the integer weight $k=\lfloor b\log_2 p\rfloor$. The budget is $\lfloor b\log_2 B\rfloor$. Every norm at most $B$ fits because the sum of the rounded prime weights is at most the budget. Up to 100,000 the prime list is exact. Beyond that range use Dusart's bound $\pi(x)\le x/(\log x-1.1)$ for $x>60184$. For a nonempty high bucket with largest integer $x$, we have $x\ge2^{k/b}$. Substituting $\log2>6931/10000$ gives an integer upper bound for $\pi(x)$ at that bin edge. For example the first five positive terms of $2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)$ exceed $6931/10000$. Take the running maximum of the cumulative bounds. This permits each actual prime to be matched to a distinct provisional slot of no larger weight, in sorted order. Remove the known primes through 10,000 from both lists first and use their true signs. Their slots are exact. [Dusart, inequality (6.6)](https://arxiv.org/pdf/1002.0442#page=9)

With $s_k$ provisional split primes and $r_k$ ramified primes, the coefficient series is

$$F(T)=\prod_k\left(\frac{1+T^k}{1-T^k}\right)^{s_k}(1+T^k)^{r_k}.$$

Sum its coefficients through the budget. Writing $F=\sum f_nT^n$ and $TF'/F=\sum g_jT^j$ gives $nf_n=\sum_{j=1}^n g_jf_{n-j}$. The executable checks exact divisibility and bounds on every intermediate integer. An independent arbitrary-precision calculation directly multiplies binomial factors in seven control fields. This integer majorant is valid per field, including every field exceptional in the analytic theorem. Using fixed $b=16$ and provisional prime counts makes its finite value different from the exact $U_{D,Y}$ in that theorem. [C++ bound](rounded_ideal_bound.cpp) · [Independent checker](check_sextic_full_groups.py)

Syxtek (GitHub **Atlascassiel**), with Codex. Gauss supplies the reduction and genus theory. The analytic inputs include Dirichlet, Mertens, Pólya–Vinogradov and Bombieri. I used Granville and Soundararajan's explicit short-series lemma and Dusart's explicit prime estimate. [Finite census, attributions and remaining counting question](SexticFullGroups.md)
