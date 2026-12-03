# Counting the odd level 11 theta coefficients

Among prime discriminants $D=-q$ with 5 and 11 inert, the signed level 11 theta coefficient $m(q)$ is odd for a limiting fraction **two thirds**. Every such twist has analytic rank zero. The single elliptic descent can therefore distinguish $C_{25}$ and $C_5^2$ on this family whenever the class number has 5-adic valuation two. Determining how often it does so requires additional 5-primary information. [The descent criterion and prime examples](QuinticGrossTheta.md)

There is also an asymptotic count for composite discriminants. Let $g(T)=T^3-T^2+T+1$ and let $\mathcal P$ be the set of primes $q\nmid110$ for which $g$ is irreducible modulo $q$. For squarefree $n\equiv3\bmod4$ coprime to 110, $m(n)$ is odd exactly when **every** prime dividing $n$ belongs to $\mathcal P$. Write $D=-n$. With the further condition that 5 be inert, the number of these fields up to $X$ satisfies
$$
\#\{n\le X\}\ \sim\ \frac C4\,\frac{X}{(\log X)^{2/3}},
\qquad C=\frac1{\Gamma(1/3)}
\lim_{s\downarrow1}(s-1)^{1/3}\prod_{q\in\mathcal P}(1+q^{-s})>0 .
$$
These formulas count the odd coefficients. Coefficients that are even and nonzero give additional rank-zero twists. Ono identified the density-one-third prime set using the parity of $\#X_0(11)(\mathbf F_q)$. Zhai proved nonvanishing and 2-adic information for twists supported on primes inert in this same cubic field. Here we identify the exact odd Gross coefficients, impose the local 5-condition, and count the resulting family used in the 5-class test. [Ono, *Twists of elliptic curves*](https://uva.theopenscholar.com/files/ken-ono/files/022.pdf) · [Zhai, Theorem 1.1 and the conductor 11 example](https://intlpress.com/site/pub/files/_fulltext/journals/ajm/2016/0020/0003/AJM-2016-0020-0003-a004.pdf#page=2)

## A binary form gives the parity

Use Gross's two representation counts $a(n),b(n)$ and write $m(n)=b(n)-a(n)$. For every fundamental $-n$ with $n>11$,
$$
m(n)\equiv\tfrac12\,\#\{(u,v)\in\mathbf Z^2: 3u^2-2uv+15v^2=n\}\pmod2 .
$$
In the first ternary form, independent changes of signs make the number of representations with at least two nonzero coordinates divisible by four. An axis contributes only at $4t^2,44t^2$ or $11t^2$. None is a fundamental absolute discriminant greater than 11. For the second form, reversal of $(x,y)$ and reversal of $z$ give four-element orbits whenever $z\ne0$ and $(x,y)\ne(0,0)$. Its remaining $z$-axis gives $44t^2$. On the plane $z=0$, write $y=2v$ and $x=3u-v$. The congruences in Gross's lattice permit exactly these substitutions. Dividing the norm by three gives the displayed binary form. [Gross, §13](https://wstein.org/papers/bib/Gross-Heights_and_the_Special_Values_of_L-series.pdf#page=67) · [Lean norm identity](QuinticGrossTheta.lean)

Put $K_0=\mathbf Q(\sqrt{-11})$. The form $Q=(3,-2,15)$ has discriminant $-176$ and determines a proper invertible ideal class of the order $\mathcal O=\mathbf Z+4\mathcal O_{K_0}$. The ring class group has order six. Indeed $h(-11)=1$, 2 is inert, and the conductor-four class number formula gives $4(1+1/2)=6$. Its order-six group is $C_2\times C_3$. The reduced inverse form $(3,2,15)$ is distinct from $Q$, and $Q$ represents 3. For ideals of odd norm the sign $(-1/N\mathfrak a)$ gives the $C_2$ coordinate. It is well defined because an odd principal norm in $\mathbf Z[2\sqrt{-11}]$ is $1\bmod4$, including after clearing an odd denominator at two. Thus $Q$ has nontrivial coordinates in both factors. [Cox, ring class fields and prime representation](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=201)

For squarefree $n$ coprime to 22, half the binary representation count is the number of ideals of norm $n$ in the corresponding class or its inverse, with one orientation fixed. The two orientations give equal counts. The factor two removed here is the number of units. An inert prime divisor prevents any such ideal. Each split prime gives a choice between inverse classes. In the group ring over $\mathbf F_2$ an inverse pair with trivial $C_3$ coordinate cancels. Every other pair contributes $u+u^2$ times its common $C_2$ coordinate, where $u$ generates $C_3$. Since $(u+u^2)^2=u+u^2$, the product has coefficient one at $[Q]$ exactly when every prime contributes a nontrivial pair and the total $C_2$ sign is negative. The latter is exactly $n\equiv3\bmod4$. [Lean idempotence proof](QuinticGrossTheta.lean)

## The prime test and its density

The splitting field of $g$ has group $S_3$ and quadratic subfield $K_0$. The polynomial is irreducible by the rational root test and has discriminant $-44$. Its cubic field has discriminant $-44$ as well. At two the shift $g(T+1)=T^3+2T^2+2T+2$ is Eisenstein. At 11 the discriminant exponent is one, giving transposition inertia. Thus the cyclic cubic extension of $K_0$ in the splitting field is unramified at 11 and tamely ramified at its single prime above two. Its conductor divides $(2)$. The ray class group at $(2)$ has order three from $\mathbf F_4^\times$, since $h(-11)=1$ and both units reduce to one. It agrees with the conductor-two ring class group. The natural map from the conductor-four class group onto this group of order three reads the $C_3$ coordinate above. A good rational prime gives a nontrivial pair precisely when its Frobenius is a three-cycle, equivalently when $g$ is irreducible modulo that prime. A three-cycle fixes $K_0$, so every such prime is a square modulo 11. Consequently 11 is inert in $\mathbf Q(\sqrt{-n})$ for every counted $n$.

The three-cycles occupy two of the six elements of $S_3$. The splitting field is disjoint from $\mathbf Q(i,\sqrt5)$ because its only quadratic subfield is $K_0$. By Chebotarev, the two signs modulo four and five are independent on these primes. Restricting to $q\equiv3\bmod4$ and $(q/5)=-1$ gives density $1/12$ among all primes. All eligible prime discriminants have density $1/8$ among all primes by the three independent quadratic characters at 4, 5 and 11. Their ratio is $2/3$.

For squarefree products, take the multiplicative indicator of support on $\mathcal P$, with prime powers of exponent at least two assigned zero. Its value at a prime depends only on that prime's Frobenius and has mean $1/3$. The mean-value theorem for such multiplicative functions gives $C X/(\log X)^{2/3}$ with $C>0$. Partial summation of its Euler product gives the normalization displayed above. Twisting by any of the three nontrivial products of the signs modulo four and five gives prime mean zero by disjointness and a sum $O(X/\log X)$. Character orthogonality contributes the factor $1/4$. Thus the odd-coefficient family has density zero among all imaginary quadratic fields even though it has positive relative density among the eligible prime discriminants. [Loughran and Matthiesen, Lemma 2.8](https://ems.press/content/serial-article-files/48228#page=12)

## All even discriminants and the ramified prime 11

There is a formula for the entire local family with 5 inert and 11 nonsplit. For $|D|>11$ write $D$ as the fundamental discriminant of $\mathbf Q(\sqrt{-s})$ with $s$ positive and squarefree. If $s$ is even, $m(|D|)$ is even. If $s$ is odd, remove a factor 11 if present and write the result as $t$. Then $m(|D|)$ is odd if and only if all primes dividing $t$ lie in $\mathcal P$. In particular, the count of **all** odd coefficients on this local family is asymptotic to
$$
\frac{15C}{44}\,\frac{X}{(\log X)^{2/3}} .
$$
The constant $C$ is the same Euler-product constant as above.

Indeed, when $D=-4s$, an integer solution of $Q(u,v)=4s$ has $u,v$ of the same parity. Substituting $u=2j+v$ is a bijection to $3j^2+2jv+4v^2=s$. If $s\equiv2\bmod4$, then $j$ must be even, which makes the left side divisible by four. If $s$ is odd, the new form has discriminant $-44$ and represents one of the two nontrivial classes in the conductor-two ring class group $C_3$. Its inverse is the distinct reduced form $(3,-2,4)$. The same idempotent argument proves the prime-factor test. For a squarefree factor 11 in either conductor, the ramified prime contributes exactly one ideal. Its square is principal, so its $C_3$ component is trivial. The norm sign already handles its $C_2$ component at conductor four.

To get the constant, put $s=11^e t$ for $e=0,1$. The local sign at five means $(t/5)=-1$ since $(11/5)=1$. For each of the two signs of $t\bmod4$, the supported $t$ through $Y$ have the same main term $(C/4)Y/(\log Y)^{2/3}$. When $e=0$, the two height cutoffs for $t$ are $X$ and $X/4$. When $e=1$, they are $X/11$ and $X/44$ in the reversed sign order. Their four contributions give $15C/44$. Among the 6,864 locally eligible fields with $11<|D|\le100000$, there were 1,437 odd coefficients for odd $D$ with 11 inert, 391 for $v_2(D)=2$ with 11 inert, 150 for odd $D$ with 11 ramified, and 43 for $v_2(D)=2$ with 11 ramified. Both groups with $v_2(D)=3$ gave zero odd coefficients. [Exact census by local type](check-quintic-gross-theta.gp)

## Unbounded class-group orders inside the counted family

For each fixed $k\ge1$, at least a constant times $X^{1/2+1/(2\cdot5^k)}/(\log X)^2$ fields through $X$ have an **odd, nonzero** coefficient, both 5 and 11 inert, and a class of order $5^k$. To prove this, fix the factor $M=97$. It is $1\bmod24$, nonsquare modulo five, and $g$ is irreducible modulo 97. In Balog and Ono's Theorem 1 take the Galois compositum of the splitting field of $g$ with $\mathbf Q(\zeta_{20})$. These extensions are disjoint because $-11$ is the discriminant of the only quadratic subfield of the splitting field. Choose a three-cycle on the cubic roots and the identity on $\mathbf Q(\zeta_{20})$. The primes in this conjugacy class are in $\mathcal P$ and are $1\bmod20$. The extension ramifies only at 2, 5 and 11, so the coprimality condition on 97 holds at every $\ell=5^k$.

The end of their proof constructs distinct squarefree $s=97q_1\cdots q_{2\ell}$ with a class of order $\ell$ and the stated lower bound. Each $D=-4s$ is fundamental, has 5 and 11 inert, and has odd $m(|D|)$ by the conductor-two calculation. Hence $m$ is an odd multiple of five, the twist has analytic rank zero, and its unramified class-group lift reaches level $5^k$. The estimate controls an element's order. It leaves the number of independent 5-classes open. [Balog and Ono, Theorem 1 and the end of §6, using Soundararajan's ideal-class criterion](https://uva.theopenscholar.com/files/ken-ono/files/077.pdf#page=24) · [Meaning of the unramified lift](QuinticLiftFiltration.md)

Three explicit examples show that even the **entire** 5-primary Tate–Shafarevich group can stay fixed while those lift depths change. Each has $s=97pq$, where $p,q$ both satisfy the preceding prime conditions. These examples verify the local and group properties directly. The lower bound uses the distinct-prime products in Balog and Ono's proof.

| $D$ | $(p,q)$ | $h$ | $(a,b)$ | $m$ | 5-class group | $\Sha[5^\infty]$ |
|---:|---:|---:|---:|---:|---|---|
| $-36588788$ | $(181,521)$ | 2,440 | $(2914,2949)$ | 35 | $C_5$ | $C_5^2$ |
| $-442506628$ | $(181,6301)$ | 3,200 | $(3782,3927)$ | 145 | $C_{25}$ | $C_5^2$ |
| $-338794228$ | $(661,1321)$ | 4,000 | $(4782,4827)$ | 45 | $C_{125}$ | $C_5^2$ |

To check these large coefficients, slice the ternary lattices at each fixed $z$. For the first form the remaining equation is the principal norm form of discriminant $-11$, whose representation count also follows from its divisor sum. For the second form put $x=3u+y$. At odd $z$, representations of $4s-11z^2$ by $3u^2+2uy+4y^2$ automatically have $y$ odd. At even $z$, $y$ and $u$ must both be even. The binary target is then $(4s-11z^2)/4$. Sum the binary representation counts including imprimitive pairs up to simultaneous sign, with multiplicity two for $z>0$. All three class groups were certified, the two independent counts of principal norms agree, and each pair satisfies the exact class-number identity. As $v_5(m)=1$, the rank-zero formula proves $\#\Sha[5^\infty]=25$. The pairing gives the indicated group. All three twists therefore have the same abstract $5^k$-Selmer groups and transition maps at every level. Their 5-class groups have three different exponents. [Reproduce the three witnesses](check-quintic-gross-theta.gp) · [5-primary order formula](QuinticGrossTheta.md)

The same $97pq$ family contains the exact target group as well. Take $(p,q)=(881,19661)$ and $D=-6720680308$. The class number is 21,800, the full class group has invariant factors $(1090,10,2)$ and $(a,b)=(26070,26295)$. Thus $m=225$, $\nu=2$ and $\Sha[5^\infty]=C_5^4$. Put $\omega=\sqrt{-1680170077}$. The two ideals
$$
I=(40126,161+\omega),\qquad J=(38773,13766+\omega)
$$
have principal fifth powers generated by $208019555708+6013116\omega$ and $-98334561385-6811722\omega$ respectively. Their class coordinates are $(218,0,0)$ and $(0,2,0)$ in the certified basis. As a separate check, the reduced binary quadratic forms of the 25 products $I^iJ^j$ for $0\le i,j<5$ are all distinct. This proves independence by direct form composition. Since $25\parallel21800$, these classes exhaust the 5-primary group. This field establishes occurrence of $C_5^2$ inside the fixed-factor construction. Its prevalence there remains open. [Check both ideals and all 25 products](check-quintic-gross-theta.gp)

## What any fixed power of two can detect

On the same local family, **every fixed power of two divides the theta coefficient for a proportion tending to one**. This includes coefficients equal to zero. Thus a nonzero residue modulo a fixed power of two certifies nonvanishing on only a zero-density set. The following bound measures how much precision the test needs.

For a negative fundamental discriminant $D$ with 5 inert and 11 nonsplit, put $\delta=1$ if 11 ramifies and $\delta=0$ otherwise. Let $k(D)$ count the distinct primes $q\mid D$, $q\nmid 110$, at which the trace $a_q=q+1-\#X_0(11)(\mathbf F_q)$ is even. Then
$$
2^{k(D)}\mid 2^{1+\delta}m(|D|)^2 .
$$
For instance, $44863=7\cdot13\cdot17\cdot29$. All four traces are even. At $D=-44863$ the coefficient is $-4$ and the right-hand side is 32. Among the 137,204 eligible discriminants with $11<|D|\le2,000,000$, the numbers detected by a nonzero residue modulo $2,4,8,16$ are 34,132, 81,026, 108,716 and 122,174. These finite counts converge slowly enough that the asymptotic argument matters. [Independent integer enumeration, with the --two-adic option](search-quintic-gross-theta.mjs)

**Integral modular symbols.** For the weight-two form of $E=X_0(11)$ choose the minus modular symbol $\Phi$ whose values on the three Manin generators in PARI's ordered basis are $(0,1,-1)$. The generators represent rational paths between cusps. Integer linear combinations represent every path, so $\Phi$ is integral. This normalization is twice PARI's $\mathrm{msfromell}(E,-1)$, with the sign chosen below. Write $F(x)=\Phi\{\infty,x\}$ and, for any quadratic character $\chi$ of conductor dividing $M$, define
$$
T_M(\chi)=\sum_{a\bmod M,\ (a,M)=1}\chi(a)F(a/M).
$$
For $q\nmid 11M$ prime, inflate $\chi$ to modulus $Mq$. The Hecke relation gives
$$
T_{Mq}(\chi)=\bigl(a_q-\chi(q)-\chi(q)^{-1}\bigr)T_M(\chi).
$$
Indeed, sum the terms $F((x+j)/q)$, $0\le j<q$, in the weight-two Hecke operator. The term $F(qx)$ in that operator contributes $\chi(q)^{-1}T_M(\chi)$ after changing variables. Removing lifts with numerator divisible by $q$ costs a further $\chi(q)T_M(\chi)$. For even $a_q$ the remaining factor is even. [Zhai, §2, modular symbols and Hecke distribution relations](https://arxiv.org/pdf/1409.0231#page=6) · [PARI's modular-symbol conventions](https://pari.math.u-bordeaux.fr/dochtml/html/Modular_symbols.html#msfromell)

Let $S$ be any set of $k$ even-trace primes and let $\psi$ be any quadratic character of modulus $M$ coprime to their product. For $U\subseteq S$ write $\chi_U=\psi\prod_{q\in U}(\frac{\cdot}{q})$ and $M_U=M\prod_{q\in U}q$. Then $2^k\mid T_{M_S}(\chi_S)$. Prove this by induction on $k$, starting with integrality. Sum $T_{M_S}(\chi_U)$ over all $U$. At each invertible residue the weight is $\psi(a)\prod_{q\in S}(1+(\frac a q))$, a multiple of $2^k$. For each proper $U$, the induction hypothesis gives $2^{|U|}\mid T_{M_U}(\chi_U)$. Inflating to $M_S$ adds one even Hecke factor at each missing prime. Subtraction from the full sum gives the claim for $S$. The same minus symbol works when some characters are even, since their weighted sums vanish by reflection.

Factor the primitive quadratic character of $D$ at the odd primes counted by $k(D)$, leaving the dyadic and ramified-eleven factors in $\psi$. The primitive modular-symbol formula evaluates the central value of its twist times the quadratic Gauss sum. All the negative primitive characters here have the same Gauss-sum phase. Gross's level-eleven formula and the calibration $T_3(\chi_{-3})=2$, $m(3)=1$, give
$$
T_{|D|}(\chi_D)=2^{1+\delta}m(|D|)^2 .
$$
The extra factor two at ramified 11 is Gross's local factor. The computation checks this identity independently at all 137 eligible discriminants up to 2,000, including zeros and ramified cases. It also checks 111 Hecke relations for primitive and imprimitive characters of both parities. [Gross, §13](https://wstein.org/papers/bib/Gross-Heights_and_the_Special_Values_of_L-series.pdf#page=67) · [Exact modular-symbol checks](check-quintic-gross-theta.gp)

**Counting at fixed precision.** Let $N_j(X)$ count eligible $D$ for which $m(|D|)$ is nonzero modulo $2^{j+1}$. For every fixed $j\ge0$ and all sufficiently large $X$,
$$
\frac{X}{(\log X)^{2/3}}\ll N_j(X)
\ll_j \frac{X(1+\log\log X)^{2j+2}}{(\log X)^{2/3}} .
$$
The lower bound counts just the odd coefficients. For the upper bound, any such discriminant has $k(D)\le 2j+2$. A squarefree integer with no even-trace prime factor has counting function $\ll X/(\log X)^{2/3}$ by the earlier Frobenian estimate. The primes $2,5,11$ affect only the constant. Let $A_i(X)$ count squarefree integers with at most $i$ even-trace prime factors. To pass from $i-1$ to $i$, remove one such prime $q$ whenever one occurs. For $q\le\sqrt X$, sum the inductive bound for $A_{i-1}(X/q)$ and use $\sum_{q\le\sqrt X}1/q\ll1+\log\log X$. For $q>\sqrt X$ write the integer as $qb$. The number of eligible $q$ is $\ll X/(b\log X)$. Partial summation over eligible $b\le\sqrt X$ bounds $\sum 1/b$ by a constant times $(\log X)^{1/3}(1+\log\log X)^{i-1}$. This proves the displayed upper bound by induction. Passing from squarefree radicands to fundamental discriminants changes the size by a factor at most four. In particular $\log(X/N_j(X))/\log\log X\to 2/3$ for every fixed precision.

There is also a lower bound for a typical field. For any $\epsilon>0$, outside $o(X)$ eligible discriminants with $|D|\le X$, either $m=0$ or
$$
v_2(|m|)\ \ge\ (1/3-\epsilon)\log\log X .
$$
The even-trace primes have Chebotarev density $2/3$, the identity and three transpositions in $S_3$. For integers up to $X$, count just their even-trace prime divisors up to $X^{1/4}$. The mean is $(2/3+o(1))\log\log X$ by partial summation. Its variance is $O(1+\log\log X)$: the single-prime terms contribute at most the mean, and the total floor errors for pairs are $O(X^{1/2}/X)$ after division by the sample size (the errors from products of the means are bounded as well). Chebyshev's inequality gives the lower bound for $k(D)$ outside $o(X)$ integers, hence also on the eligible fundamental discriminants. Apply the divisibility inequality and divide the exponent by two. This explains why increasing the modulus by a fixed number of bits cannot settle the unrestricted nonvanishing count or the class-group frequency.

## A separate test for the zero coefficients

The cubic field above is also generated by a nonzero two-torsion coordinate on $X_0(11)$. If $t=2x(P)$, its polynomial is $t^3-2t^2-40t-158$. For a root $\alpha$ of $g$ one can take $t=3\alpha^2-7\alpha+4$. Let $k=\mathbf Q(\alpha)$ and $L=k(i)$. The cubic Minkowski bound $8\sqrt{44}/(9\pi)<2$ gives $h(k)=1$. The single dyadic prime in $k$ has ramification index three. It has index six in $L/\mathbf Q$, since the two local ramification indices three and two are coprime. Only this prime and the unique real place of $k$ ramify in $L/k$. The ambiguous class number formula gives the fixed ideal-class group order $2/[\mathcal O_k^\times:\mathcal O_k^\times\cap N_{L/k}L^\times]=1$ because $-1$ is excluded at the real place. A nontrivial finite 2-group under an involution has a nonidentity fixed element. Hence $h(L)$ is odd.

Burungale and Tian's Proposition A.1(2) therefore verifies their condition (RF) for $X_0(11)$ and all its quadratic twists, which have identical two-torsion representations. Their Theorem 3.4 gives a uniform bound on the powers of two in the denominators of the interpolation elements for each fixed curve's admissible families. Their nonvanishing family construction in Theorem 4.10 covers the abelian two-division cases. Our cubic has nonabelian splitting field $S_3$. Removing all zero theta coefficients up to a density-zero error by that method still requires the simultaneous twist construction in this case. The count proved above uses the odd coefficients directly. [Burungale and Tian, Theorems 3.4 and 4.10 and Appendix A](https://arxiv.org/html/2611.11566v1) · [Zhai's two-division field](https://intlpress.com/site/pub/files/_fulltext/journals/ajm/2016/0020/0003/AJM-2016-0020-0003-a004.pdf#page=3)

The arithmetic check compared the binary and ternary parities at all 30,387 negative fundamental discriminants with $11<|D|\le100000$. It compared the prime-factor rule at all 15,481 odd fundamental discriminants in that range coprime to 110 and independently checked the elliptic Frobenius trace at 9,589 good odd primes other than 5. Of 3,854 locally eligible odd fields, 1,437 have an odd coefficient. The corresponding prime counts are 813 of 1,209. The cubic and sextic class numbers both certified as one, with field discriminants $-44,-30976$. [Reproduce all checks](check-quintic-gross-theta.gp)

Syxtek (GitHub account Atlascassiel) derived and checked the parity test and counts in the scope of the registered Cohen–Lenstra problem. The asymptotic counts fields where the elliptic test is available. The joint distribution of the 5-class number and elliptic descent image, including on the remaining discriminants, is still needed for the conjecture. [Original problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Submission and contributor receipts](Resume.md)
