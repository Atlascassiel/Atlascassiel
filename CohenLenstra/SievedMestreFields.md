# Many fields with five independent 3-classes and bounded ramification

I obtain at least $cX^{2/15}/\log X$ imaginary quadratic fields of absolute discriminant at most $X$ whose class groups have 3-rank at least five. I also obtain $c'X^{1/5}/\log X$ with 3-rank at least four. In both counts there is a fixed bound on the **number of rational primes that ramify in each field**. The prime 2 ramifies and the primes $13,37,43,67,103$ all split. The positive constants and the ramification bound are independent of $X$.

The construction starts from the five certified ideal classes at the parameter $10/1331$ on Mestre's curve, using the specialization of Levin, Yan and Wiljanen. I combine a sieve on numerators and denominators with the uniform rational-point theorem of Dimitrov, Gao and Habegger. The sieve supplies many parameters. The rational-point theorem bounds how many of those parameters can give the same field. The original Cohen–Lenstra conjecture asks for the limiting proportion for each full group. This argument supplies lower bounds for two families. [Starting certificates](FiveThreeClasses.md) · [Mestre construction in Levin, Yan and Wiljanen](https://arxiv.org/pdf/1910.12276) · [Kulkarni and Levin, Theorem 1.5](https://arxiv.org/pdf/2111.15582)

## Building the two parameter sets

Use $f(s)$ and the five polynomials $X_i,Y_i$ of the earlier proof, so $Y_i^2=X_i^3+f$. The curve $y^2=f(s)$ is smooth of genus four after projective completion. Let $F(A,B)=B^{10}f(A/B)/c_f$ be the primitive integral binary form, with $c_f$ the positive rational content. The coefficients of $F(s,1)$ modulo 103 in increasing order are

$$73,\ 8,\ 49,\ 29,\ 101,\ 73,\ 6,\ 59,\ 5,\ 35,\ 38.$$

This degree-ten polynomial is irreducible modulo 103. Hence it is irreducible over the rationals. [Mestre polynomial](check-mestre-descent.gp) · [Independent irreducibility and local counts](check-mestre-sieve.py)

Fix $k=1$ or $3$. Take

$$s=\frac{a}{1331e^k},\qquad (a,1331e)=1,\qquad e>0.$$

At the finitely many bad primes and the five certificate primes, impose the same neighborhoods of $10/1331$ as in the five-class proof. One can do this with fixed congruences $e\equiv1\bmod M$ and $a\equiv10\bmod M$. Choose $M$ divisible by sufficiently high powers of those primes, including 11. Enlarge its support to include the primes in the coefficient content, leading coefficient, polynomial discriminant and all primes up to 11. The two fixed congruences are still compatible. They prevent $a$ and $e$ from having a common prime divisor in the support of $M$, and $11\nmid a$. Choose fixed positive intervals for $e/L$ near 1 and $a/L^k$ near 10, narrow enough that $s$ lies in the real interval about $10/1331$ on which $f<0$ and the five functions are nonzero.

At each remaining prime $q$ where $s$ is integral, the coprimality of $f$ and $X_i$ modulo $q$ makes the ideal valuations of $\alpha_i=y-Y_i$ divisible by three. At a prime dividing the denominator outside $M$, the two possible valuations of $\alpha_i$ are $5v(s)$ and $4v(s)$. The choice is the same for all five indices at each prime ideal. For $k=3$ these valuations are multiples of three. For $k=1$ the ratios $\alpha_i/\alpha_5$, $1\le i\le4$, have valuation zero there. The local conditions at the fixed primes preserve the five character rows of the starting example. Their independence for the raw elements also proves independence for the four ratios, since a relation with exponents $(u_1,\ldots,u_4)$ gives the raw vector $(u_1,\ldots,u_4,-\sum u_i)$. Thus every primitive pair in the box gives the required 3-rank. [Ideal valuations](FourThreeClasses.md) · [Five residue rows](FiveThreeClasses.md)

## Removing small primes from the binary form

Write $V(a,e)=F(a,1331e^k)$. Its absolute value is a nonzero integer at most $C L^{10k}$. The two intervals with the fixed congruences have product of lengths in progression coordinates $W\asymp L^{k+1}$. For $q\nmid M$ write $\rho(q)$ for the number of roots of $F(s,1)$ modulo $q$. The number of pairs $(a,e)\bmod q$ with $V(a,e)=0$ is

$$R(q)=(q-1)\rho(q)+1.$$

For each nonzero $e$, scaling $a$ by $(1331e^k)^{-1}$ gives exactly the roots of $F(s,1)$. For $e=0$, the leading coefficient of $F$ is a unit, and only $a=0$ works. Put $g(q)=R(q)/q^2$ for $q\nmid M$ and omit primes dividing $M$ from the sieve. Then $0\le g(q)<1$ and $g(q)=\rho(q)/q+O(q^{-2})$. For example, modulo 17 the polynomial has two roots, giving 33 pairs. Direct enumeration agreed at 15 primes for both denominator powers. [Finite-field proof](ScaledRootCounts.lean) · [Independent enumeration](check-mestre-sieve.py)

For squarefree $d$ prime to $M$, the Chinese remainder theorem gives $R(d)=\prod_{q\mid d}R(q)\le 11^{\omega(d)}d$, where $\omega(d)$ counts its distinct prime factors. In each residue class modulo $d$ each interval count differs from its length divided by $d$ in progression coordinates by at most a constant. Multiplying the counts and summing the errors gives

$$\#\{(a,e):d\mid V(a,e)\}
 =Wg(d)+O_M\!\left(11^{\omega(d)}(L^k+L+d)\right),\qquad g(d)=R(d)/d^2.$$

The implied constant also depends on the fixed intervals. Summing the absolute errors for $d\le L^{1/2}$ costs $O(L^{k+1/2+o(1)})$, since $11^{\omega(d)}=d^{o(1)}$. Thus the available level of distribution is a fixed positive power of $L$.

The sieve has dimension one. In the fixed degree-ten root field, all but finitely many primes have $\rho(q)$ prime ideals of norm $q$. Primes of residue degree at least two give a convergent reciprocal sum. The number-field Mertens theorem gives $\sum_{q\le y}\rho(q)/q=\log\log y+C+O(1/\log y)$, and likewise the logarithmically weighted sum is $\log y+O(1)$. Hence $\prod_{q<z,\ q\nmid M}(1-g(q))\asymp1/\log z$. The lower-bound fundamental lemma of sieve theory, with level $L^{1/2}$ and $z=L^\delta$ for a sufficiently small fixed $\delta>0$, leaves $\gg W/\log L$ pairs. Its weights apply to the list indexed by parameter pairs, allowing repeated values of $|V|$. [Garcia and Lee, unconditional Mertens estimates](https://arxiv.org/abs/2007.10313) · [Fundamental lemma and its hypotheses](https://pub.math.leidenuniv.nl/~evertsejh/Fundamental%20Lemma.pdf)

If a surviving pair has a common prime divisor of $a$ and $e$, that prime exceeds or equals $z$, since it divides $V$. The number of such pairs is $O(L^{k+1}\sum_{n\ge z}n^{-2})=O(L^{k+1}/z)$. Indeed the possible common prime is at most a constant times $L$, and the counts of multiples in the two positive intervals are $O(L^k/q)$ and $O(L/q)$. Removing them preserves the lower bound. The remaining pairs give different rational values of $s$ in lowest terms.

Outside the fixed primes dividing $M$, each prime divisor of $V$ is at least $L^\delta$. Since $|V|\le C L^{10k}$, it has at most $10k/\delta+O(1)$ such divisors. The field has squareclass $c_f V$, since the denominator to the tenth power is a square. Its discriminant is therefore at most $C' L^{10k}$ in absolute value, with a bounded number of distinct prime divisors.

## Bounding repetitions of a field

For a fixed resulting squarefree integer $d<0$, every parameter giving $\mathbf Q(\sqrt d)$ is the $s$-coordinate of a rational point on $C_d: d z^2=f(s)$. Write $J_d$ for its Jacobian. We need a bound for $\#C_d(\mathbf Q)$ uniform over the squareclasses that survived the sieve.

Let $E=\mathbf Q(J_1[2])$, a fixed number field. All $J_d[2]$ are constant over $E$, since negation on the Jacobian acts trivially on its 2-torsion. The rank over $\mathbf Q$ is at most the rank over $E$. Over $E$ the Kummer map embeds $J_d(E)/2J_d(E)$ into eight copies of $E^\times/E^{\times2}$ because the Jacobian has dimension four. Away from the fixed bad places, the places above 2 and those dividing $d$, the twist has good reduction. The Kummer classes at these good places are unramified. Indeed, extend the point to the good abelian scheme over the local integers. Its preimage under multiplication by two is finite étale, as 2 is a unit. Thus every resulting squareclass has even valuation outside a set $T$ with $|T|\le C_E+[E:\mathbf Q]\omega(d)$. [Morgan, Selmer conditions for quadratic twists](https://msp.org/ant/2019/13-4/ant-v13-n4-p03-s.pdf)

The squareclasses of even valuation outside $T$ fit into an exact sequence with the $T$-units modulo squares as kernel and the 2-torsion of the $T$-ideal class group as quotient. The dimensions are at most $C_E+|T|$ and $\dim_{\mathbf F_2}\mathrm{Cl}(E)[2]$, respectively. Indeed the $T$-class group is a quotient of the fixed class group, and a quotient of a finite abelian group has no greater 2-rank. This proves $\operatorname{rank}J_d(\mathbf Q)\le C_1+C_2\omega(d)$. On the sieved set this is bounded by a constant.

Dimitrov, Gao and Habegger's uniform Mordell theorem bounds the number of rational points on a smooth projective genus-four curve over $\mathbf Q$ in terms of its Jacobian rank. It now bounds $\#C_d(\mathbf Q)$ by one constant independent of $L$ and $d$. Each field occurs among at most that many parameters. The $\gg L^{k+1}/\log L$ primitive pairs therefore give at least the same order of magnitude of **distinct fields**. Take $L$ a sufficiently small constant times $X^{1/(10k)}$. For $k=1$ this gives $X^{1/5}/\log X$. For $k=3$ it gives $X^{2/15}/\log X$. [Dimitrov, Gao and Habegger, Theorem 1.1](https://annals.math.princeton.edu/2021/194-1/p04)

Each rank-five field contributes at least $|\mathrm{GL}_5(\mathbf F_3)|$ surjections onto $C_3^5$. R2.H1 asks for a mean tending to one over all discriminants, a linear-scale estimate. This proof counts a subfamily. It gives no upper bound for the other fields' contributions. [Exact arithmetic step](OrdinaryQuotientProof.md)

Syxtek (GitHub **Atlascassiel**), working with Codex. The sieve and the rational-point argument are written proofs using the cited theorems. The computations check their polynomial inputs and local density formula.
