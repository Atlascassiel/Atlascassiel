# Two independent classes of every fixed odd order

Fix an odd integer $m\ge3$ and a finite set of rational primes $S$. I obtain constants $c,\eta>0$, depending on $m,S$, such that at least

$$c\,\frac{X^{1/m}}{(\log X)^{1-\eta}}$$

imaginary quadratic fields of absolute discriminant at most $X$ have a class-group quotient $C_m\times C_m$ and every prime in $S$ ramified. Here $C_m$ is cyclic of order $m$. With a **bounded number of ramified primes per field**, I obtain the lower bound $c_j X^{1/m}(\log\log X)^j/\log X$ for every fixed nonnegative integer $j$. The ramification bound may depend on $j$. No numerical value for $\eta$ is asserted.

Yamamoto established the existence of infinitely many such rank-two groups without these counting or ramification restrictions. Kulkarni and Levin give the general lower bound $X^{1/m}/(\log X)^2$. Stronger powers of $X$ are available for some small $m$. My argument chooses an irreducible polynomial defining the branch points of a hyperelliptic curve. That choice makes a sieve with a single logarithm possible. A weighted version of the sieve gives the saving $\eta$. [Kulkarni and Levin, Theorem 4.1, Corollary 1.4 and their discussion of prior results](https://arxiv.org/pdf/2111.15582) · [Gillibert and Levin's two-class construction](https://arxiv.org/pdf/1109.3723)

For the site's fixed odd prime $p$, take $m=p^a$. The result supplies fields with two independent factors reaching every prescribed level $a$. Each such field admits a surjection onto $C_{p^a}\times C_{p^b}$ for $0\le b\le a$. The conjecture still requires the limiting frequency of each exact group, or a linear asymptotic for the total number of surjections onto each target. [Exact arithmetic step](OrdinaryQuotientProof.md)

## One curve with two torsion classes

Choose a positive squarefree $k\equiv1\bmod8$ divisible by every odd prime in $S$ and every prime dividing $m$, with $k+4$ also squarefree. To see existence, require $k\equiv q\bmod q^2$ at each prescribed odd $q$. The two numbers are coprime. Away from these primes and 2, exclude the two classes $0,-4\bmod q^2$. The product of the permitted local proportions is positive. For $k\le Y$ in the fixed progression, the count excluded by primes $q>z$ is $O(Y\sum_{q>z}q^{-2}+\sqrt Y)$, by counting multiples up to $Y+4$. Sending $z$ to infinity proves the assertion.

Define $f(x)=x^{2m}-(k+2)x^m+1$ and let $C$ be the smooth projective curve $y^2=f(x)$. Its genus is $g=m-1$. Write $\Delta=k(k+4)$ and $\alpha=(k+2+\sqrt\Delta)/2$. The integer $\Delta$ is squarefree and congruent to 5 modulo 8. The two values of $x^m$ at a root of $f$ are $\alpha$ and $\alpha^{-1}$. The polynomial discriminant has absolute value $m^{2m}\Delta^m$, by taking the resultant with $m x^{m-1}(2x^m-k-2)$. The curve has good reduction away from $2m\Delta$ since the branch polynomial there has distinct roots and unit leading coefficient.

The polynomial $f$ is **irreducible over $\mathbf Q$**. In $K=\mathbf Q(\sqrt\Delta)$ the unit $\alpha$ has norm one. A norm-one unit $\beta>1$ satisfies $\beta-\beta^{-1}=v\sqrt\Delta$ for a positive integer $v$. Since $\alpha-\alpha^{-1}=\sqrt\Delta$, none is strictly between 1 and $\alpha$. Let $z=\alpha^{1/m}>1$. If its degree over $K$ were $e<m$, the constant of its monic minimal polynomial would have absolute value $z^e$, since all its conjugates are $z$ times roots of unity. This constant is real and belongs to $K$, so $z^e\in K$. Its $m$th power is $\alpha^e$. It is an algebraic unit of norm one because $m$ is odd. This contradicts $1<z^e<\alpha$. Finally $\alpha=z^m$ generates $K$, giving $[\mathbf Q(z):\mathbf Q]=2m$.

Let $P_\pm=(0,\pm1)$ and denote the points at infinity by $Q_\pm$, where $y/x^m$ tends to $\pm1$. The two functions $y-x^m\mp1$ have divisors $m(P_\pm-Q_-)$. Indeed their products with their hyperelliptic conjugates are nonzero constants times $x^m$. They have their unique zero at the indicated point and a pole of order $m$ at $Q_-$. At $Q_+$ they have finite nonzero limits since $y-x^m$ tends to $-(k+2)/2$.

To check independence, suppose $i(P_+-Q_-)+j(P_--Q_-)$ is principal with $0\le i,j<m$. If $i+j>m$, replace both coefficients by their complements modulo $m$ to get positive total less than $m$. A function with sole pole at $Q_-$ of order at most $m$ is $a+b(y-x^m)$ for constants $a,b$. To prove this, write an affine-regular function as $A(x)+B(x)y$. Its conjugate has poles of order at most $m$ at the infinities. Taking sum and difference gives $\deg A\le m$ and $B$ constant. Regularity at $Q_+$ forces $A=-Bx^m+a$. Every nonconstant such function has pole of order exactly $m$, and takes different values at $P_+$ and $P_-$. This excludes all positive totals below $m$. When $i+j=m$ both are positive, which would force both values to be zero. Thus the two divisor classes generate $C_m^2$. [Lean proof of the finite group argument](OddPairDivisors.lean)

## Specializing to imaginary quadratic fields

Use $t=a/b$ with $a,b$ positive and coprime. Keep their ratio in a small real interval around 1, where $f<0$. At odd $q\mid k$, take $t\equiv1\bmod q$. The identity $f(t)=(t^m-1)^2-kt^m$ gives valuation one. At odd $q\mid k+4$, take $t\equiv-1\bmod q$. Since $m$ is odd, $f(t)=(t^m+1)^2-(k+4)t^m$ gives valuation one there. Require $t\equiv1\bmod8$. Then $f(t)\equiv7\bmod8$ and 2 ramifies. These conditions can all be imposed on one pair of residue classes with $b$ a unit at these places.

Every possible bad prime of the curve ramifies in the resulting imaginary field. Its group of units with denominators allowed at the bad primes has rank exactly the number of those primes. The specialization theorem of Gillibert and Levin therefore gives class-group $m$-rank at least two, apart from a thin set of rational $t$. The finite abelian group structure theorem gives the corresponding quotient. The thin set contains $O(L)$ rational parameters of height at most a constant times $L$. Here height means the maximum of the absolute numerator and denominator in lowest terms. [Kulkarni and Levin, Lemma 3.2 and Theorem 4.1](https://arxiv.org/pdf/2111.15582)

## Counting distinct fields

Put $F(a,b)=b^{2m}f(a/b)$. Take a rectangle with both side lengths proportional to $L$ inside the specified real interval of ratios, with $a,b\asymp L$. Use the fixed congruences above. At any other small or exceptional prime to be omitted from the sieve, select $a=1,b=0$ modulo that prime. Write $W\asymp L^2$ for the area after the fixed congruences.

At an unexcluded prime $q$, let $r(q)$ be the number of roots of $f\bmod q$. The number of pairs modulo $q$ with $q\mid F(a,b)$ is $R(q)=1+(q-1)r(q)$. The extra pair is the origin. The root count equals the number of degree-one primes above $q$ in the number field of a root of $f$, outside a finite set. Since $f$ is irreducible, the number-field Mertens theorem gives $\sum_{q\le z}r(q)/q=\log\log z+O(1)$, with a convergent constant term after subtracting $\log\log z$. Put $g(q)=R(q)/q^2$. Then $\prod_{q<z}(1-g(q))\asymp1/\log z$ and the usual upper dimension-one bound holds on intervals of primes. [Garcia and Lee's number-field Mertens estimates](https://arxiv.org/abs/2007.10313)

The Chinese remainder theorem multiplies the residue counts over squarefree moduli $e$. One may choose at each prime either all the $R(q)$ zeros or just the origin. For either choice, the difference between the actual count and the product of local densities times $W$ is

$$O_{m,S}\big((2m+1)^{\omega(e)}(L+e)\big).$$

Indeed there are at most $(2m+1)^{\omega(e)}e$ specified pairs modulo $e$, and each pair contributes error $O(L/e+1)$ to its rectangle count. Here $\omega$ counts distinct prime factors. Summing for $e\le L^{1/2}$ costs $O(L^{3/2+o(1)})$. The lower-bound fundamental lemma of sieve theory therefore gives at least a fixed positive multiple of $W$ times the local survival product, minus this error, when sieving below $z=L^\delta$ for fixed sufficiently small $\delta>0$. The constants are uniform for these choices, since all local densities have the same dimension-one upper bound. [Fundamental lemma and hypotheses](https://pub.math.leidenuniv.nl/~evertsejh/Fundamental%20Lemma.pdf) · [Detailed rectangle count for the same sieve](SievedMestreFields.md)

First forbid every zero for $q<z$. The surviving pairs give $\gg L^2/\log L$ parameters. Remove nonprimitive pairs with a common prime $q\ge z$, costing $O(L^2\sum_{n\ge z}n^{-2})$. Distinct primitive pairs give different fractions. Remove the $O(L)$ thin exceptions. Each surviving field has bounded $\omega(d)$, where $d$ is the squarefree part of $F$. Indeed $|F|\ll L^{2m}$ and every prime divisor outside the fixed set is at least $z$.

For a fixed $d$, every parameter for this field gives a rational point of $d u^2=f(t)$. The Jacobian rank of this twist is $O_{m,S}(1+\omega(d))$. Over the fixed number field of the 2-torsion, the Kummer map embeds the group of rational points modulo doubling into $2g$ copies of squareclasses unramified away from $2$, the fixed bad primes and primes dividing $d$. The allowed squareclasses have dimension bounded by the unit rank, the number of these primes, and the fixed field's class-group 2-rank. Good reduction makes the Kummer class unramified outside them. The rational rank is bounded by the rank over that number field. Dimitrov, Gao and Habegger's Theorem 1.1 now bounds the number of rational points by $A^{1+\omega(d)}$ for some fixed $A>1$. Thus bounded $\omega(d)$ bounds repetitions independently of $L$. Since $|\operatorname{disc}\mathbf Q(\sqrt d)|\le4|F|\ll L^{2m}$, setting $L$ proportional to $X^{1/(2m)}$ proves the $j=0$ bound. [Kummer argument including the unit and class-group ranks](SievedMestreFields.md) · [Dimitrov, Gao and Habegger, Theorem 1.1](https://arxiv.org/pdf/2001.10276)

For fixed $j>0$, allow exactly $j$ additional prime divisors below $z$. Choose them distinct below $\min(z,L^{1/(10j)})$. At each of these primes require a nonzero root pair, of density $\tilde g(q)=(q-1)r(q)/q^2$. Forbid all zero pairs at every other prime below $z$. Different choices of the $j$ primes give disjoint sets of pairs. Their product $d_0$ is at most $L^{1/10}$. Apply the same lower-bound sieve at level $L^{1/3}$ to the other primes, with $\delta$ small enough. In all the remainder sums together the moduli are at most $L^{1/10+1/3}$. A modulus occurs at most its number of divisors times, so the summed error is $O(L^{1+1/10+1/3+o(1)})$. The main terms are at least a fixed multiple of $W/\log L$ times the sum of $\prod_{q\mid d_0}\tilde g(q)$ over the choices. This sum is asymptotic to $(\log\log L)^j/j!$, by the prime sum above and convergence of $\sum_q\tilde g(q)^2$. Common-prime removal and the thin exception have the same bounds as before. The number of prime factors has increased by at most $j$.

For the stronger field count without a ramification bound, give each parameter weight $\lambda^{\omega(|F|)}$ with $\lambda=1/A$. The total weight of all parameters giving one field is at most $A$, since $\omega(d)\le\omega(|F|)$. Independently at each unexcluded prime $q<z$, forbid all zero pairs with probability $1-\lambda$ and forbid only the origin with probability $\lambda$. The sum of the probabilities that individual pairs survive is exactly the sum of $\lambda^{\omega_{<z}(|F|)}$ over pairs primitive at these primes, counting only unexcluded primes in this last exponent. By the uniform lower-bound sieve just proved, the expected number surviving is at least a fixed multiple of

$$
W\prod_{q<z}\left(1-(1-\lambda)g(q)-\lambda/q^2\right)
\asymp \frac{L^2}{(\log L)^{1-\lambda}}
$$

up to the same $O(L^{3/2+o(1)})$ error. Products omit the fixed primes. The number of remaining prime divisors of $F$ is bounded at this cutoff. Inserting those weights therefore changes the lower bound by at most a constant factor. Removing nonprimitive pairs and thin exceptions costs $O(L^2/z+L)$. Dividing the resulting weight by $A$ and converting $L$ to $X$ gives the first claim with $\eta=\lambda$. This proof uses exponential dependence on rank in the uniform rational-point theorem. Merely knowing that each twist has finitely many points would not bound the repetitions.

I checked the finite averaging identity in Lean and independently enumerated complete residue boxes. For $m=5$ and primes 17 and 19, 82,944 primitive residue pairs met neither zero set, 19,584 met one, and 1,152 met both. Giving each hit weight $2/5$ yields exactly $2{,}274{,}048/25$ from the histogram and from the product of the two local means. [Exact enumeration](check-two-odd-sieve.py) · [Finite product identity](OddPairDivisors.lean)

## Exact ideal-class checks

For examples take coprime odd $a,b$ and put $U=a^m,V=b^m,F=U^2-(k+2)UV+V^2=d s^2$ with $d<0$ squarefree. For the examples below, $d\equiv3\bmod4$. Every prime dividing $k(k+4)$ ramifies, and none divides $ab$. The two elements $U\pm V+s\sqrt d$ have norms $(k+4)(ab)^m$ and $k(ab)^m$. At the split primes over $ab$ select the prime dividing each element, with multiplicity from $ab$. This gives ideals $I_\pm$ of norm $ab$. Their $m$th powers, times the product of the ramified primes above $k+4$ or $k$, are principal. Each such ramified product squares to a principal ideal. Since $m$ is odd, multiplying $I_\pm$ by that product gives explicit classes killed by $m$.

For $m=27$, $k=1$ and $a/b=117/113$, all 729 products are distinct. For $m=9$, $k=105$ and $a/b=253/193$, all 81 products are distinct, and $2,3,5,7,109$ ramify together. The script factors the discriminants with primality checks and works with reduced quadratic forms of the maximal order. It verifies 13 examples, including composite orders 15 and 21. The polynomial identities and finite relation argument have independent Lean proofs. [PARI certificates](check-two-odd-classes.gp) · [Lean proofs](OddPairDivisors.lean)

The complete census through absolute discriminant 400,000 contains 121,592 fields. I certified the group of every field whose class number could allow one of the listed quotients, 3,387 certificates in all.

| $m$ | Fields with quotient $C_m^2$ | First discriminant |
| ---: | ---: | ---: |
| 7 | 29 | $-63{,}499$ |
| 9 | 4 | $-134{,}059$ |
| 11 | 4 | $-65{,}591$ |
| 15 | 1 | $-119{,}191$ |
| 21, 25, 27 | 0 each | None through this bound |

Syxtek (GitHub **Atlascassiel**), working with Codex. The field counts above are written arguments using the published specialization, sieve, and uniform rational-point theorems. The 13 examples and the census are finite arithmetic certificates. The exact Cohen–Lenstra law remains open.
