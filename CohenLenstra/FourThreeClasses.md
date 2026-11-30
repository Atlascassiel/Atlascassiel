# A family with four independent 3-classes

I obtained the following unconditional lower bound. For every sufficiently large $X$, at least

$$c\,\frac{X^{1/5}}{(\log X)^2}$$

distinct imaginary quadratic fields $K$ of absolute discriminant at most $X$ have a quotient $C_3^4$ of their class group. In this family 2 ramifies and $97,103,109,127$ all split. These four split primes certify independence. Here $c>0$ is a fixed constant. The construction uses Mestre's genus-one family at the parameter chosen by Aaron Levin, Shengkuan Yan and Luke Wiljanen. My contribution is the descent to a degree-ten polynomial, the four simultaneous ideal classes, and their residue certificates. [Source construction, §§5 and 7](https://arxiv.org/pdf/1910.12276) · [Reproducible PARI calculation](check-mestre-descent.gp)

The number of **all** imaginary quadratic fields grows linearly with $X$. The bound above therefore leaves open both the limiting frequency in the original conjecture and the predicted mean number of surjections onto $C_3^4$. Kulkarni and Levin's Theorem 1.5 gives the same lower-bound exponent $1/5$ for rank at least three and exponent $1/15$ for rank at least five. [Kulkarni and Levin, Theorem 1.5](https://arxiv.org/pdf/2111.15582)

## Four ideals from one value of a polynomial

The input parameter $s$ is rational. Take Mestre's six points from §5 of Levin, Yan and Wiljanen with $u=-9/5$, keeping $s$ itself as the variable. The authors use a cubic base change in their rank-five construction. Our curve has equation $y^2=f(s)$, where $f$ has degree ten. The following short recipe specifies it exactly, including its scale. Use the six linear polynomials $v_i(s)$ in the script. Set $P(z)=\prod_{i=1}^6(z-v_i)$, set $g(z)=z^2+[z^4]P/3$ and put $r(z)=g(z)^3-P(z)$. This is a monic cubic. Our polynomial is $f=16\operatorname{disc}_z(r)$. It is squarefree, its leading coefficient is a rational square $c_0^2$, and $f(0)<0$ with $v_2(f(0))=-9$.

For each $i$, the point $(v_i,g(v_i))$ lies on $V^3=r(z)$. Write $r(z)=U^3+AU+B$ by shifting $U=z+[z^2]r/3$. For this point set

$$k=V-U,\quad L=6B/A,\quad T=6kU+3k^2-A,\quad h=(T+A+Lk)/k^2.$$

Then $X_i=2A(h-1)$ and $Y_i=2A((h^2+3)k-Lh)$ satisfy $Y_i^2=X_i^3+f$. This follows by substituting $V=U+k$ and completing the square twice. For these inputs $X_i,Y_i$ are polynomials of degrees three and five. Change the sign of $Y_i$ where necessary so that its leading coefficient is $c_0>0$ for all $i$. PARI verifies all six identities, the degrees, the signs and $\gcd(f,X_i)=1$ by exact rational polynomial arithmetic.

Choose $s$ with $f(s)<0$. Put $K=\mathbf Q(\sqrt{f(s)})$ and take one of the two square roots $y$. Exclude the finitely many zeros of the functions used below. For $i=1,\ldots,5$, put $\alpha_i=y-Y_i(s)$. Its norm to $\mathbf Q$ is

$$ (y-Y_i)(-y-Y_i)=Y_i^2-f=X_i^3. $$

We use the four ratios $\beta_i=\alpha_i/\alpha_5$, $i=1,2,3,4$. Their valuations cancel at the two points over infinity. This cancellation permits two independent numerator and denominator parameters in the count.

## Why the four principal ideals are cubes

Here $v$ denotes an additive prime-ideal valuation. At a good odd rational prime $q$ where $s$ is integral, $f,X_i,Y_i$ are integral and $f$ and $X_i$ have no common zero modulo $q$. If both $y-Y_i$ and $y+Y_i$ had positive valuation, their sum and difference would give $y=Y_i=0$ in the residue field. Then $f=X_i=0$ there, a contradiction. Their product is $-X_i^3$, so both valuations are divisible by three.

If $q$ is good and $v(s)<0$, then $v(y)=5v(s)$ and $v(X_i)=3v(s)$. The residue of $y/(c_0s^5)$ is either $+1$ or $-1$. In the second case $v(y-Y_i)=5v(s)$ for every $i$. In the first case $v(y+Y_i)=5v(s)$ for every $i$ and the product identity gives $v(y-Y_i)=4v(s)$. In either case $v(\beta_i)=0$. The finite set of primes excluded here consists of 2, the primes in coefficient denominators, the primes dividing a required leading coefficient, and those dividing a resultant $\operatorname{Res}(f,X_i)$.

For each excluded odd $q$ we can choose a nonempty $q$-adic interval of $s$ on which $3\mid v_q f(s)$. Take $s$ close to $q^{-k}$ for $k$ large with $10k\equiv v_q(c_0^2)\pmod3$. The leading term of $f$ then has strictly smaller valuation than every other term. At a prime of $K$ above $q$, $v(y)$ is divisible by three. If $v(Y_i)<v(y)$ then $2v(Y_i)=3v(X_i)$, so $v(Y_i)$ is divisible by three as well. Since 2 is a unit, the minimum of $v(y-Y_i)$ and $v(y+Y_i)$ is $\min(v(y),v(Y_i))$. Their sum is $3v(X_i)$. Thus both are divisible by three in every case.

At 2, choose $s$ sufficiently close to zero in $\mathbf Q_2$. The odd valuation $v_2 f(s)=-9$ makes 2 ramify in $K$. There is one prime over 2 with residue degree one. The cubical norm identity gives $3\mid v(\alpha_i)$ at that prime. These local conditions prove that each $\beta_i\mathcal O_K=\mathfrak a_i^3$ for a fractional ideal $\mathfrak a_i$. Each ideal class is therefore killed by three.

## Four primes prove independence

At the following primes require $s$ to have the stated residue. Each listed $y$ is a nonzero square root of $f(s)$ modulo the prime. Recovering this root specifies one prime of $K$ above it. For a nonzero residue $a$ let its cubic character be $j\in\mathbf F_3$ determined by $a^{(q-1)/3}=\zeta^j$. All four primes pass the good-prime checks above. The four rows give the characters of $\beta_1,\ldots,\beta_4$.

| $q$ | $s\bmod q$ | $y\bmod q$ | $\zeta$ | Four character values |
| ---: | ---: | ---: | ---: | --- |
| 97 | 2 | 26 | 35 | $(0,1,1,2)$ |
| 103 | 1 | 5 | 56 | $(1,1,1,2)$ |
| 109 | 4 | 49 | 63 | $(0,2,2,0)$ |
| 127 | 9 | 28 | 107 | $(1,2,0,0)$ |

The determinant is $2\bmod3$. If a product $\prod\mathfrak a_i^{e_i}$ is principal, then $\prod\beta_i^{e_i}$ is a cube times a unit of $K$. Every unit here is a cube. The only imaginary quadratic field with a nontrivial third root of unity is $\mathbf Q(\sqrt{-3})$, where 2 does not ramify. Reduction at the four displayed primes therefore sends the exponent vector to zero. The determinant forces each $e_i=0\bmod3$. The four classes generate a copy of $C_3^4$ and the finite abelian group structure theorem gives a quotient of the same type. [Lean residue-matrix calculation](FourCubicResidues.lean)

The PARI script also finds a separate independence certificate at good reduction modulo 97 using differences between five points on the curve. For an explicit simultaneous specialization over $\mathbf Q$, it constructs a numerator with 1,113 digits and a denominator with 3,488 digits by the Chinese remainder theorem. It verifies $f(s)<0$, $v_2f(s)=-9$ and the four specialized character rows. The proof of the ideal valuations avoids the need to factor this example's field discriminant.

## Counting distinct fields

The real interval near zero, the 2-adic interval, the finitely many odd bad-prime intervals, and the four congruences can all be imposed together by weak approximation. Choose a rational center $s_0$ in their product and sufficiently small neighborhoods of that center. Apply Kulkarni and Levin's Theorem 1.2 to the degree-two map $s-s_0$ from the smooth curve $y^2=f(s)$. It gives $\gg B^2/(\log B)^2$ **distinct quadratic fields** for parameter height at most $O(B)$. This theorem counts squarefree parts, so an irreducible degree-ten polynomial is permitted.

Write $s=a/b$ in lowest terms. The homogeneous degree-ten form $b^{10}f(a/b)$ has coefficients with a fixed common denominator. Clearing them by a fixed square does not change $K$ and gives an integer of size $O(B^{10})$. Hence $|\operatorname{Disc}K|\le C B^{10}$. Taking $B$ to be a small constant times $X^{1/10}$ proves the stated bound. Every one of these fields contributes at least $|\operatorname{GL}_4(\mathbf F_3)|$ surjections onto $C_3^4$. The denominator in the desired arithmetic mean is asymptotic to $3X/\pi^2$. [Kulkarni and Levin, Theorem 1.2 and its proof](https://arxiv.org/pdf/2111.15582) · [Connection to the original target](OrdinaryQuotientProof.md)

Syxtek (GitHub **Atlascassiel**), working with Codex. The lower bound is a written arithmetic proof. PARI checks the polynomials, prime data and a simultaneous specialization. Lean checks the four character equations.
