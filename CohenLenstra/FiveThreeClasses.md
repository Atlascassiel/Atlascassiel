# Five independent 3-classes in an imaginary quadratic family

I obtained the unconditional lower bound

$$\#\{K\text{ imaginary quadratic}:|\operatorname{Disc}K|\le X,\quad
                  \mathrm{rk}_3\mathrm{Cl}(K)\ge5\}
       \gg \frac{X^{1/10}}{\log X}.$$

The construction keeps 2 ramified and $13,37,43,67,103$ split. I use the same degree-ten polynomial as in the four-class proof. Its raw five functions give five classes once the prime divisors of the parameter denominator are controlled. A different large ramified prime certifies that we have counted many distinct fields. Levin, Yan and Wiljanen proved infinitude at rank five using Mestre's construction. Kulkarni and Levin's Theorem 1.5 gives $X^{1/15}/(\log X)^2$ for rank at least five. The bound here uses the degree-ten parameter directly. [Degree-ten identities and credits](FourThreeClasses.md) · [Levin, Yan and Wiljanen](https://arxiv.org/pdf/1910.12276) · [Kulkarni and Levin](https://arxiv.org/pdf/2111.15582)

## One field with five checkable classes

Take $s_*=10/1331$, put $K_*=\mathbf Q(\sqrt{f(s_*)})$ and write $y=\sqrt{f(s_*)}$. Use the sign-normalized polynomials $X_i,Y_i$ defined in the four-class proof. All five functions $\alpha_i=y-Y_i(s_*)$ now generate cube ideals individually. Here is a check that does not require factoring the 147-digit numerator of $f(s_*)$.

For each $i$ the odd part of the positive rational number

$$ \big|\gcd(f(s_*),X_i(s_*)^3)\big| $$

is a cube in $\mathbf Q$. For rationals the gcd takes the smaller valuation at every prime. PARI verifies these five exact power tests. For an odd prime-ideal valuation $v$ in $K_*$ we have

$$2\min\bigl(v(y-Y_i),v(y+Y_i)\bigr)=\min\bigl(v(f(s_*)),3v(X_i(s_*))\bigr).$$

Indeed 2 is a unit, and $\min(v(f),v(Y_i^2))=\min(v(f),v(X_i^3))$ since $Y_i^2=f+X_i^3$. The right side is divisible by three by the rational gcd test, after multiplying rational valuations by the ramification index. Also $v(y-Y_i)+v(y+Y_i)=3v(X_i)$. This proves divisibility by three for both valuations. At 2 there is a unique prime, because $v_2 f(s_*)=-9$. The norm of $\alpha_i$ is $X_i(s_*)^3$, so its valuation there is again divisible by three. Write $\alpha_i\mathcal O_{K_*}=\mathfrak a_i^3$.

| $q$ | $y\bmod q$ | Cube root of unity $\zeta$ | Cubic character values of the five $\alpha_i$ |
| ---: | ---: | ---: | --- |
| 13 | 2 | 3 | $(0,2,1,2,1)$ |
| 37 | 8 | 26 | $(1,0,1,0,0)$ |
| 43 | 19 | 36 | $(1,2,2,1,0)$ |
| 67 | 15 | 37 | $(1,1,2,0,0)$ |
| 103 | 4 | 56 | $(2,0,2,0,1)$ |

The determinant is $2\bmod 3$. These five rows certify five independent ideal classes by the same unit and residue argument as for four classes. The $\alpha_i$ themselves are used in this table. PARI also verified rank at least five for $s=10/4913$ and $20/4913$, and checked that none of the three ratios of radicands is a rational square. An independent Python program reconstructs the rational points for the first example and reproduces all five gcd checks and both residue matrices. [Exact polynomial, norm and residue checks](check-mestre-descent.gp) · [Independent exact arithmetic](check-five-class-certificate.py) · [Lean independence check](FourCubicResidues.lean)

## Keeping all five classes while the denominator grows

Let $S$ contain 2, the five certificate primes, the primes of bad coefficients, leading coefficients or resultants used in the four-class proof, and the prime divisors of $1331$. For every $q\in S$, restrict $s$ to a sufficiently small $q$-adic neighborhood of $s_*$. The local quadratic algebra stays the same. In each of its factors the valuations of all five nonzero $\alpha_i$ stay the same, up to exchanging the two square roots. Indeed $f(s)/f(s_*)$ is a square close to one in $\mathbf Q_q$. We may identify the two square roots using this square root near one. The conjugate functions have valuations divisible by three as well, by their cubical norms. At the five certificate primes the displayed residues persist. Choose a real interval $I$ about $s_*$ with $f<0$ throughout.

Fix one odd prime $p_0$ outside $S$. For $k\ge1$ put $b=1331p_0^{3k}$ and take $s=a/b$ in $I$. The conditions at $S$ can be imposed by one congruence $a\equiv a_k\bmod M$ for a fixed $M$, independent of $k$. To see this, $bs_*=10p_0^{3k}$ is an integer, and each $v_q(b)$ for $q\in S$ is independent of $k$. Require $a-bs_*$ to be divisible by a sufficiently large fixed power of each such $q$. Also require $a\equiv1\bmod p_0$ by the Chinese remainder theorem. Thus $a,b$ are coprime.

At $p_0$ the leading coefficient of $f$ is a unit and $v_{p_0}(s)=-3k$, giving $v_{p_0}(f(s))=-30k$. The odd-prime valuation identity then proves the cube-ideal property for every $\alpha_i$ there. At every other prime outside $S$ the parameter is integral. The good-prime argument using $\gcd(f,X_i)=1$ proves the same property. Thus every admissible $a$ gives five cube ideals and the same full-rank residue matrix. The finitely many zeros of the functions may be omitted.

## Counting distinct discriminants

Choose $\lambda>0$ small enough that an interval of length $|I|b$ contains at least three integers in each residue class modulo $Mr$ whenever $r\in[\lambda b,2\lambda b]$. For example take $8M\lambda<|I|$. Among these $r$, consider rational primes splitting completely in the fixed splitting field of $f$. The Chebotarev density theorem and the prime number theorem give $\gg b/\log b$ such primes for all large $b$. Each has a simple root $z\bmod r$ of $f$, after the finitely many primes of bad reduction are excluded. [Prime-counting statement of Chebotarev](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

For each such $r$, impose $a\equiv bz\bmod r$ along with $a\equiv a_k\bmod M$. The candidates in $bI$ differ by $Mr$. Exactly one lift of $z\bmod r$ is a root modulo $r^2$ because $f'(z)$ is a unit. Consecutive candidates have different residues modulo $r^2$, since $r\nmid Mb$. Hence one can take an admissible $a$ for which $v_r f(a/b)=1$. This prime ramifies in the resulting quadratic field. By shrinking $I$ at the outset one may exclude the finitely many zeros of the $X_i$ and $y-Y_i$, since none occurs at $s_*$.

There is a constant $C$ with $|\operatorname{Disc}K|\le Cb^{10}$ for all these numerators. This follows by clearing the fixed coefficient denominators of $b^{10}f(a/b)$ with a square. Each such discriminant has at most $\log(Cb^{10})/\log(\lambda b)$ distinct prime divisors of size at least $\lambda b$, at most 11 for all sufficiently large $b$. Thus the $\gg b/\log b$ marked primes prove the existence of $\gg b/\log b$ **distinct** fields. Consecutive values of $b$ have fixed ratio $p_0^3$. For a general large $X$, take the largest $b$ with $Cb^{10}\le X$. Then $b\gg X^{1/10}$, giving the stated bound.

Every field in this family contributes at least $|\operatorname{GL}_5(\mathbf F_3)|$ surjections to $C_3^5$. The exact conjecture still requires a limiting frequency for each full Sylow type. R2.H1 would suffice if the total number of surjections to every fixed target were asymptotic to the number of all quadratic fields. [Arithmetic target and finite proof](OrdinaryQuotientProof.md)

Syxtek (GitHub **Atlascassiel**), working with Codex. The counting result is a written proof. PARI checks its starting field exactly and Lean checks the residue equations.
