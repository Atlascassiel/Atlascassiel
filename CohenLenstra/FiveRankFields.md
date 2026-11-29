# A lower bound for the number of fields with two independent 5-classes

For each fixed finite set of primes $S_0$, at least $cX^{1/3}$ imaginary quadratic fields of absolute discriminant at most $X$ have all primes of $S_0$ ramified and have a class-group quotient $C_5\times C_5$. Here $c>0$ can depend on $S_0$, and the bound holds for all sufficiently large $X$.

I use the genus-two curve constructed by Kollin Bartz, Aaron Levin and Aman Dhruva Thamminana. They proved the lower bound $cX^{1/3}/(\log X)^2$ for 5-rank at least two. The argument below applies Stewart and Top's squarefree-value count to their curve and removes the logarithmic denominator. It also allows the prescribed ramification. This is a written argument. [Bartz, Levin and Thamminana, Theorem 1.3 and the curve on p. 6](https://arxiv.org/pdf/2502.00845) · [Stewart and Top, Theorem 1 and its proof](https://doi.org/10.1090/S0894-0347-1995-1290234-5)

## Specializing the published curve

The authors' curve has equation $y^2=f(x)$ with

$$f(x)=640x^5+3641x^4+8878x^3+11729x^2+8392x+2576.$$

They construct the curve from elliptic quotients and give its rational Jacobian torsion as $C_5\times C_{10}$. In particular it contains $C_5\times C_5$. With $t=640x$ and $Y=640^2 y$ the equation becomes $Y^2=g(t)$, where $g(t)=640^4 f(t/640)$ is a monic integral quintic. Its polynomial discriminant is $2^{107}3^{22}5^{15}19$. The smooth projective curve therefore has good reduction outside $2,3,5,19$. The translated polynomial

$$f(-3-u)=-(640u^5+5959u^4+22786u^3+44359u^2+43696u+17344)$$

is strictly negative for $u\ge0$. Thus $g(t)<0$ for $t\le-1920$. [Original curve and torsion](https://arxiv.org/pdf/2502.00845) · [Reproducible polynomial and class-group checks](check-five-rank-fields.gp)

Let $M$ be the product of the distinct primes in $S_0\cup\{2,3,5,19\}$ and put $N=1920 M+1$. For positive integers $a,b$ satisfying $a\equiv0$, $b\equiv1\bmod M$, write

$$U=-N(a+b)-Mb,\qquad V=M(a+b),\qquad t=U/V,\qquad F(a,b)=V^6 g(U/V).$$

The value $t=-N/M-b/(a+b)$ is less than $-1920$. At each $p\mid M$, $U$ is a unit and $v_p(V)=1$. The leading term $U^5V$ of $F$ has valuation one. Every other term is divisible by $V^2$. Hence $v_p(F)=1$ for every $p\mid M$.

The sextic $F$ is a binary form with integer coefficients and nonzero discriminant. Before the invertible linear substitution $(a,b)\mapsto(U,V)$, its six distinct linear factors over the algebraic closure are the five roots of $g$ and the point at infinity. Both end coefficients of $F$ are nonzero because $g(-N/M)$ and $g(-N/M-1)$ are negative. There is no fixed prime square on our residue class. For $p\mid M$ the forced valuation is one. For $p\nmid M$, the substitution has determinant $M^2$, and $p\ge7$. Choose $V=1$ and $U$ modulo $p$ with $g(U)\ne0$. A nonzero quintic has at most five roots. Invert the substitution modulo $p$ and use the Chinese remainder theorem to retain the prescribed classes modulo $M$.

## Counting fields

Stewart and Top's squarefree-value theorem applies. Every irreducible factor has degree at most six. Its proof selects positive $a,b\le B$ in the specified residue classes and yields $\gg B^2$ **distinct** squarefree values $s=F(a,b)$, each of size at most $C B^6$. In particular all these $s$ are negative and even. Distinct squarefree $s$ give distinct fields $\mathbb Q(\sqrt s)$, with fundamental discriminant $4s$. All primes dividing $M$ ramify. [Stewart and Top, §6, definition of the set $T$ and inequalities (10)–(15)](https://www.math.rug.nl/~top/StewartTop.pdf)

Apply the specialization theorem of Gillibert and Levin, in the form of Kulkarni and Levin's Theorem 4.1, to the degree-two $t$-map and $m=5$. Its exceptional set is thin. Lemma 3.2 bounds the number of exceptional rational values $t$ of height $O(B)$ by $O(B)$. Here the height of a reduced fraction is the larger absolute value of its numerator and denominator. Our $U,V$ are fixed linear forms in $a,b$, so every parameter under consideration has that height bound. Each $t$ determines only one field. Removing $O(B)$ fields still leaves $\gg B^2$.

The unit rank correction in Theorem 4.1 is zero. The fields are imaginary, and there is one prime above each bad prime. Dirichlet's unit theorem thus gives one independent unit per allowed finite prime when denominators at those primes are allowed. The class group has 5-rank at least two. Taking $B$ to be a sufficiently small constant times $X^{1/6}$ bounds $|4s|$ by $X$ and proves the claim. [Kulkarni and Levin, Lemma 3.2 and Theorem 4.1](https://arxiv.org/pdf/2111.15582)

## One field that can be checked directly

At $x=-92/25$ the fundamental discriminant is $-5{,}160{,}908{,}820$. All four primes $2,3,5,19$ ramify. PARI certified the class-group invariant factors $230,10,2,2,2$. The first two factors each map onto $C_5$. Two smaller examples at $x=-12/5$ and $x=-12$ have discriminants $-113{,}140$ and $-6{,}093{,}940$, with respective factors $10,10$ and $40,10,2$. [PARI verification](check-five-rank-fields.gp)

Each qualifying field contributes at least $(25-1)(25-5)=480$ surjections onto $C_5\times C_5$. Cohen–Lenstra's ordinary moment requires the *total* number of these maps to be asymptotic to the number of all imaginary quadratic fields. The exponent $1/3$ leaves that asymptotic open.

Syxtek (GitHub **Atlascassiel**), working with Codex. The curve and its torsion come from Bartz, Levin and Thamminana.
