# Prime factors of the least norm in an order-three class

I obtained an asymptotic for the prime factors of the **least integral ideal norm** in each nontrivial order-three class. The primes also have predictable splitting types in the real cubic field attached to that class. Both the cubic field and the set of primes vary with the ideal class. This leaves a specific joint distribution in the complex cubic field to estimate for the order-nine transition. [Exact test for that transition](TraceFormClasses.md)

## Statement

Let $-D<-4$ be fundamental and let $L$ be an order-three line in the class group of $\mathbb Q(\sqrt{-D})$. Its two generators are inverse classes with the same least norm $A$. This is the leading coefficient of their reduced positive binary quadratic forms. Write $F_L$ for the totally real cubic field assigned by Berwick. Fix $\epsilon>0$ and choose $y=y(X)\ge2$ with $\log y=o(\log X)$. Put

$$H_X=\log\!\left(\frac{\log X}{\log y}\right).$$

For each line, count primes $y<q\le X^\epsilon$ with $q>3$, $q\nmid D$ and $q\parallel A$ (exponent exactly one). Their total is typically $H_X$. Their counts by splitting type in $F_L$ are typically

| Residue degrees in $F_L$ | Leading count |
| --- | ---: |
| $1,1,1$ (split completely) | $H_X/6$ |
| $1,2$ | $H_X/2$ |
| $3$ (inert) | $H_X/3$ |

Precisely, for each fixed $\delta>0$, at most $o(X)$ pairs $(D,L)$ with $D\le X$ have an error greater than $\delta H_X$ in any of these four assertions. Consequently at most $o(X)$ fields have even one exceptional line. The estimate uses the full fundamental-discriminant sample, including discriminants divisible by eight. Davenport–Heilbronn gives a positive linear total number of order-three marks. For the restriction to rank-one fields the exceptional count is absolute, with denominator $X$. [Bhargava and Varma, Theorem 1 and §2](https://arxiv.org/pdf/1401.5875)

## The cubic and its least norm

Choose an integral ideal $I$ generating $L$, with $I^3=(\alpha)$. Choose an oriented integral basis $\xi,\eta$ of $I$ in which its norm form divided by $N(I)$ is reduced. For real variables $u,v$, let $z=u\xi+v\eta$ and put

$$f(u,v)=\frac{z^3/\alpha-\bar z^3/\bar\alpha}{\sqrt{-D}}
       = a u^3+3b u^2v+3cuv^2+dv^3.$$

The four coefficients are integers since the four basis products divided by $\alpha$ belong to the quadratic ring. Bhargava's correspondence identifies this form up to integral change of basis and recovers the ideal class. Its positive Hessian is the norm form $Q=A u^2+Buv+Cv^2$, where $A=b^2-ac$, $B=bc-ad$ and $C=c^2-bd$. Changing the sign of the middle coefficient exchanges inverse forms and preserves $A$. The cubic is irreducible. A rational zero would give a nonzero $z\in I$ with $z^3/\alpha\in\mathbb Q$. The cube of the fractional ideal $(z)/I$ would then be a rational ideal. Prime factorization forces that fractional ideal itself to be rational, which would make $I$ principal. Each line therefore yields a coefficient tuple in the estimates below, and one tuple determines at most one line. [Bhargava and Varma, Theorem 9 and §§2.2–3.1](https://arxiv.org/pdf/1401.5875)

The field defined by the projective roots of $f$ is the mirror cubic. Choose $\beta^3=\alpha$ with $\beta\bar\beta=N(I)=n$ and let $\zeta$ be a primitive cube root of unity. The Berwick roots are $t_j=\beta\zeta^j+\bar\beta\zeta^{-j}$. The root of $f$ paired with $t_j$ is the direction satisfying

$$\frac{u\xi+v\eta}{u\bar\xi+v\bar\eta}
    =\frac{\beta\zeta^j}{\bar\beta\zeta^{-j}}.$$

The two linear forms on the left are independent. These three directions are distinct. The sums $t_j$ are distinct as well because $\alpha$ can be chosen nonreal for this nontrivial line. A Galois automorphism fixing the quadratic field permutes the pairs. An automorphism exchanging the two quadratic embeddings also inverts both ratios. Thus the bijection preserves the Galois action and gives the same cubic field. [Berwick's construction](https://cspages.ucalgary.ca/~rscheidl/Papers/cuffqi2.pdf)

## Counting coefficient tuples

First take $X\le D\le2X$. For a dyadic range $N\le A<2N$ set $t=\sqrt X/N$ and $P=N^{3/2}/\sqrt X$. Reduction gives $|B|\le A\le C$, $3A^2\le D$ and $C=(D+B^2)/(4A)\ll X/N$. The identity

$$4Q(u,v)^3=(\operatorname{Tr}(z^3/\alpha))^2+D f(u,v)^2$$

bounds the coefficients of $f$. Evaluate at $(1,0),(0,1/t),(1,1/t),(1,-1/t)$ and interpolate. At each point $Q\ll N$, so

$$|a|\ll P,\quad |b|\ll Pt=\sqrt N,\quad
|c|\ll Pt^2=\sqrt{X/N},\quad |d|\ll Pt^3=X/N^{3/2}.$$

The product of the four scales is $X$. To control small $A$, use $a\ne0$ and $|bc-ad|\le2N$. For fixed $a,b,c$, the number of $d$ is $O(1+\min(X/N^{3/2},N/|a|))$. The $b,c$ ranges have $O(\sqrt X)$ choices. Sum over $1\le|a|\ll P$, splitting at $N^{5/2}/X=P/t$. This gives $O(N(1+\log(2t)))$ for the sum over $a$, including the case $P/t<1$. Thus the number of tuples with $t>T$ is $O(X\log(2T)/T)$ after summation over dyadic $N$. This bound also gives $O(X)$ for the total number of marks on the dyadic discriminant interval. [Lean polynomial identity](TraceFormArithmetic.lean)

Fix $T$ temporarily. In each of the finitely many remaining boxes all four side lengths are comparable to $X^{1/4}$, with constants depending on $T$. For an odd prime $q>3$, the event to count on coefficient tuples is

$$q\nmid a,\qquad q\parallel b^2-ac,\qquad q\nmid bc-ad.$$

On the marked tuples this is exactly $q\parallel A$ and $q\nmid D$, since $-D=B^2-4AC$. Indeed, $q\mid a,A$ would force $q\mid b,B$. Such a $q$ splits in the quadratic field. On unrestricted tuples modulo $q^2$ the event has probability $p_q=(1-1/q)^3/q$. First choose $a$ a unit and $b$ freely. There is one class of $c\bmod q$ and exactly one lift of it modulo $q^2$ to exclude. Finally $B=bc-ad\bmod q$ is uniform as $d$ varies. Require $B\ne0$.

At this prime, $a^2 f(T/a,1)\equiv(T+b)^3-aB\bmod q$. Its discriminant is a unit, so factoring it gives the splitting type in the maximal order. For $q\equiv2\bmod3$ the cube map is bijective and the type is $(1,2)$. For $q\equiv1\bmod3$ the unit $aB$ is uniform on the allowed residues. One third of the residues are cubes and give complete splitting. The other two thirds give an irreducible cubic. [Independent exhaustive local counts](check-least-norm-factors.py)

For completeness, choose $0<c_0<\min(\epsilon,1/24)$ and first count $q\le X^{c_0}$. A uniform integer in an interval of length $W$ has residue distribution modulo $m$ within $O(m/W)$ in total variation of uniform. This holds for the four-coordinate box with $W$ its shortest side. The Chinese remainder theorem makes the events at two distinct primes independent on complete residue tuples. Summing the box error over all pairs of primes costs $O_T(X^{6c_0-1/4})=o(1)$, because $q^2r^2\le X^{4c_0}$. The single-prime error is $O_T(X^{3c_0-1/4})$. These polynomial savings also control their products with the logarithmic mean.

Mertens' theorem in the two reduced progressions modulo three gives means $H_X/6+O(1)$, $H_X/2+O(1)$ and $H_X/3+O(1)$ in the boxes. Pairwise independence on the complete moduli gives variance $O(H_X+1)$ for each count. Since $H_X\to\infty$, Chebyshev's inequality gives $o_T(X)$ exceptional tuples in each fixed box. This upper bound transfers to the actual marked tuples without conditioning the ambient probabilities on irreducibility or a fundamental discriminant. Any further primes above $X^{c_0}$ contribute $O_{c_0}(1)$ since their product divides $A\ll \sqrt X$. Letting $T\to\infty$ removes the small-$A$ tail. [Languasco and Zaccagnini, Mertens' formula for arithmetic progressions](https://www.sciencedirect.com/science/article/pii/S0022314X07000443)

For the cumulative cutoff $D\le X$, first retain $\eta X<D\le X$ for fixed $\eta>0$. The same estimates hold on those finitely many dyadic pieces with the common thresholds $y(X),X^{c_0}$ and constants depending on $\eta$. The $O(X)$ dyadic bound gives $O(\eta X)$ omitted marks. Let $\eta\downarrow0$. This proves the assertion without prescribing how fast $\log y/\log X$ tends to zero.

## Replacing one chosen prime by a sum over all eligible primes

There is a quantitative bound on the **mean absolute error**. For one of the three types write $\lambda=1/6,1/2,1/3$ respectively, and let $W(D,L)$ count the eligible primes of that type. Then

$$\sum_{D\le X}\sum_L |W(D,L)-\lambda H_X|\ \ll_\epsilon X\sqrt{H_X+1}.$$

Here are details that control the exceptional marks even when they have many prime divisors. On a dyadic discriminant interval $Z\le D<2Z$ with $Z\ge\sqrt X$, use the boxes above with $Z$ in place of $X$. Take $c_0<\min(\epsilon,1/100)$. When $t\le Z^{1/40}$ every side length is at least a constant times $Z^{17/80}\ge X^{17/160}$. The sum of the two-prime errors is therefore $O(X^{6c_0-17/160})=o(1)$ uniformly in these boxes. Each box contains $O(Z)$ tuples and the second moment of the deviation from $\lambda H_X$ on the full box is $O(Z(H_X+1))$. The primes above $X^{c_0}$ contribute only a bounded error on the selected tuples.

For each line choose one coefficient tuple. Distinct lines give distinct tuples. The $|bc-ad|\le2N$ count bounds the selected set in a shell by $O(Z(1+\log(2t))/t)$. Cauchy–Schwarz bounds its total absolute error by

$$O\!\left(Z\sqrt{H_X+1}\sqrt{\frac{1+\log(2t)}t}\right).$$

The last factor is summable over dyadic $t$. For $t>Z^{1/40}$ use the shell count and the elementary bound $W+H_X\ll\log X$. This costs $O(Z^{39/40}\log^2 X)$ on the interval. Discriminants below $\sqrt X$ cost $O(\sqrt X\log X)$ by the total mark bound. Summing the dyadic estimates proves the stated mean absolute error.

Let $U(X)$ count the fields through $D\le X$ whose 3-primary class group has rank one, and let $V(X)$ count those among them with an element of order nine. In a rank-one field let $R_q$ be the sum of the complex-cubic local readings at all prime powers of $A$ other than $q$, including their exponents. For every eligible $q$ the indicator $\mathbf 1_{s_q=-R_q}$ equals the same field's order-nine indicator. Thus for **any one prescribed real splitting type**,

$$
\frac1{\lambda H_X}
\sum_{y<q\le X^\epsilon}
\sum_{\substack{D\le X,\ r_1=1\\q\ \mathrm{eligible\ of\ this\ type}}}
\bigl(3\,\mathbf 1_{s_q=-R_q}-1\bigr)
=3V(X)-U(X)+O_\epsilon(X/\sqrt{H_X}).
$$

This follows by multiplying the absolute-error bound by two, the largest absolute value of a field's signed contribution. Equivalently apply the checked inequality for a bounded test with half the field's signed contribution as its weight. The desired transition is therefore equivalent to a signed count of prime–field pairs being $o(XH_X)$. This version uses a deterministic denominator and permits summation over primes first. [Lean bound for weighted finite sums](GenusMarkTransfer.lean)

## Returning to the order-nine question

On a rank-one field, choose any one of the three mirror splitting types. Among the eligible prime factors of that type take the largest, $q_*$, if it exists. All but $o(X)$ of the original discriminants with rank one admit this choice. In the unique **complex** cubic $E$ let $s_{q_*}\in\mathbb F_3$ be its oriented reading. Let $R$ be the sum of readings of the other prime powers in the least norm. The line lifts to order nine exactly when $s_{q_*}=-R$. Its contribution to the required count is $3\,\mathbf 1_{s_{q_*}=-R}-1$. The omitted fields contribute $o(X)$ because each contribution has absolute value at most two. [Explicit formula for every local reading](TraceFormClasses.md)

The three proven proportions describe splitting in the **real** cubic attached to the class. The order-nine estimate requires cancellation in the complex cubic of discriminant $-D$ after the other prime factors have fixed the required sign. Both cubic fields and the chosen prime depend on $D$. The census checks these two splitting types separately. [Code](check-trace-form-classes.gp) · [Counts and verification](TraceClassChecks.txt)

Through $D=120{,}000$, I reconstructed the integral binary cubic for each of 14,687 lines and verified its field isomorphism with the assigned real cubic. The following counts include all eligible $q>3$ at rank one. Each row contains both complex splitting types.

| Real cubic type | Complex cubic split | Complex cubic inert | Rank-one fields with a prime of this real type | Of those fields, order divisible by nine |
| --- | ---: | ---: | ---: | ---: |
| Split completely | 512 | 1,437 | 1,931 | 551 |
| Mixed | 1,983 | 4,853 | 6,378 | 1,896 |
| Inert | 1,268 | 2,964 | 4,132 | 1,227 |

The first two columns count prime factors. The last two count fields once per row. A field can occur in several rows. Using every eligible prime of the split, mixed and inert types gives 1,949, 6,836 and 4,232 pairs respectively. The required sign matched in 559, 2,031 and 1,259 pairs. Their signed sums are $-272,-743,-455$. The census verifies the local identities. The limiting proportions and the mean absolute error bound follow from the coefficient count.

I wrote the least-norm estimate, its application to the transition, and the checks as Syxtek (Atlascassiel), working with Codex. The asymptotic argument is a paper proof. Lean verifies the polynomial identities used in it.
