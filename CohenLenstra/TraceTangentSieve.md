# Counting large prime divisors of the trace index

In the first missing two-generator count at $p=3$, I can discard all target fields admitting a trace with $|A|\ge4$ and cubic order index $J\le X^\gamma$ for every fixed $\gamma<91/214$. Here $X$ bounds the absolute quadratic discriminant. For example, through $J\le X^{17/40}$ their number is $O_\epsilon(X^{1919/1920+\epsilon})$. Choose $\epsilon<1/1920$ to get a contribution $o(X)$. The previous cutoff exponent was $2/5$. These bounds are uniform in the test prime used in the moment. The linear count of the remaining inequivalent, globally unramified markings is open. [Field correspondence and prediction](NormOneNonics.md) · [Earlier index sieve](TraceIndexSieve.md)

The gain comes from an exact Fourier transform modulo a prime squared. On every smooth branch, a character sum over one line of lifts cancels unless the frequency is perpendicular to that line. Each eligible frequency selects exactly one point. The possible trace denominators are cubes or nine times cubes. Averaging the surviving phases over those denominators gives a further saving.

## The exact local formula

Write $U=m^2-mn+n^2$, $V=2m^3-3m^2n-3mn^2+2n^3$ and $T(m,n,h)=U^2-4hV+18h^2U-27h^4$. For a prime $q\ge5$ with $q\nmid h$, put $N=q^2$ and $e_N(t)=\exp(2\pi i t/N)$. The frequency $(k,l)$ is primitive modulo $N$ if $q$ does not divide both entries. Set $Q=k^2+kl+l^2$. Then

$$
\sum_{\substack{m,n\bmod N\\T(m,n,h)=0\bmod N}}e_N(km+ln)=
\begin{cases}
q\,e_N\!\left(3hkl(k+l)/Q\right),&q\nmid kl(k+l)Q,\\
0,&q\mid kl(k+l)Q
\end{cases}
$$

for every primitive frequency. The division in the exponent uses the inverse modulo $q^2$. At $q=5$, $h=1$, the 90 solutions give exactly $5e_{25}(2)$ at $(1,1)$.

To see this, let $\omega^2+\omega+1=0$ in the quadratic étale algebra over $\mathbf Z/N$ and let $\bar\omega=-1-\omega$. Set $x=(m+n\omega)/h$, $y=(m+n\bar\omega)/h$. The quartic divided by $h^4$ is the discriminant of $Z^3-xZ^2+yZ-1$. Its repeated root $z$ gives $x=2z+z^{-2}$ and $y=2z^{-1}+z^2$. Over the residue field, $z$ ranges through the split or nonsplit norm-one torus described in the earlier local count. The three cusps have $z^3=1$. All $q^2$ lifts of each cusp occur, and summing a primitive frequency over both lift coordinates gives zero. [Local curve and cusp count](TraceIndexSieve.md#check-the-local-count-directly)

At a smooth point the two derivatives of the discriminant in $(x,y)$ are $4z^{-4}(z^3-1)^3$ and $-4z^{-5}(z^3-1)^3$. Thus its projective normal is $[z:-1]$. Write $km+ln=h(\alpha x+\beta y)$ with conjugate coefficients satisfying $\alpha+\beta=k$ and $\omega\alpha+\bar\omega\beta=l$. The $q$ lifts of the point form an affine line in the residue coordinates. Their phases cancel except at a matching projective normal. Such a normal requires $z=-\alpha/\beta$ in split coordinates, so it is unique. The character-line cancellation holds over a finite ring for a primitive additive character. [Kernel-checked affine-line identity](TraceTangentSieve.lean)

Here $3\alpha\beta=Q$ and $\alpha^3+\beta^3=-kl(k+l)$. If $Q$ is a unit, both coefficients are units in the quadratic algebra. The ratio $-\alpha/\beta$ has norm one and supplies an exact lift modulo $q^2$. At an eligible frequency its reduction is smooth. Evaluating the phase on this lift gives $-h(\alpha^3+\beta^3)/(\alpha\beta)=3hkl(k+l)/Q$. Every point of the affine line has that same phase. If a component of $Q$ vanishes modulo $q$, an axis direction cannot equal $[z:-1]$ with $z$ a unit. If $kl(k+l)=0\bmod q$ with $Q$ a unit, the matching point is a cusp. This proves all cases. For frequencies divisible by $q$ the absolute sum is bounded by the number of solutions, at most $4q^2$.

## A bound for fixed denominator

Let $H\ge1$. For each unit $h$ the number of $|m|,|n|\le H$ satisfying $q^2\mid T$ is

$$\ll H^2/q^2+q.$$

For $H>q^2$ this follows by covering the box with complete residue boxes. Otherwise let $M=\lfloor H\rfloor$, put $w(j)=(2M+1-|j|)_+/(M+1)$, and periodize $w$ modulo $N$. It majorizes the interval. Write $F(k)=N^{-1}\sum_jw(j)e_N(-kj)$, with the sum taken over the support on the integers. These weights are nonnegative because $w$ is the normalized autocorrelation of the interval $[0,2M]$. Orthogonality gives

$$\sum_{k\bmod N}F(k)=\sum_{N\mid j}w(j)\ll1,\qquad
\sum_{q\mid k}F(k)=q^{-1}\sum_{q\mid j}w(j)\ll q^{-1}+H/q^2.$$

Finite Fourier inversion expresses the majorized count as the sum of the complete local transforms against $F(k)F(l)$. The primitive part costs $O(q)$. The other frequencies cost $O(q^2(q^{-1}+H/q^2)^2)=O(1+H^2/q^2)$. This proves the bound.

For $q\mid h$ with $h=d^3$ or $9d^3$, $q\mid d$ and $q\mid U$. For $q\le H$ there are $O(H^{1/3}/q)$ possible $d$ and $O(H^2/q)$ possible pairs, by the monic quadratic $U$ in $m$. Hence after summing denominators this case costs $O(H^{7/3}/q^2)$.

In the earlier index sieve, take an interval $Y/2<J\le Y$ and $H=CX^{1/4}Y^{1/2}$. For $q\ge5$ dividing $J$, the identity $DJ^2=-192T$ gives $q^2\mid T$. The earlier squarefree-divisor and cube-divisor estimates use $L=Y^{1/5}$. The sum of the $H^2/q^2$ terms for $q>L$ is $O(H^{7/3}/L)$ across the denominators. The new boundary term summed over primes is $O(H^{1/3}Y^2/\log(2Y))$. For $2\le Y\le X^{1/2}$ the earlier cube-divisor boundary $O_\epsilon(H^{4/3}Y^{1/3+\epsilon})$ is absorbed by $O_\epsilon(X^{7/12}Y^{29/30+\epsilon})$. Summing the dyadic intervals therefore gives

$$B(X,Y)\ll_\epsilon X^{7/12}Y^{29/30+\epsilon}
+X^{1/12}Y^{13/6}/\log(2Y).$$

Here $B$ counts distinct target fields admitting at least one qualifying representative. The estimate counts every such trace and so also bounds the fields. In particular $B(X,X^{11/26})\ll X/\log(2X)$. The first power of $X$ there before $\epsilon$ is $129/130$. [Index decomposition and denominator shapes](TraceIndexSieve.md#the-endpoint-using-primitive-traces)

## Average the phases over the denominators

Fix a prime $H^{4/5}<q\le Y\le H$ and one denominator shape $h=c d^3$, $c=1$ or $9$. Write $D_0=\lfloor(H/c)^{1/3}\rfloor$. Then $q\nmid d$ for $1\le d\le D_0$ when $H$ is sufficiently large. For an ordinary frequency put $\rho=3kl(k+l)/Q\bmod q^2$. Its contribution summed over the denominators is $q\sum_{d\le D_0}e_N(c\rho d^3)$. A uniform saving for each individual frequency fails. For $(k,l)=(1,1)$ the phase is $2cd^3$. When $H/q^2\to0$, its sum equals $D_0+O(D_0 H/q^2)$.

Instead fix any unit $r\bmod N$. The total weight $F(k)F(l)$ of all ordinary frequencies with $\rho=r\bmod N$ is $O(1/q)$. It suffices to prove this after imposing only $\rho=r\bmod q$. Put $F_q(a)=\sum_{k\equiv a\bmod q}F(k)$. Its complete Fourier transform at $t\bmod q$ is $\sum_{j\equiv qt\bmod N}w(j)$, up to the choice of sign. Its value at zero is $O(1)$ and the sum of its absolute values is $O(1+H/q)$.

Write $u=l/k\bmod q$. Every point on a nonzero ordinary phase level arises exactly once from

$$k=\frac{r(1+u+u^2)}{3u(1+u)},\qquad l=u k,$$

where $u,1+u,1+u+u^2$ are nonzero. Its Fourier sum modulo $q$ at $(a,b)\ne(0,0)$ is $O(\sqrt q)$, uniformly in $a,b,r$. Indeed the phase $ak+bl$ equals

$$\frac r3\left(a+bu+\frac a u+\frac{b-a}{1+u}\right).$$

There are at most three simple poles. At least one pole is present, either at zero for $a\ne0$ or at infinity for $b\ne0$. A simple pole excludes an additive Artin–Schreier function plus a constant. The Weil bound for rational additive character sums applies. Removing the bounded number of exceptional parameters changes the sum by $O(1)$. The zero-frequency sum is $O(q)$. [Cochrane and Pinner, rational-function estimate](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf)

Fourier inversion modulo $q$ now bounds the weighted level by

$$O\!\left(q^{-1}+q^{-3/2}(1+H/q)^2\right)=O(q^{-1})$$

in the stated prime range. All weights are nonnegative, so the same bound holds for the narrower level modulo $q^2$.

For completeness the eighth moment used here follows by integer differencing. Let $f(\alpha)=\sum_{1\le x\le D_0}e^{2\pi i\alpha x^3}$. Its fourth moment over $[0,1]$ is $O_\epsilon(D_0^{2+\epsilon})$. Indeed $x^3+y^3=(x+y)(x^2-xy+y^2)$, and for a given sum and a fixed divisor $x+y$ the product $xy$ is fixed. Thus each sum has $O_\epsilon(D_0^\epsilon)$ representations.

Write $|f|^2$ as the sum over shifts $h$ of the correlations between $x^3$ and $(x+h)^3$ on their common intervals. Cauchy's inequality bounds $|f|^4$ by $(2D_0-1)$ times the sum of the squares of those correlations in absolute value. Expand each square using a second shift $k$. The terms with $h=0$ or $k=0$ cost $O(D_0^3)$. Multiply by $|f|^4$ and integrate. In the remaining terms the second difference is $3hk(2x+h+k)$. The last factor is positive because $x$ and $x+h+k$ are in $[1,D_0]$. For each fixed quadruple in $|f|^4$, integration prescribes this product to be its signed difference of four cubes. A nonzero difference has $O_\epsilon(D_0^\epsilon)$ factorizations allowing signs, each determining $x$. A zero difference gives none. These terms therefore cost $O_\epsilon(D_0^{5+\epsilon})$, including the Cauchy factor. The same bound holds for the zero-shift terms by the fourth moment. This proves $\int_0^1 |f|^8\ll_\epsilon D_0^{5+\epsilon}$.

Since $q^2>4D_0^3$ for large $H$, equality of two four-cube sums modulo $q^2$ gives integer equality. Orthogonality therefore bounds the sum of the discrete eighth powers over all $r\bmod q^2$ by $O_\epsilon(q^2D_0^{5+\epsilon})$. Multiplication by $c$ permutes the residues. Using the $O(1/q)$ weight per level, the $O(1)$ total weight and Hölder's inequality, the weighted absolute average of the cubic sum is $O_\epsilon(q^{1/8}D_0^{5/8+\epsilon})$. The primitive Fourier contribution for one prime is at most $O_\epsilon(q^{9/8}H^{5/24+\epsilon})$.

Primes through $H^{4/5}$ still cost $O(H^{29/15})$ in total boundary terms by the fixed-denominator bound. The other frequencies and the primes dividing $h$ have already been bounded by the $H^{7/3}/L$ term. Summing the large primes and the dyadic intervals gives, for $2\le Y\le X^{1/2}$ and $H=CX^{1/4}Y^{1/2}$,

$$B(X,Y)\ll_\epsilon (XY)^\epsilon\left(X^{7/12}Y^{29/30}
+H^{29/15}+X^{5/96}Y^{107/48}\right).$$

The last power reaches $X$ at $Y=X^{91/214}$. The other two are strictly smaller there. This proves the asserted range with a strict exponent. Each target field has a bounded number of normalized markings, and imposing additional splitting conditions can only decrease its contribution. An asymptotic for the surviving inequivalent markings is still needed.

## Reproduce the checks

The integer verifier enumerates all 45,864 primitive frequencies for $(q,h)=(5,1),(7,8),(11,9),(13,27)$. It compares exponent histograms modulo the cyclotomic polynomial, which checks equality of the complex sums exactly. All 30,324 nonzero answers and 15,540 zero answers agreed. It also checks 18 triangular majorants, 88 nonzero phase levels and four modular eighth moments. In a control outside the no-wrap range, the modular count was 452,322 and the integer count was 70,728. Seven supporting declarations cover the line cancellation, tangent evaluation, reciprocal phase and integer differencing. The analytic estimates above are written proofs. [Integer verifier](check-trace-tangent-sieve.py) · [Lean source](TraceTangentSieve.lean)
