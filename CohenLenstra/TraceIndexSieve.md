# How large must the cubic order index be?

**The endpoint also contributes $o(X)$.** I get $B(X,X^{2/5})\ll X/\log(2X)$. In the first missing two-generator moment at 3 this discards every field admitting an index through $X^{2/5}$ with $|A|\ge4$. The proof below first establishes the power-saving estimate and then uses primitivity to reach the endpoint. [Endpoint argument](#the-endpoint-using-primitive-traces)

For every fixed $\delta>0$, the target degree-nine fields of quadratic discriminant $|D|\le X$ that admit a trace with $|A|\ge4$ and cubic order index $J\le X^{2/5-\delta}$ contribute $o(X)$ to the first missing two-generator moment at 3. The bound holds uniformly in the test prime. All target fields have such a trace if the index restriction is removed. The previous elementary cutoff was $X^{5/14}/\omega(X)$ for $\omega(X)\to\infty$. I use divisibility of the trace polynomial to reach the exponent $2/5$. The linear-scale contribution from higher indices is open. [Trace correspondence and moment](NormOneNonics.md) · [Order and earlier bound](TraceDenominators.md#the-field-count-requires-cubic-orders-of-large-index)

More precisely, write $B(X,Y)$ for the number of distinct target fields admitting at least one such trace with $J\le Y$. For $X,Y\ge2$ and any $\epsilon>0$,

$$B(X,Y)\ll_\epsilon Y^\epsilon\left(X^{7/12}Y^{25/24}+X^{1/3}Y^{5/3}\right).$$

At $Y=X^{2/5}$ both terms before $Y^\epsilon$ equal $X$. At any strictly smaller fixed exponent they both give a power saving. The unconditional lower bound $\gg X^{2/3}$ for the total target field count also shows that a proportion tending to one has no such trace with $J\le X^{2/25-\delta}$. Lee, Lee and Yoo supply the lower bound through the unramified Heisenberg correspondence. Each nonic has six normalized markings, so the upper estimates also apply to marked counts up to a fixed factor. Restricting prime splitting can only decrease the count. [Field correspondence and published lower bound](NonicSecondMoment.md) · [Lee, Lee and Yoo](https://doi.org/10.1142/S1793042123500306)

## Count the trace parameters in an index interval

Take $Y/2<J\le Y$. The earlier order identity gives $D J^2=-192T$, with

$$U=m^2-mn+n^2,\quad V=2m^3-3m^2n-3mn^2+2n^3,\qquad
T=U^2-4hV+18h^2U-27h^4.$$

Here $A=(m+n\zeta_3)/h$ is primitive. The unramified condition forces $h=d^3$ or $9d^3$, $d>0$. On $|A|\ge4$ the integers $m,n,h$ are bounded in absolute value by $H=C X^{1/4}Y^{1/2}$ for an absolute $C\ge1$. For an upper bound I count all $|m|,|n|\le H$ and both allowed denominator shapes. One trace determines at most one degree-nine field. Counting multiple representatives of a field can only enlarge this bound.

For fixed $n,h$ the polynomial $T$ is monic quartic in $m$. Its discriminant in that variable is

$$62208\,h^2n^4(n^2-9h^2)^3,\qquad 62208=2^8 3^5.$$

Thus at $q\ge5$ with $q\nmid h$, all roots in $m$ are simple unless $n\equiv0,3h,-3h\bmod q$. The projection identity and the quartic invariant formula are checked in Lean. A second calculation in PARI gives the same discriminant. [Lean identities](TraceIndexSieve.lean)

**A large prime divides $J$.** Set $L=Y^{1/8}$. If $q\ge5$ divides $J$, then $q^2\mid T$. For $q\nmid h$ and an ordinary $n$, at most four residues of $m$ modulo $q^2$ work by simple-root lifting. Exceptional $n$ occupy at most three residues modulo $q$, and $m$ occupies at most four there. Thus the count for fixed $h,q$ is

$$\ll H(H/q^2+1)+(H/q+1)^2 \ll H^2/q^2+H.$$

If $q\mid h$, then $q\mid d$ and $q\mid U$. There are $\ll H^{1/3}/q$ possible $d$ and at most two residues of $m\bmod q$ per $n$. After both denominator shapes, the total for one prime is $\ll H^{7/3}/q^2+H^{4/3}$. Sum over $L<q\le Y$. The resulting bound is $\ll H^{7/3}/L+H^{4/3}Y$.

**Many distinct small primes divide $J$.** Suppose all its prime factors above 3 are at most $L$. If the product of those distinct primes is at least $L$, multiply them until their product first reaches $L$. This gives a squarefree divisor $s$ coprime to 6 with $L\le s\le L^2$. In particular $s^2\le Y^{1/2}\le H$.

For fixed $h$ and $q\mid s$, the proportion of residue pairs modulo $q^2$ with $q^2\mid T$ is $O(1/q^2)$ when $q\nmid h$. This follows from the preceding simple-root and exceptional-slice counts in a complete box. When $q\mid h$ the proportion is $O(1/q)$ from the quadratic $U$. The Chinese remainder theorem and $s^2\le H$ bound the number of pairs in the full box by $C_1^{\omega(s)}H^2\gcd(d,s)/s^2$. Here $\omega(s)$ counts distinct primes. Summing over $d$ costs at most $H^{1/3}2^{\omega(s)}$, since $\gcd(d,s)\le\sum_{g\mid d,\,g\mid s}g$. Finally $(2C_1)^{\omega(s)}\ll_\epsilon s^\epsilon$. Summing over $s\ge L$ gives $\ll_\epsilon H^{7/3}L^{-1+\epsilon}$.

**The remaining indices contain a large cube.** Their product of distinct prime factors is less than $6L$. Put $t=\prod_{q\mid J}q^{\lfloor v_q(J)/3\rfloor}$. Then $t^3\mid J$ and $J/t^3\le (\prod_{q\mid J}q)^2$. Thus $t\gg Y^{1/4}$ and $t\le Y^{1/3}$.

For one such $t$, the order identity forces $v_q(T)\ge k_q=\max(0,6v_q(t)-v_q(192))$ for every $q\mid t$. Factor the monic quartic in an algebraic closure of the $q$-adic field, with $v_q(q)=1$. If $v_q(T(m))\ge k_q$, then $m$ is within valuation at least $k_q/4$ of one of its four roots. Two integers using the same root coincide modulo $q^{\lceil k_q/4\rceil}$. This includes $q=2,3$ and repeated roots. Consequently the allowable $m$ occupy at most $4^{\omega(t)}$ classes modulo $\prod_{q\mid t}q^{\lceil k_q/4\rceil}\ge t^{3/2}/192^{1/4}$. There are $O(H^{4/3})$ pairs $(n,d)$. Summing

$$4^{\omega(t)}\left(H^{7/3}t^{-3/2}+H^{4/3}\right)$$

over $Y^{1/4}\ll t\le Y^{1/3}$ costs $\ll_\epsilon Y^\epsilon(H^{7/3}Y^{-1/8}+H^{4/3}Y^{1/3})$. Combining the three cases gives $O_\epsilon(Y^\epsilon(H^{7/3}Y^{-1/8}+H^{4/3}Y))$. Substitute $H=CX^{1/4}Y^{1/2}$ and sum the geometric bounds over dyadic index intervals through $Y$. The bounded indices obey the same bound directly. This proves the estimate.

## Check the local count directly

For $q\ge5$ and $q\nmid h$ there are exactly $4q^2-(\chi+3)q$ pairs modulo $q^2$ with $q^2\mid T$, where $\chi=1$ for $q\equiv1\bmod3$ and $\chi=-1$ otherwise. Divide the numerator by $h$ modulo $q^2$. Over the algebraic closure the reduced discriminant curve parametrizes cubics with double root $z$ and third root $z^{-2}$. Its trace and conjugate trace are $x=2z+z^{-2}$ and $y=2z^{-1}+z^2$. The repeated root is unique. At a split prime it satisfies $z^q=z$, and at an inert prime $z^q=z^{-1}$. Conversely every such nonzero $z$ gives a residue pair because the two trace coordinates are the two embeddings of the quadratic algebra. This gives $q-\chi$ points modulo $q$.

The derivative in $y$ of the discriminant $x^2y^2-4(x^3+y^3)+18xy-27$, multiplied by $z^5$, equals $-4(z^3-1)^3$. Exactly three points are singular. At each smooth point one nonzero partial derivative gives $q$ lifts. At each singular point both derivatives vanish and the triple roots $1,\zeta_3,\zeta_3^2$ give an exact integral trace lift, so all $q^2$ lifts work. This gives $(q-\chi-3)q+3q^2$.

If $q\mid h$ in the permitted denominator shapes, $q^2\mid h$ and $T\equiv U^2\bmod q^2$. The zero set of $U\bmod q$ is the origin at an inert prime and the union of two lines at a split prime. The respective counts modulo $q^2$ are $q^2$ and $(2q-1)q^2$. For example, $q=5$ gives 90 pairs when $h=1$ and 25 when $h=125$. Exhaustive integer counts agreed on 780,210 pairs at six primes and both denominator cases. Another 260 prime-power tests checked the four-class cover, and 2,401 factorizations exercised all three index cases. These are checks on ingredients of the written estimate. [Reproduce the checks](check-trace-index-sieve.py) · [Supporting Lean declarations](TraceIndexSieve.lean)

The next estimate must count inequivalent globally unramified markings whose representatives escape the enlarged bound and have the required prime splitting. The sieve discards a negligible set on the linear scale. It supplies no asymptotic for that remaining population.

## The endpoint using primitive traces

For $2\le Y\le X^{5/6}$ the stronger estimate is

$$B(X,Y)\ll_\epsilon
 X^{7/12}Y^{29/30+\epsilon}+
 \frac{X^{1/3}Y^{5/3}}{\log(2Y)}.$$

The logarithm applies to the entire second term, with no $Y^\epsilon$ in that term. For $Y=X^{2/5}$ the power of $X$ in the first term before $\epsilon$ is $97/100$. The second term is $O(X/\log(2X))$. More generally $Y=o(X^{2/5}(\log X)^{3/5})$ gives a negligible contribution on the linear scale.

At $q\ge5$ every residue root of $T$ usable by a primitive triple has multiplicity at most three as a root in $m$. For $q\nmid h$ the projection discriminant handles all but three slices. At $n=0$ the polynomial is $(m-3h)^3(m+h)$. At $n=3h$ it is $m^2(m^2-14hm+81h^2)$, whose quadratic has nonzero constant and discriminant $-128h^2$. Trace conjugation sends $(m,n)$ to $(m-n,-n)$ and handles the third slice. If $q\mid h$ and $q\nmid n$, the polynomial reduces to $(m^2-mn+n^2)^2$ and the quadratic has distinct roots over the algebraic closure. If $q$ divides both $h$ and $n$, primitivity forces $q\nmid m$ and $T$ is a unit. [Formal slice factorizations](TraceIndexSieve.lean)

For each usable integral $m$ at most three of the four integral algebraic roots reduce to its residue. Every other difference has valuation zero. In the cube-divisor case, $q^{6v_q(t)}\mid T$ therefore puts $m$ into at most four classes modulo $q^{2v_q(t)}$ at $q\ge5$. Write $t=ab$ with $a$ supported at 2 and 3 and $b$ coprime to 6. The previous four-root bound at 2 and 3 and the new bound elsewhere give a combined modulus $\gg a^{3/2}b^2$. For $T_0\ge1$,

$$\sum_{ab\ge T_0}\frac{4^{\omega(ab)}}{a^{3/2}b^2}\ll_\epsilon T_0^{-1+\epsilon}.$$

Indeed multiply the summand by $(ab/T_0)^{1-\epsilon}$, which is at least one for $0<\epsilon<1$. The sum over $a$ converges because it uses only two primes. The sum of $4^{\omega(b)}/b^{1+\epsilon}$ converges by its Euler product.

Repeat the three-case argument with $L=Y^{1/5}$. The large-prime estimate is $\ll H^{7/3}/L+H^{4/3}Y/\log(2Y)$ by the elementary prime-counting upper bound. The squarefree moduli still satisfy $s^2\le L^4=Y^{4/5}\le H$, using $Y\le X^{5/6}$. Their contribution is $\ll_\epsilon H^{7/3}L^{-1+\epsilon}$. In the final case $t^3\gg Y/L^2$ gives $t\gg Y^{1/5}$. Apply the convergent sum with this lower bound for $T_0$. The integer-interval endpoint errors in that case are $\ll_\epsilon H^{4/3}Y^{1/3+\epsilon}$, absorbed into $H^{4/3}Y/\log(2Y)$ upon taking $\epsilon$ small. Substituting $H=CX^{1/4}Y^{1/2}$ and summing over dyadic intervals proves the estimate. The enlarged numerical check also tests the finer primitive covers at primes 5 and 7 and both choices of $L$. [Reproduction](check-trace-index-sieve.py)
