# Which generator coordinates matter for Cohen–Lenstra frequencies?

For the full family of imaginary quadratic fields, I proved that small primitive generator coordinates can be discarded from the bounded test for any exact odd-primary group. At order three the logarithmic size of the coordinate concentrates at $1/4$, that of the least ideal norm at $1/2$, and that of its ramified part at zero. I also obtained the leading constant for the distinct fields whose least ideal in some exact order-$k$ class has a generator of conductor one for its $k$th power. The surviving class-count distribution remains open. [Exact group test](OddTorsionTraceProfiles.md) · [Earlier count at the smallest norm scale](CriticalTorsionNorms.md)

## Bounding the number of small coordinates

Let $-d$ be fundamental with $X<d\le2X$, and let $I$ be a primitive least-norm ideal representing a nonidentity class killed by a fixed odd $k\ge3$. Write $a=N(I)=rs$ with $r$ the norm of the ramified part and $s$ the norm of the split part. Choose a generator $\alpha$ of $I^k$. After dividing by the rational integer $r^{(k-1)/2}$, choose signs and conjugation so that

$$
\beta=\frac{\alpha}{r^{(k-1)/2}}=\frac{h+v\sqrt{-d}}{2},\qquad h,v>0.
$$

The integer $v$ is the coordinate in the integral basis after removing rational content. The conductor of $\mathbb Z[\alpha]$ in the full quadratic ring is the **raw coordinate** $y=r^{(k-1)/2}v$. Indeed the discriminant of $1,\alpha$ is $-dy^2$.

Let $B_k(X,V)$ count inverse pairs of these classes with $v\le V$ for $V\ge1$. Then

$$
B_k(X,V)\ll_k \log(2V)
\left(\sqrt X\,V\log(2X)+X^{1/2+1/k}V^{2/k}\right).
\tag{1}
$$

This counts individual marks. It bounds the number of fields containing even one discarded mark.

Here are the details of the estimate. Put $H=rs^k$. The norm equation is $h^2+d v^2=4H$, with $r\mid h$ and $\gcd(v,rs)=1$. Write $h=ru$. For fixed $r,s,v$, the difference of the square roots at the interval endpoints bounds the length of the possible interval for $u$ by $O(Xv^2/(r\sqrt H))$. Modulo $v^2$ one has $u^2\equiv 4s^k/r$. There are $O(2^{\omega(v)})$ possible residues, including the prime two. Thus the number of $u$ is

$$
\ll 2^{\omega(v)}\left(1+\frac{X}{r\sqrt H}\right).
$$

Each tuple determines the field and the oriented ideal up to the two inverse choices. The interval and congruence bounds and the reconstruction are proved for the full family in the earlier norm estimate. [Trace parameterization and the calculation at two](SmallNormFieldBound.md)

Now retain the cutoff $v\le Y=\min(V,2\sqrt{H/X})$. For $Y\ge1$, $\sum_{v\le Y}2^{\omega(v)}\le Y(1+\log Y)$, by summing squarefree divisors first. The contribution of the constant term over $rs\le \sqrt{2X/3}$ is $O(V\log(2V)\sqrt X\log(2X))$. For the other term, after removing $\log(2V)$, bound the summand at $r,s$ by a constant times

$$
\min\left(\frac{\sqrt X}{r},\frac{VX}{r^{3/2}s^{k/2}}\right).
$$

Split the sum over $s$ at $(XV^2/r)^{1/k}$. This is at least one in our range. Both pieces sum to $O_k(X^{1/2+1/k}V^{2/k}/r^{1+1/k})$. The sum over $r$ converges. This proves (1).

## Consequences for the exact target

Put $\gamma_k=\min(1/2,(k-2)/4)$. For each fixed $0<\delta<\gamma_k$, taking $V=X^{\gamma_k-\delta}$ in (1) gives $O_{k,\delta}(X^{1-\eta})$ marks for some $\eta>0$. The two powers before logarithms are $1/2+\gamma_k-\delta$ and $1/2+1/k+2(\gamma_k-\delta)/k$, both strictly below one. For each $k=p^j$ in the bounded test for a fixed group $G$, count only marks with $v>X^{\gamma_k-\delta}$, using $\delta<\min_j\gamma_{p^j}$. Unless a field contains a discarded mark, every tested kernel size remains exact. A union bound over the finitely many levels gives an error $O_{p,G,\delta}(X^{-\eta'})$ in the **frequency** for some $\eta'>0$. The same limit therefore suffices and is necessary for the original statement. Passing between dyadic intervals and the usual cutoff uses geometric summation. The estimate controls bounded indicators even in fields with large class group rank.

Equivalently one can use the fieldwise threshold $v>d^{\gamma_k-\delta}$ in the usual sample $d\le X$. Replacing the dyadic $X$ by $d$ changes the threshold by a bounded factor and gives the same exceptional-set estimate.

At $k=3$, one always has $rv\le 2a^{3/2}/\sqrt d\ll X^{1/4}$. Outside the exceptional marks in (1), $v>X^{1/4-\delta}$, hence $r\ll X^\delta$ and $a\gg X^{1/2-2\delta/3}$. Davenport and Heilbronn's theorem gives asymptotically one nonidentity 3-torsion element per field on average, so the total number of inverse pairs is asymptotic to half the number of fields. It follows that for a uniformly sampled such marked pair the vector

$$
\frac{(\log v,\log a,\log r)}{\log X}\ \longrightarrow\
(1/4,1/2,0)
$$

in probability. A marked field can still have other independent classes. The unbounded two-generator moment weights fields by their number of ordered independent pairs, for which a separate pair estimate is needed. [Davenport–Heilbronn theorem in Bhargava, Shankar and Tsimerman](https://arxiv.org/abs/1005.0672) · [Two-generator estimate](CubicPairDivisorCount.md)

## Distinct fields with raw conductor one

For every fixed odd $k\ge3$, let $F_k^{(1)}(X)$ count the distinct fields in this dyadic interval with an exact order-$k$ class for which the $k$th power of its least-norm ideal has $y=1$. Write

$$
L=\frac58\prod_{\ell>2\ {\rm prime}}(1-2/\ell^2+1/\ell^3),\quad
w_k=\frac12+\frac1k,\quad
V_k(\infty)=\frac{4^{-1/k}}{2k}
\,\mathrm B\left(\frac12-\frac1k,\frac12\right)
\frac{2^{w_k}-1}{w_k}.
$$

Here $\mathrm B$ is Euler's beta function. I obtain

$$
F_k^{(1)}(X)=L\,V_k(\infty)X^{w_k}
+O_k\!\left(\frac{X^{w_k}}{(\log X)^{1/2-1/k}}\right).
\tag{2}
$$

For fixed $c>4^{-1/k}$ the limiting fraction of these fields having a conductor-one mark of norm at most $cX^{1/k}$ is $V_k(c)/V_k(\infty)$. The integral for $V_k(c)$ from the earlier critical count applies for any fixed $c$ when conductor one is explicitly required. For any $V\ge1$ fixed, (1) and (2) also show that the number of distinct fields with **primitive** coordinate at most $V$ has order of magnitude $X^{w_k}$. Evaluating the local product through 100,000 gives approximate leading coefficients $0.307342,0.131874,0.087582$ at $k=3,5,7$, respectively. The relative omitted local factor is bounded by $2/100000$.

To prove (2), put $A=X^{1/k}$ and first cap $a$ at $CA$, where $C=(\log X)^{1/k}$. With $y=1$ the trace equation is $d=4a^k-x^2$. The squarefree sieve, its two-adic factor, and the distinct-field argument from the critical count apply. In this range $4a^2<d$ for large $X$, so a parameter giving a fundamental discriminant gives a least ideal. Its class has exact order $k$ since, for any proper divisor $j$ of $k$, $a^j\le X^{1/3}(\log X)^{1/3}<d/4$. A principal generator of smaller norm would have to be rational, which is impossible for this ideal. [Parameterization and squarefree sieve](CriticalTorsionNorms.md)

For uniformity in $C$, the box sides are now $O(CA)$ and $O(C^{k/2}\sqrt X)$. The cutoff for an omitted prime square is still $\sqrt{2X}$ since $d\le2X$. With prime cutoff a sufficiently small constant times $\log X$, the large-square bound and the product tail cost $O_k(X^{w_k}C^{1+k/2}/\log X)$. The monotone-boundary error with period at most $X^{1/(2k)}$ is smaller. Two different marks of norms at most $CA$ with $y=1$ in one field obey $(x-u)(x+u)=4(a^k-b^k)\ne0$. For each pair $a,b$ this gives $O_{k,\epsilon}(X^\epsilon)$ trace pairs. The total excess in counting fields is $O_{k,\epsilon}((CA)^2X^\epsilon)$.

For $a>CA$ and $a\le\sqrt{2X/3}$, the interval for $x$ has length $O_k(X/a^{k/2})$ for large $X$. Even allowing all positive integer traces gives $O_k(\sqrt X+X^{w_k}C^{1-k/2})$ extra marks. The tail in the area integral has the same $C^{1-k/2}$ decay. The chosen $C$ balances the two logarithmic errors and proves (2). To evaluate the area, integrate $1/(2\sqrt{4u^k-t})$ first over $u>(t/4)^{1/k}$, then over $1\le t\le2$. Substitution gives the beta function above. The local splitting probabilities for any fixed finite list of primes remain those in the critical count, by the same periodic-box and tail estimates. [Local probabilities](CriticalTorsionNorms.md)

## Checks

I tracked the change-of-basis coefficients in Gauss reduction. When the reduced power is principal, this recovers the integer $v$. The resulting generators satisfied the exact norm equation in four complete intervals, including 35 marks with a ramified prime in the input norm in the order-dividing-nine run. In the intervals starting at 4,000 and 12,000 for $k=3$, two independent computations found respectively 170 and 447 distinct fields with raw conductor one. At $k=5,X=4000$ the count was 39. At $k=3,X=1048576$ the trace count found 22,005 distinct fields from 23,055 marks. The local product and beta integral are numerically reproducible in the same program. [Trace enumeration and independent beta-function check](check-critical-torsion-norms.gp) · [Coordinate recovery by basis changes](check-odd-power-profiles.gp)

Syxtek (GitHub **Atlascassiel**). Hough's work motivated the norm parameterization. I used the full-discriminant congruence bound, the new coordinate cutoff, and the squarefree sieve to obtain these estimates.
