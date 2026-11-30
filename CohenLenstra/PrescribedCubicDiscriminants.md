# A specified prime class in many imaginary quadratic fields

Fix disjoint finite sets of rational primes $I$ and $Z$. For each $\epsilon>0$ and all sufficiently large $X$, I obtain at least $c_{I,Z,\epsilon}X^{9/10-\epsilon}$ **distinct** imaginary quadratic fields with absolute discriminant between $X/2$ and $X$ and the following property. All the specified primes split in the quadratic field. There is a surjection from its ideal class group onto $C_3$ under which the primes above $I$ have nonzero image and those above $Z$ have zero image. Choosing the other prime above a split rational prime negates its image and preserves these requirements.

For example, I can require a prime above 5 to remain a noncube after inverting the primes above 7 and 13. In these fields its ideal class has order divisible by three. Its full order is at least $\log(|D|/4)/\log 5$. Indeed if $P^n=(\alpha)$, then $\alpha$ is nonrational since the conjugate prime does not divide $P^n$. Writing $\alpha=(a+b\sqrt D)/2$ gives $5^n=N(\alpha)\ge |D|/4$. This last inequality bounds the full order, and the 3-primary part could have order three. Additional fixed primes at least five may be required to ramify. Thus one may also impose any fixed lower bound on the 2-rank by genus theory.

Heath-Brown proved the $9/10-\epsilon$ exponent for divisibility of the quadratic class number by three. I use his collision estimate and choose polynomials whose local splitting certifies the specified quotient. The construction does not identify the entire 3-Sylow group of each field. [Heath-Brown, original paper](https://ora.ox.ac.uk/objects/uuid:85ab5972-52fe-4570-bbc4-9250fa1acee7) · [Author’s correction concerning real quadratic fields](https://arxiv.org/pdf/1009.4630) · [Hasse correspondence and field discriminants](https://arxiv.org/pdf/2107.12819)

For at most $k$ prescribed primes the same lower bound is uniform when their product is at most $X^{4/5-\delta}$, for any fixed $k$ and $0<\delta<4/5$. The section on uniform prime prescriptions proves this stronger form.

## Choose the cubic and its local behavior

Use $f(z)=z^3-uz+v$ and $A=27v^2-4u^3>0$. Look for a prime $t\ge5$ with $t\nmid u$ and a squarefree positive integer $d$ such that $A=c t^2d$. Here $c=1$ unless 2 is prescribed to split completely in the cubic, in which case $c=4$.

- For $c=1$, take $u,v$ odd. The polynomial is irreducible modulo 2 and $d\equiv3\bmod4$.
- For $c=4$, take $u\equiv1$ and $v\equiv0\bmod16$. Hensel's lemma at $0,1,-1$ gives three distinct roots in $\mathbf Q_2$. At the odd roots the derivative has 2-adic valuation one and the roots remain in the two different odd classes modulo four. At the even root the derivative is a unit. Here $v_2(A)=2$ and $d\equiv7\bmod8$.
- At 3, $u\equiv1$ works with $v\equiv0$ for total splitting and $v\equiv1$ for inertia. In either case $3\nmid A$. At an odd prime $q\ge5$, the polynomial $z^3-z$ gives three distinct roots. A trace-zero element of $\mathbf F_{q^3}$ outside $\mathbf F_q$ has a monic irreducible depressed cubic as its minimal polynomial. These give residue classes for either required type.
- To impose extra ramification at $\ell\ge5$, take $u\equiv3$ and $v\equiv2+\ell\bmod\ell^2$. Then $v_\ell(A)=1$. If there is no prescribed inert prime and 2 is totally split, choose an extra inert prime away from the finite list. This guarantees irreducibility over $\mathbf Q$ in every case.

Combine these conditions by the Chinese remainder theorem. Since $d$ is squarefree and $-d\equiv1\bmod4$, $-d$ is fundamental. The cubic field has discriminant exactly $-d$. At primes outside $2t$ this follows from the polynomial discriminant $-c t^2d$ having valuation at most one. The local algebra at 2 is unramified. At $t$ a triple root would force $t\mid u$ since $t>3$ and the quadratic coefficient is zero. Total ramification is therefore impossible. A tame cubic algebra there has discriminant exponent zero or one, with the same parity as the polynomial discriminant. This proves the assertion even when $t\mid d$. Hasse's correspondence now gives an unramified cyclic cubic extension of $\mathbf Q(\sqrt{-d})$. Its character has the asserted prime values by Frobenius. [Hasse correspondence](https://arxiv.org/pdf/2107.12819) · [Prime ideals inverted in quadratic class groups](https://arxiv.org/abs/1701.02834)

## Count polynomial representations with squarefree quotient

Write $H$ for the size parameter and set $T=H^{1/10}$, $U=H^{2/5}$ and $V=H^{3/5}$. Take $t,u,v$ in the intervals $[T,1.01T]$, $[U,1.01U]$ and $[V,1.01V]$ respectively, with $t$ prime. Then $22H/c<d<24H/c$. Taking $H=cX/24$ puts all the fields in the stated interval.

Choose a large fixed $W$, and include $2,3$, the specified local conditions and all primes at most $W$ in one fixed congruence modulus $L$. At otherwise unused primes $5\le p\le W$, take $u\equiv1,v\equiv0\bmod p$. These choices and the preceding conditions prevent $p^2\mid d$ for every $p\mid L$. For large $H$, each eligible $t$ is coprime to $L$. Among the $u$ in its prescribed progression, a proportion tending uniformly to one half makes $4u^3/27$ a nonzero square modulo $t$. This follows by counting complete blocks modulo $t$, since $U/(Lt)\to\infty$. For each such $u$ there are two classes for $v$ modulo $t^2$, by Hensel's lemma. Since $V/(Lt^2)\to\infty$, the number before the remaining squarefree conditions is bounded below by a positive absolute constant times $UV/(L^2T\log T)$. The fixed interval lengths enter that constant.

Here are the losses. Put $B=H^{1/3}$. For $W<p\le B$, $p\nmid Lt$, and $p\nmid u$, there are at most two roots for $v$ modulo $p^2$. Combine these with the at most two roots modulo $t^2$ and the fixed class modulo $L$. The total loss is at most
$$
 O\left(\frac{UV}{L^2T\log T}\sum_{p>W}p^{-2}\right)+O_L(TUB).
$$
For $p\mid u$ and $p^2\mid A$, one has $p\mid v$. For each $t,p$ there are $O(U/(Lp)+1)$ possibilities for $u$ and $O(V/(Lt^2p)+1)$ for $v$ after the other conditions. The main loss has the same summable bound. The extra terms are $O_L(T(U+V/T^2)\log H+TB)$. The absolute constants on the summable losses are independent of $W,L$, since only one fixed class per variable modulo $L$ was used. For $p=t$, divisibility $t^2\mid d$ requires one of at most two classes modulo $t^4$. The loss is $O_L(TU(V/T^4+1))$. Choose $W$ so that the summable losses take less than half the initial lower bound.

For $p>B$ write $d=kp^2$. Then $k\ll H/B^2$ and
$$
(27v)^2-27ck(tp)^2=108u^3.
$$
For each $u,k$ the number of possibilities is $O_\eta(H^\eta)$ for any fixed $\eta>0$. In the real quadratic field generated by $\sqrt{27ck}$ the indicated algebraic integer generates an integral ideal of norm $108u^3$. The number of such ideals is at most the divisor function of that integer. Generators of one ideal differ by units. Both conjugates are polynomially bounded in $H$ and their product is a nonzero integer, so their logarithms range over an interval of length $O(\log H)$. The least real quadratic unit greater than one is at least the golden ratio. This gives $O(\log H)$ possible unit multiples per ideal. If $27ck$ is a square, factor the equation over $\mathbf Z$ and count ordinary divisors instead. Recovering $p,t$ from their product costs another divisor bound. Thus the large-prime loss is $O_\eta(UH^{1+\eta}/B^2)$. All the power-saving errors above are $o(H^{9/10}/\log H)$ for sufficiently small $\eta$. The number $S_1$ of retained triples is consequently $\gg_L H^{9/10}/\log H$.

## Distinct quadratic fields

Let $R(d)$ count the retained triples over $d$, and $S_2=\sum_d R(d)(R(d)-1)$. Distinct triples need not give distinct discriminants. To bound these collisions, set $m=12u,n=108v$. The identity
$$m^3-n^2=432(4u^3-27v^2)=-432ct^2d$$
puts each pair counted by $S_2$ among the solutions of equation (7) in Heath-Brown's paper. Here are the assumptions in that estimate. The variables $m,n,t$ are positive, of respective sizes $M\asymp T^{2/3}H^{1/3}$, $N\asymp TH^{1/2}$ and $T$. The $t_i$ are primes, $t_i\nmid m_i$, and $t_i^2\mid m_i^3-n_i^2$. The common quotient may have either sign in the collision argument. The congruences modulo 18 in the original lower-bound construction are not used for this upper bound.

In detail, when $t_1=t_2$, factoring $n_1^2-n_2^2=m_1^3-m_2^3\ne0$ bounds that part by $O_\eta(M^{2+\eta})$. When the two primes differ, $h=t_2n_1+t_1n_2$ is positive, is $O(TN)$, and is coprime to $t_1t_2$. Equation (7) gives $t_2^2m_1^3\equiv h^2\bmod t_1$, its counterpart modulo $t_2$, and $t_2^2m_1^3\equiv t_1^2m_2^3\bmod h$. These are precisely the lattice conditions (9)–(13) in his argument. His successive-minima and short-vector estimates following (16) yield, allowing $H^\eta$ for divisor bounds,
$$
S_2\ll_\eta H^\eta\left(T^{4/3}H^{2/3}+T^4H^{1/2}
               +T^{8/3}H^{7/12}+T^{5/3}H^{1/3}\right).
$$
Changing fixed positive box constants preserves the estimates. At $T=H^{1/10}$ the four exponents are $4/5,9/10,17/20,1/2$. Cauchy–Schwarz now gives $\#\{d:R(d)>0\}\ge S_1^2/(S_1+S_2)\gg_\epsilon H^{9/10-\epsilon}$. Each positive squarefree $d$ gives a different field. [Heath-Brown, equations (7)–(16) and final collision estimate](https://www.researchgate.net/publication/254388033_Quadratic_Class_Numbers_Divisible_by_3) · [Lean identities and distinct-value bound](CubicDiscriminantFibers.lean)

## Uniform prime prescriptions

The constant in the field count can also be made independent of the specified primes. Fix an integer $k\ge1$, $0<\delta<4/5$ and $\epsilon>0$. For every sufficiently large $X$, choose at most $k$ distinct primes with product at most $X^{4/5-\delta}$. Prescribe each to be totally split or inert in the cubic. There are at least $c_{k,\delta,\epsilon} X^{9/10-\epsilon}$ distinct quadratic fields in $(X/2,X]$ whose unramified cyclic cubic quotient realizes all the prescriptions. In particular this works for **every** individual prime up to $X^{4/5-\delta}$. The fields may depend on the prime. Any extra ramified primes in this version are fixed and enter the constant.

Here is the local estimate that removes the dependence on the prescribed modulus. For a prime $q\ge11$ and $q\nmid u$, let $R(v)$ count the roots of $z^3-uz+v$ modulo $q$. Let $\chi$ be the quadratic character including $\chi(0)=0$, and $\Delta_v=4u^3-27v^2$. The exact indicators for inert and totally split are
$$
 w_3(v)=\frac{2-R(v)+\chi(\Delta_v)}3,\qquad
 w_{111}(v)=\frac{-1+2R(v)+\chi(\Delta_v)-3\,1_{\Delta_v=0}}6 .
$$
To count their means, put $b=1+\chi(3u)$. This is the number of ramified values of $v$. Ordered pairs of distinct roots of the same cubic satisfy $x^2+xy+y^2=u$. The conic has $q-\chi(-3)$ points by the norm map of the split or nonsplit quadratic algebra. Its diagonal contains $b$ points. Each ramified value contributes two ordered pairs of distinct roots. Consequently
$$
 \sum_v w_{111}(v)=\frac{q-\chi(-3)-3b}{6},\qquad
 \sum_v w_3(v)=\frac{q-\chi(-3)}3 .
$$
Each mean is bounded below by an absolute positive constant for $q\ge11$.

For $h\not\equiv0\bmod q$, the additive Fourier transform of $R(v)$ is $\sum_x e_q(h(ux-x^3))$, where $e_q(z)=\exp(2\pi i z/q)$. The transform of $\chi(\Delta_v)$ is
$$
 \chi(-27)\sum_{j\ne0}e_q\!\left(4u^3j+\frac{h^2}{108j}\right).
$$
Indeed expand the quadratic character using its Gauss sum and complete the square in $v$. Weil's cubic additive bound and his Kloosterman bound each give absolute value at most $2\sqrt q$. There are at most two ramified values. Thus each local indicator has nonzero Fourier coefficients $O(\sqrt q)$, uniformly in the prime, $u$ and the chosen type. [André Weil, *On Some Exponential Sums*](https://doi.org/10.1073/pnas.34.5.204)

Let $Q$ be the product of the prescribed primes above the fixed wheel cutoff $W$. The Chinese remainder theorem gives the product of their means as the mean of the joint indicator. Its Fourier coefficient of frequency $h$ is $O_k(\sqrt{Q\gcd(h,Q)})$. On any interval of $M$ successive terms in a progression with step coprime to $Q$, the count is
$$
 M\prod_{q\mid Q}\frac1q\sum_{v\bmod q}w_q(v)
     +O_k(\sqrt Q\log(2Q)).
$$
For the remainder, divide the completed Fourier sum by $Q$ and bound the geometric progression by $O(Q/\min(h,Q-h))$. After permuting frequencies by the invertible step, $\sum_{1\le h\le Q/2}\sqrt{\gcd(h,Q)}/h\ll_k\log(2Q)$ follows by summing over divisors of $Q$. For $Q=1$ the count on a progression is exact.

In the squarefree sieve above, omit the at most $k$ primes $t$ dividing $Q$ and omit $u$ divisible by any prime in $Q$. For each other $t$ the last omission removes at most $k(U/(LW)+1)$ possibilities from the required fixed progression. For each remaining $u,t$ and each permitted root modulo $t^2$, the $v$ progression has length $\asymp H^{2/5}/L$. The completed estimate gives a positive fraction, uniformly whenever $Q\le X^{4/5-\delta}$. The imposed primes at or below $W$ are already in the fixed wheel. If needed choose one extra fixed inert prime outside the list to guarantee irreducibility. One may choose it among any fixed $k+1$ candidates, enlarged beforehand to avoid the fixed ramified primes. First choose $W$ large enough in terms of $k$ that the omitted $u$ and the square-divisibility losses leave a positive fraction. The square-divisibility upper bounds ignore the added conditions at $Q$ entirely. Their constants at the leading scale are independent of $L,W,Q$. The exponent and the collision bound are unchanged. This proves uniformity.

I checked the two indicator formulas at 121,104 parameter pairs for primes through 113. All 1,560 local totals matched the exact formulas. At primes through 29 I also factored the polynomials independently. At 417 choices of $(q,u,h)$ I evaluated the cubic sum, Kloosterman sum, and both Fourier transforms to 50 decimal digits, comparing at tolerance $10^{-35}$. In narrow boxes with prime $t$ from 11 to 37, enforcing inert 5 and totally split 7 left 9,784 different squarefree discriminants, with no repeated values in this sample. I recomputed 114 field discriminants directly. [Reproduce both tests](check-cubic-prime-windows.gp)

## Arithmetic checks

PARI checked all retained irreducible polynomials with $5\le t\le19$ prime, $1\le u\le95$ and $1\le v\le520$ in the two specified 2-adic families. It found 365 representations of 358 discriminants, with 14 ordered collisions. In 45 representations $t$ also divided $d$. Every field discriminant was $-d$. Independent certified quadratic class groups reproduced the cubic splitting pattern in 65 cases covering the observed local configurations. The test uses a rectangular finite sample and checks the field identities, not the asymptotic.

For $z^3-13z+159$ the polynomial discriminant is $-7^2\cdot13751$ and the field discriminant is $-13751$. The cubic types at $2,3,5,7$ are inert, totally split, inert, totally split. The quadratic class group is cyclic of order 171. The inert prime 5 gives a generator in the quotient of order three. [Run the PARI check](check-prescribed-discriminants.gp) · [Companion unweighted field count and fixed-prime dichotomy](PrescribedCubicClasses.md)

Syxtek (GitHub **Atlascassiel**), working with Codex. The original exponent and lattice estimates are Heath-Brown's. The class-field correspondence is Hasse's. The prescribed prime values, local polynomial choices, and use of the collision estimate for this family are the argument presented here. The limiting frequency of each full Sylow group remains open.
