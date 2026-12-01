# The first inert prime in cubic fields of negative fundamental discriminant

Let $F$ range over cubic fields of negative fundamental discriminant, up to isomorphism, ordered by absolute discriminant. Write $Q(F)$ for the smallest rational prime inert in $F$. I obtain the following unconditional limits for its ordinary mean and second moment.

| Statistic | Limiting value | Observed through 200,000 |
|---|---:|---:|
| Mean of $Q$ | 8.06028616059406… | $164466/25009=6.57627\ldots$ |
| Mean of $Q^2$ | 136.85111905547904… | $1964946/25009=78.56955\ldots$ |

The local counting theorem gives a distribution for each fixed first prime. Passing to the unbounded moments also requires controlling rare quadratic discriminants that support several cubic fields. The argument below treats this multiplicity explicitly. These are cubic-field averages. The [full-group reconstruction](FirstInertPrimes.md) explains the additional correlations needed when each quadratic discriminant receives one vote.

## The two local laws

Let $A=3/(2\pi^2)$ and let $B<0$ be the coefficient of $X^{5/6}$ in the count of negative-fundamental-discriminant cubic fields. At a prime $q$ put
$$a_q=\frac{q}{3(q+1)},\qquad t=q^{-1/3},\qquad
\Delta=(1+t)(1+t^2)+t^3(1+t)^2,\qquad b_q=\frac{1+t^3}{3\Delta}.$$
For $z=a,b$, put $S_z(y)=\prod_{q\le y}(1-z_q)$ and $P_z(q)=z_q\prod_{\ell<q}(1-z_\ell)$. Both $P_a$ and $P_b$ sum to one since their hazards tend to $1/3$.

Bhargava, Taniguchi and Thorne's Theorem 1.3 and Table 1 apply with no totally ramified primes. This condition is equivalent to fundamental discriminant by the Hasse correspondence. The primary normalizing factor at $q$ is $q(q+1)/(q^2+q+1)$ and the unrestricted inert mass is $q^2/(3(q^2+q+1))$. For the secondary term, the three unramified masses after a common factor sum to $(1+t)(1+t^2)$. The partially ramified mass is $t^3(1+t)^2$ and the inert mass is $(1+t^3)/3$. This gives the two displayed hazards, including at 2 and 3. The sign of $B$ comes from $\zeta(1/3)<0$ and positive local factors. [Bhargava, Taniguchi and Thorne, Theorem 1.3 and Table 1](https://arxiv.org/pdf/2107.12819) · [Klagsbrun, Proposition 2.1](https://arxiv.org/pdf/1701.02834)

Write $M_X(q)$ for the number with $Q(F)=q$. Specify a noninert allowed type at every smaller prime, and the inert type at $q$. The ordinary specification at every other prime costs one in the error. The table gives an error factor at most $\ell^{2/3}$ at each specified prime. With $\vartheta(y)=\sum_{q\le y}\log q$ the result is
$$M_X(q)=AXP_a(q)+BX^{5/6}P_b(q)
       +O_\epsilon\!\left(X^{2/3+\epsilon}\exp(2\vartheta(q)/3)\right).$$
The same formula for $M_X(>y)$ has $S_a(y),S_b(y)$ and $\vartheta(y)$ in place of $P_a(q),P_b(q)$ and $\vartheta(q)$. Using $X+1$ handles an inclusive integer cutoff. Both terms are resolved uniformly up to $y\le(1/4-\delta)\log X$ for fixed $0<\delta<1/4$. Indeed $\vartheta(y)\sim y$ and the local products in this range are $X^{-o(1)}$ or larger.

The secondary law assigns a smaller inert probability at every prime. In fact $b_q/a_q=(1+t^3)^2/\Delta$ and
$$\Delta-(1+t^3)^2=t+t^2+2t^4+t^5(1-t)>0.$$
Thus $S_b(y)>S_a(y)$ for $y\ge2$. Dividing by the full count, the secondary correction to the survival probability at fixed $y$ is $(B/A)X^{-1/6}(S_b(y)-S_a(y))$, which is negative. The correction to the mass at an individual prime changes sign between 7 and 11. Exact intervals give $P_b(q)<P_a(q)$ at $2,3,5,7$ and $P_b(11)>P_a(11)$. To see that it stays above after 11, the sign of the derivative of $(1+t^3)^2/\Delta$ in $t$ is the sign of
$$-1-2t-3t^3-t^4+6t^5+4t^6+t^7.$$
For $0\le t\le1/2$ its three positive terms sum to at most $33/128$. Hence $b_q/a_q$ increases with $q\ge11$, as does the ratio of preceding survival products. [Integer interval check](check-first-inert-law.py) · [Lean polynomial identity and inequality](FirstInertPrimes.lean)

## A bound for every individual quadratic discriminant

Put $d=|D|$ and $\gamma=39/80$. Every nontrivial odd prime-order class character of the imaginary quadratic field is nontrivial on a prime ideal above a split rational prime
$$q\ll_\epsilon d^{\gamma+\epsilon}.$$
Consequently the classes of the split primes through this common bound generate the entire odd-order part after projection to it. The constant is ineffective through Siegel's lower bound.

To prove this choose a fixed smooth nonnegative weight $W$ supported in $(1/2,1)$, of positive integral. For a class character $\psi$, apply Mellin inversion to the sum over integral ideals of $\psi(\mathfrak a)W(N\mathfrak a/y)$. Shift from $\Re s>1$ to $1/2$. The ideal class $L$-function has a pole only for the trivial character, with residue $L_D=L(1,\chi_D)$. Nordentoft's Corollary 1.10 gives the critical-line discriminant exponent $39/160$ when $|t|\le d^{3/74}$. Beyond that threshold the other branch of the corollary bounds the excess factor $d^{1/160}$ by a power of $1+|t|$. The smooth Mellin transform decays faster than every such power. The result for every character is
$$ {\bf1}_{\psi=1}\,y L_D\int W(u)\,du+
 O_{\epsilon,W}(y^{1/2}d^{39/160+\epsilon}).$$
If every prime ideal through norm $y$ is in the kernel, the twisted and trivial sums coincide. At $y=d^{39/80+\delta}$ the main term dominates the two errors by $L_D\gg_\epsilon d^{-\epsilon}$, on choosing $\epsilon$ small in terms of $\delta$. An inert rational prime gives a principal ideal, and a ramified prime has class of order at most two. This gives the required split prime. It applies to all prime orders simultaneously because the analytic estimate is uniform in the character. [Nordentoft, Corollary 1.10](https://arxiv.org/pdf/1903.03932) · [Duke, Friedlander and Iwaniec on the ideal class series, residue and Siegel bound](https://www.math.ucla.edu/~wdduke/preprints/classgroup.pdf)

## Controlling many cubic fields over one exceptional quadratic field

Let $T_D(z)$ count the cubics of discriminant $D$ with $Q(F)>z$. Write $H_z$ for the subgroup of the quadratic class group generated by prime ideals over rational primes at most $z$, including ramified primes. Remaining cubic characters factor through $\mathrm{Cl}(K)/H_z$, so $T_D(z)\le h(D)/|H_z|$. The pointwise result of Ellenberg and Venkatesh also gives $T_D(0)\ll_\epsilon d^{1/3+\epsilon}$. [Ellenberg and Venkatesh, Proposition 2](https://www.math.ias.edu/~akshay/research/sch.pdf)

For fixed $\eta>0$ and $d^{5/16+\eta}\le z<\sqrt d/2$, I use $T_D(z)\ll_\eta\sqrt d/z$. Here is a derivation. Primitive integral ideals are ideals indivisible by $(n)$ for integers $n>1$. Distinct primitive ideals of norm at most $z$ give different ideal classes. If $I,J$ have the same class, then $I\bar J=(\alpha)$. When $N(I)N(J)<d/4$ the imaginary quadratic norm formula forces $\alpha$ to be a rational integer. This makes $I$ a rational multiple of $J$, so primitivity gives equality. Every one of these ideal classes lies in $H_z$.

The Dirichlet series for their count $P_D(z)$ is $\zeta_K(s)/\zeta(2s)$. Its coefficients are the convolution of $\mu^2$ with $\chi_D$. Put $K_0=d^{5/16+\eta/2}$. For the character variable up to $K_0$, sum $\mu^2(m)$ through $z/n$ using $u/\zeta(2)+O(\sqrt u)$. For the complementary range interchange the two sums and bound the character sums on $K_0<n\le z/m$ for $m\le z/K_0$. The Burgess bound with $r=4$ is $O_\epsilon(T^{3/4}d^{5/64+\epsilon})$ for an interval of length $T$. The odd part of a fundamental conductor is squarefree. In the even case split into residue classes modulo eight and apply the shifted-interval estimate for the odd part. The bounded pure powers of two cause no asymptotic exception. Partial summation gives the same tail estimate in extending $\sum_{n\le K_0}\chi_D(n)/n$ to $L_D$. Altogether
$$P_D(z)/z=L_D/\zeta(2)+
 O_\epsilon\!\left(\sqrt{K_0/z}+d^{5/64+\epsilon}K_0^{-1/4}\right).$$
Both errors save a power of $d$ in the stated range. Siegel's lower bound gives $P_D(z)\gg z L_D$. Use the class number formula $h(D)=w_K\sqrt d\,L_D/(2\pi)$ to obtain the claimed bound for $T_D(z)$. [Burgess bound and its cubefree hypothesis](https://personal.math.ubc.ca/~gerg/papers/downloads/EBICM.pdf) · [Earlier primitive-ideal calculation](PrimitiveIdealClassCertificates.md)

Integrate $s z^{s-1}T_D(z)$ from zero to the pointwise cutoff. For fixed $s>0$ and arbitrarily small $\epsilon>0$ the result is
$$\sum_{F:\,\mathrm{disc}(F)=D}Q(F)^s\ll_{s,\epsilon}
 d^{1/3+5s/16+\epsilon}
 + d^{1/2+\gamma\max(s-1,0)+\epsilon}.$$
Use the torsion bound through $d^{5/16+\eta}$ and the index bound after that. The upper integration limit is $O_\eta(d^{\gamma+\eta})<\sqrt d/2$ for large $d$ and small $\eta$. Choose $\eta$ in terms of the requested $\epsilon$. The logarithm at $s=1$ is absorbed. Both exponents are strictly below one for $0<s<79/39$.

## Passing to unbounded moments

Lemke Oliver and Smith's exceptional-field bound and averaged Chebotarev theorem imply that every cubic field in this family has $Q(F)\le(\log(2X))^{C_\epsilon}$, apart from fields whose quadratic resolvent or normal closure is exceptional. The normal closure is an $S_3$-extension of absolute discriminant $d^3$. Its only nontrivial Galois subfields over $\mathbf Q$ are itself and the quadratic resolvent. Chebotarev applied to the conjugacy class of 3-cycles supplies the inert prime. Given any prescribed $\epsilon>0$, their exceptional parameter can be chosen so that there are $O_\epsilon(X^\epsilon)$ exceptional quadratic fields and $O_\epsilon(X^\epsilon)$ exceptional normal closures under these bounds. [Lemke Oliver and Smith, Definition 1.8, Theorem 1.9 and Proposition 1.10](https://arxiv.org/html/2405.08383v1)

Each exceptional normal closure gives one cubic isomorphism class, of weight $O_\epsilon(X^{\gamma s+\epsilon})$. Each exceptional quadratic field contributes the preceding **sum over its entire cubic fiber**. For $s<79/39$ choose $\epsilon$ small so both exceptional contributions together are $O_s(X^{1-c_s})$ for some $c_s>0$.

Use the cutoff $y=c\log X$, with any fixed $0<c<1/4$. In the good fields the weight beyond this cutoff is bounded by a power of $\log X$ times $M_X(>y)$. The prime number theorem gives
$$S_a(y)=\exp\!\left(-(\log(3/2)+o(1))\,y/\log y\right).$$
The corresponding secondary contribution and the uniform counting error save a power of $X$ relative to the whole family, even after multiplying by the polylogarithmic weight. Sum the local formula below $y$. The limiting model tail is bounded by $S_a(y)$ times a polynomial in $y$, using $a_q\ge2/9$ and the polynomial growth of the $n$th prime. It follows that, for every fixed $0<s<79/39$,
$$\frac{\sum_F Q(F)^s}{\#\{F\}}\longrightarrow\sum_q q^s P_a(q).$$
The difference is $O_s(\exp(-c'_s\log X/\log\log X))$ for some $c'_s>0$. This gives both ordinary moments in the opening table. For a moment truncated at $c\log X$, summing the local counts also resolves the $X^{5/6}$ term in the unnormalized sum. A secondary term for the **untruncated** moment requires a stronger tail estimate.

The integer interval calculation uses the first 384 primes. It bounds the remaining mass with $p_n\le2n^2$ and the common hazard lower bound $1/24$. This follows from $\Delta\le8$ and $1+t^3\ge1$ for the secondary law. The primary values are those in the table. The full moments of the secondary **model** are $15.00199334317165\ldots$ and $451.32424568803059\ldots$. The script encloses all four in intervals of width below $10^{-24}$. [Reproducible enclosures](check-first-inert-law.py) · [Rosser and Schoenfeld's prime bounds](https://doi.org/10.1215/ijm/1255631807)

Syxtek (GitHub **Atlascassiel**) with Codex. The estimates above combine the cited theorems with the class-group fiber bound. Pollack studied least inert primes in cyclic fields. Cho and Kim studied primes outside a class and, for the first prime inside a class in $S_3$ fields, the transposition case. These are useful comparisons for the choice of family and Frobenius class. [Pollack](https://www.pollack-math.net/cyclic.pdf) · [Cho and Kim](https://arxiv.org/abs/1601.03012)
