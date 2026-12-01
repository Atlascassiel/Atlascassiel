# Two independent 3-classes with conductor one in the same field

I constructed an explicit family of negative fundamental discriminants with **two independent order-three classes in each field**. Both least ideals have norm of order $d^{1/3}$, and both cubes have a generator of raw conductor one. For $X<d\le2X$, the number of distinct fields in this family is asymptotic to $cX^{1/3}$ with an explicit positive constant below. This is an actual equal-discriminant count. The full two-generator moment requires an ordered pair count of order $X$ and remains open. [Original problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Required leading term and its local factors](CubicCollisionFactors.md)

Families of imaginary quadratic fields of 3-rank at least two go back to Yamamoto and Craig. The features counted here are the two simultaneous conductor-one generators, their distinct least norms, and their frequency in this binary sextic family. I used the failure of a three-cubic construction to give two independent classes as the starting point. The squarefree sieve and the bound for repeat parameters use the squarefree-value results of Greaves, Helfgott and Xiao, and the surface bound of Salberger as stated by Stewart and Xiao. [Earlier rank-two constructions and references](https://arxiv.org/abs/1802.07919) · [Why the three original monogenic cubics yield one line](MonogenicCubicSlice.md)

Siyun Lee, Yoonjin Lee and Jinjoo Yoo proved a general lower bound of order $X^{2/3}$ for imaginary quadratic fields of 3-rank at least two. The count here prescribes two conductor-one classes and their least norms. The genus-two curve of this construction has rational Jacobian torsion exactly $C_3\times C_3$. [Lee, Lee and Yoo](https://doi.org/10.1142/S1793042123500306) · [Degree bound and exact Jacobian computation](CubicPencilGeometry.md)

## A single field one can check by hand

The first parameter gives $d=19{,}427$ and

$$
 171^2+19427=4\cdot23^3,\qquad 15^2+19427=4\cdot17^3 .
$$

Thus $(171+\sqrt{-19427})/2$ and $(15+\sqrt{-19427})/2$ generate cubes of primitive ideals of norms 23 and 17. In both cases the coefficient of $\sqrt{-d}/2$ is one. Reducing the quadratic forms gives $(23,13,213)$ and $(17,15,289)$. The least norms differ, so these two order-three classes cannot be equal or inverse. Their four lines also include $(27,11,181)$ and $(53,17,93)$. Enumeration of every reduced form gives 27 classes, nine killed by three and all 27 killed by nine, proving that the full class group is $C_9\times C_3$. [Reproducible exact checks](check-conductor-one-pair-family.gp)

## Simultaneous norm equations

Choose $v>0$ odd and $s$ even with $2\le s/v\le21/10$. Define

$$
\begin{aligned}
 a_1&=4s^2+4sv-v^2,&a_2&=6sv+5v^2,\\
 x_1&=20s^3+18s^2v-11sv^2-39v^3,&
 x_2&=-12s^3+2s^2v+29sv^2+45v^3 .
\end{aligned}
$$

Both $4a_i^3-x_i^2$ are the same sextic

$$
 F(s,v)=-144s^6+48s^5v+692s^4v^2+1828s^3v^3
             +1139s^2v^4-810sv^5-1525v^6 .
$$

To construct it, start with $U=2s+v$, $V=v$, $a_1=U^2-2V^2$ and $a_2=3UV+2V^2$. Their cube difference is $LM$, where

$$
 L=(U+V)(U^2+UV+V^2),\qquad M=(U-4V)(U^2+2UV+4V^2).
$$

The choices $x_1=L/2+2M$ and $x_2=L/2-2M$ give $x_1^2-x_2^2=4LM$. The substitution makes $L/2$ an integer polynomial and yields the displayed coordinates. [Both identities in Lean](ConductorOnePairFamily.lean)

Put $d=F(s,v)$ and keep its squarefree values. The traces are odd, so $d=3\bmod4$ and $-d$ is fundamental. On the selected interval, $23\le a_1/v^2<26$, $17\le a_2/v^2<18$, and $0<x_1/v^3<204$. Thus $d\ge(4\cdot23^3-204^2)v^6>0$, and also $d\ll v^6$. In particular $a_1>a_2>1$ and $4a_i^2<4\cdot26^2v^4<7052v^6\le d$ for every admissible pair.

For $i=1,2$ put $\alpha_i=(x_i+\sqrt{-d})/2$. Its norm is $a_i^3$. The coefficient of the integral basis element $(1+\sqrt{-d})/2$ is one. Thus its ideal is primitive. No inert prime can divide it, both primes above a split prime cannot divide it, and a ramified prime could occur at most once. The cube norm excludes that last case. Consequently $(\alpha_i)=I_i^3$ for a primitive ideal of norm $a_i$. Center its form's middle coefficient $b_i$ modulo $2a_i$. The last coefficient $(b_i^2+d)/(4a_i)$ exceeds $a_i$, so $a_i$ is the least norm in the class. A principal reduced class has least norm one. Hence each class has exact order three. Inversion preserves least norm, so the two classes give different lines in the $\mathbb F_3$-vector space of 3-torsion. This proves independence inside the **same** maximal quadratic order.

## The distinct-field asymptotic

Let $\rho(p^2)$ count residue pairs $(s,v)\bmod p^2$ with $F(s,v)=0\bmod p^2$. Then

$$
 c=\frac{2^{1/3}-1}{8}
    \int_2^{21/10} F(t,1)^{-1/3}\,dt
    \prod_{p>2}\left(1-\frac{\rho(p^2)}{p^4}\right)>0 .
$$

Indeed, $F(2,1)=19427$ is squarefree, so no prime square divides all values. The dehomogenized polynomial has discriminant prime to 13 and is irreducible modulo 13. Thus it is a separable sextic over $\mathbb Q$. The binary-form squarefree-value theorem applies, including its degree-six case. To impose the parity and real sector, first impose only the primes up to $P$. Ordinary lattice counting in each residue class gives area times density. The discarded tail in the sector is bounded by the difference between the finite sieve and the full squarefree count in a surrounding box of size $O(X^{1/6})$. The cited theorem shows that its upper density tends to zero as $P$ increases. The prescribed parity has density $1/4$ and already excludes the square at two. At each good odd prime the excluded density is $O(p^{-2})$. The region $1<F(s,v)\le2$ in positive real coordinates has area $(2^{1/3}-1)\int_2^{21/10}F(t,1)^{-1/3}dt/2$ by substituting $s=tv$. Dilation by $X^{1/6}$ proves the claimed main term for parameter pairs. [Xiao, Theorem 1.1, including the sextic squarefree sieve](https://arxiv.org/html/1505.05587)

To pass from parameters to distinct fields, consider the smooth projective surface $F(s,v)=F(s',v')$ of degree six. Smoothness follows from separability of the binary form. A rational line with a nonzero represented value is the graph of a rational linear automorphism of $F$. Indeed the projections of a line to each coordinate pair are linear maps from a two-dimensional parameter space. One projection of rank two forces the other to have rank two, since $F$ has distinct roots. Two rank-one projections could give a line only with independent linear parameters, forcing both represented values to vanish.

The only rational linear automorphisms are $I,-I$. Irreducibility modulo 13 gives a transitive Galois action on the six roots. Modulo 43 the squarefree factorization has degrees 1 and 5. Its Frobenius permutation fixes exactly one root. Every rational projective automorphism commutes with Galois, hence fixes that root and, by transitivity, every root. A projective transformation fixing three distinct points is the identity. A rational scalar preserving a sextic is $1$ or $-1$. These assertions can be checked from the following monic factors, with coefficients interpreted at the indicated prime.

| Prime | Factors of $F(t,1)$ after making it monic |
| --- | --- |
| 13 | $t^6+4t^5+10t^4+5t^3+5t^2+4t+4$ |
| 43 | $(t+37)(t^5+20t^4+28t^3+6t^2+26t+38)$ |

The rational lines therefore give only identical pairs in the positive sector. Nonrational lines contain at most finitely many rational points altogether, since any such point lies on a distinct conjugate line and the smooth surface has finitely many lines. A squarefree value makes the parameter pair primitive. All four coordinates are $O(X^{1/6})$. Salberger's bound away from lines on a smooth degree-six surface gives $O_\epsilon(B^{3/\sqrt6+\epsilon}+B^{1+\epsilon})$ projective points of height at most $B$. Thus the number of ordered nonidentical parameter collisions is

$$
 O_\epsilon(X^{1/(2\sqrt6)+\epsilon})=o(X^{1/3})
$$

for sufficiently small $\epsilon$. Removing repeats proves the same leading constant for distinct fields. Each selected field supplies at least one unordered pair in the exact arithmetic count. Its class group can contain additional pairs. [Stewart and Xiao, equation (2.5), using Salberger's determinant method](https://arxiv.org/html/1605.03427)

## Which primes split in these fields?

At a fixed odd prime of good reduction, classify the $p+1$ projective parameters by the value of $-F$. Write $n_+,n_-,n_0$ for the numbers giving a nonzero square, a nonsquare and zero. These signs are well defined because the degree is even. In the distinct-field asymptotic the splitting, inert and ramified probabilities are respectively

$$
 \frac{p n_+}{p(p+1)-n_0},\qquad
 \frac{p n_-}{p(p+1)-n_0},\qquad
 \frac{(p-1)n_0}{p(p+1)-n_0}.
$$

Each projective residue has $p$ projective lifts modulo $p^2$. A nonroot keeps its sign. A simple root has one excluded lift and $p-1$ ramified lifts. Each projective lift has the same number of primitive vector representatives. The common-zero vector modulo $p$ fails the squarefree test. The finite sieve gives independence across any fixed list of good primes, and the repeat bound still applies. In this particular family 13 never ramifies, and it splits with probability $5/14$. These are conditional probabilities for the constructed fields.

PARI verified the two distinct least norms and the four lines they span in all 4,938 accepted parameters with $v\le1000$. They gave 4,938 distinct fields. It independently computed the class groups at 26 small parameters, certified the worked example by complete reduced-form enumeration, verified the two polynomial factorization certificates and checked every projective lift at 13, 19, 29 and 43. The pinned Lean audit verified the two polynomial theorems. The analytic field count is a written proof. [Field, symmetry and local checks](check-conductor-one-pair-family.gp) · [Lean identities](ConductorOnePairFamily.lean)
