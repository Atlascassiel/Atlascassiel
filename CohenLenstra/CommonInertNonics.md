# One prime measures the first unknown elementary moment at three

Count the degree-nine fields whose normal closure has permutation group **9T12** and whose discriminant is $D^3$, where $D$ is negative fundamental and $|D|\le X$. At an unramified rational prime $\ell$, keep a field if $\ell$ has exactly two prime ideals there, of residue degrees **three and six**. Call the number kept $A(\ell,X)$. Let $N(X)$ count the quadratic discriminants in this range.

For almost every rational prime in $[Y,2Y]$, **one third** of the fields in this population have the specified splitting type, up to an error tending to zero. This holds unconditionally once $Y$ exceeds a sufficiently large fixed power of $\log(2X)$. The five splitting types and all their proportions are given below. The size of the population remains unknown.

The arithmetic moment in R2.H1 for the target $C_3\times C_3$ tends to one **if and only if** $36A(\ell,X)/N(X)$ tends to one in probability for a uniformly sampled prime in this same interval. When $\log Y/(\log X)^2\to\infty$, the mean square difference between the measured and actual moment is $O_\epsilon(X^{-1/6+\epsilon})$ unconditionally. Thus the missing number-field estimate is $A(\ell,X)/N(X)\to1/36$ in this sense. This is one moment in a sufficient approach to the original conjecture. [Registered moment reduction](OrdinaryQuotientProof.md) · [Degree-nine correspondence](NonicSecondMoment.md) · [Certified field calculations](check-common-inert-nonics.gp)

## Which fields the prime counts

Let $T_D=|\mathrm{Cl}(\mathbf Q(\sqrt D))[3]|=3^r$. The number of two-dimensional subspaces of the quadratic class-character space is

$$n_D=\frac{(T_D-1)(T_D-3)}{48}.$$

Each such plane gives one unramified Heisenberg extension of the quadratic field, normal over $\mathbf Q$, and four degree-nine fields of the stated type. The four are distinct. Conversely the normal closure of each field in the stated population recovers its plane. The four associated cubic subfields correspond to the four lines in that plane. [Field correspondence, uniqueness and the converse](NonicSecondMoment.md) · [Lemmermeyer on unramified Heisenberg extensions](https://arxiv.org/pdf/math/0301387)

At a prime inert in the quadratic field the Frobenius in this closure is conjugate to $(0,z)\tau$, where $z\in\mathbf F_3$ is the value of a uniform alternating form on a basis of the plane. Changing basis preserves whether $z$ vanishes. On the nine points its action is $(x,y)\mapsto(-x,y+z)$. For $z=0$ this has three fixed points and three two-cycles. For $z\ne0$ the row $x=0$ is one three-cycle, and the six points on the other rows form one six-cycle. At a split prime the Frobenius lies in a group of exponent three and cannot have a six-cycle. Hence a plane contributes four to $A$ just when $\ell$ is inert and $z\ne0$. [Alternating form from the cubic fields](InertCubicRadicals.md) · [Exact orbit lengths in Lean](CommonInertNonics.lean)

Conditional on inertia, two distinct planes have independent zero tests. Their wedges span distinct lines in the exterior square of the dual. Indeed a nonzero decomposable wedge recovers its plane as the set of vectors whose wedge with it vanishes. The two evaluations of a uniform alternating form are therefore independent linear coordinates. Conditional on inertia, the count of nonzero planes in a field has mean $2n_D/3$ and variance $2n_D/9$, even though all its plane tests together can satisfy relations.

## Computing the moment test entirely with cubic fields

Let $m_D$ be the number of cubic fields of discriminant $D$. When $\ell$ is inert let $c_D(\ell)$ count those in which its unique degree-one prime ideal represents a **noncube** class. Then the exact count at every cutoff is

$$9 A(\ell,X)=\sum_{\substack{|D|\le X\\\ell\ \mathrm{inert}}}(2m_D+1)c_D(\ell).$$

Indeed, when $r\ge2$ the unramified cubic character space over each cubic $F$ has dimension $r-1$ by Gerth. A noncube class gives a nonzero functional on that space. Exactly $(3^{r-1}-3^{r-2})/2=3^{r-2}$ character lines take a nonzero value there. Each yields one degree-nine field with splitting type $(3,6)$ by the orbit calculation. A cube class contributes none. At ranks zero and one there are no such nonic fields and $c_D=0$. Each nonic field has a unique cubic subfield, and $3^r=2m_D+1$. Summing gives the equality. Hence the open moment is equivalent to a cubic-field count with target $1/4$ after dividing the right side by $N$.

At $D=-3321607$ the check built all thirteen cubic fields and all 52 nonic fields. At nine of the 223 inert primes through 3,000 the nonic count was zero. At the other 214 primes exactly 36 fields had the required splitting. The program independently computed the cubic ideal classes and checked the displayed identity at every prime. [Cubic-only calculation and nonic cross-check](check-common-inert-nonics.gp)

## What is independent across different discriminants

Take any finite set of distinct imaginary quadratic fields $K_i$ and let $B$ be their compositum. Above each $K_i$ choose the canonical class-two cover with group $P_i=N(V_i)$ for an elementary class-group quotient $V_i$ at a fixed odd prime $p$. Conditional on any compatible list of quadratic signs, the odd parts of Frobenius in **all** the chosen covers are jointly independent. This extends the independence for abelian class-field measurements to the class-two covers. [Class-two construction](ClassTwoCovers.md) · [Earlier abelian prime measurements](CubicPrimeFluctuations.md)

In the total compositum the group $H$ over $B$ embeds in $\prod_i P_i$ and projects onto each $P_i$. The intersection of the individual cover with the 2-extension $B$ is exactly $K_i$. In the product modulo its Frattini subgroup the factors are the spaces $V_i$. Here the Frattini subgroup of a finite $p$-group is the intersection of its maximal subgroups. On $V_i$ the action of $\mathrm{Gal}(B/\mathbf Q)$ is its quadratic character $\chi_i$. These characters are distinct, including when their products satisfy relations. The image of $H$ is a stable subspace projecting onto each factor. Averaging the action over $\mathrm{Gal}(B/\mathbf Q)$ with weights $\chi_i$ projects onto the $i$th factor, since its order is invertible modulo $p$. Thus the image contains the full direct sum. A proper subgroup of the product would lie in a maximal subgroup and could not surject onto the Frattini quotient. Hence $H=\prod_iP_i$. Each sign coset is a torsor for this product, which proves the assertion by Chebotarev for conjugacy-invariant measurements.

For example use $D=-41063,-205315,-65407,-327035$. Each field has rank two. The first and second quadratic characters have the same product as the third and fourth, the character of $\mathbf Q(\sqrt5)$. This is their only relation, as the characters are distinct and a product of an odd number is odd at infinity. The primes inert in all four have density $1/8$. Conditional on that event, the probability that all four cubic fields pass in every one of the four populations is $1/81$. Thus the joint prime density is $1/648$. Through 200,000 there were 2,247 simultaneously inert primes. At 26 of them all sixteen cubic fields passed. The first was 9,901. All sixteen binary outcome patterns across the four populations occurred. PARI independently compared 1,312 cubic ideal classes with the corresponding nonic splitting. [Reproduce the example](check-common-inert-nonics.gp)

## Exact variance and the growing prime interval

Write $L=\sum_D n_D$ and let $A_D$ denote the contribution to $A$ above $D$. For each fixed discriminant cutoff, under prime density the variable $3A_D/4$ has mean $n_D$. Its variance is $n_D+n_D^2$, by averaging the conditional mean and variance above over the two quadratic signs. Different discriminants are pairwise independent, since their signs are distinct quadratic characters and their covers are independent given the signs. It follows that

$$\mathbb E[3A/4]=L,\qquad \operatorname{Var}(3A/4)=L+\sum_D n_D^2.$$

There are 48 ordered quotient bases per plane. Multiplying the estimate $3A/4$ by $48/N$ explains the factor 36. At $X=10,000$ there are seven planes in seven fields. Using all 28 nonic fields at the 3,245 primes through 30,000 gave a mean plane estimate of $4557/649$ and a mean squared error of $47186/3245$. The infinite-prime values are 7 and 14. The definition omits contributions at a prime ramifying in that field. [Finite census](check-common-inert-nonics.gp)

The fourth-moment estimate of Heath-Brown and Pierce gives $\sum_D n_D^2\ll_\epsilon X^{11/6+\epsilon}$, since $n_D\ll T_D^2$. Their pointwise bound gives $n_D\ll_\epsilon X^{2/3+\epsilon}$. This already proves the mean square bound for the prime-density law at each fixed $X$. For the simultaneous limit it suffices to work with individual plane covers, all of degree 54 over $\mathbf Q$. The compositum of a pair has degree at most $d=54^2$ and discriminant at most $X^d$. [Heath-Brown and Pierce, Theorem 1.2 and Corollary 1.4](https://arxiv.org/pdf/1409.3177) · [Lemke Oliver and Smith, Theorem 1.9 and Proposition 1.10](https://arxiv.org/html/2405.08383v1)

Here are the uniformity details. Fix small $\eta>0$. The latter Theorem 1.9, with parameter $\eta/(2d)$, gives $O_{d,\eta}(X^\eta)$ potential exceptional Galois fields of these degrees and discriminants. Each relevant exception contains a quadratic field because it is a nontrivial solvable Galois quotient with 2-primary abelianization. Choose one quadratic field per relevant exception. Discard any quadratic bases equal to one of these fields. Their worst total contribution to the centered plane score is $O_\epsilon(X^{2/3+\eta+\epsilon})$. Its square is acceptable.

For a pair over two distinct remaining bases, the three quadratic characters of the compositum are the two base characters and their product. If a chosen exceptional character is their product, fixing one base determines the other. The weight of such ordered pairs for each exceptional character is at most $\sum_D n_D^2$ by Cauchy–Schwarz. Pairs over the same base have this same bound in total. On each remaining pair, Proposition 1.10 evaluates the product of the two centered scores on $[Y,2Y]$ with error $O_{d,\eta}(\exp(-c_{d,\eta}\sqrt{\log Y}))$. Its group mean is zero. The assumed growth of $Y$ makes this error smaller than every fixed negative power of $X$. There are polynomially many pairs. Thus the unnormalized mean square is $O_\epsilon(X^{11/6+\epsilon})$ by taking $\eta$ sufficiently small. Division by $N^2\asymp X^2$ proves the claim. A random variable converging in probability to a deterministic sequence can converge to one exactly when that sequence tends to one.

## All five splitting proportions for a common prime

Lee, Lee and Yoo give $L\gg X^{2/3}$. Chan and Koymans's pointwise Theorem 1.1 gives $T_D\ll X^{0.3194}$. Hence the greatest share of the plane population contributed by a single discriminant satisfies

$$\max_D n_D/L\ll X^{\,0.6388-2/3}=X^{-209/7500}.$$

This strict saving permits a smaller prime range. Set $d=54^2$ and $\eta=1/100$ in the preceding pair argument. Divide by $L^2$ before estimating. Discarded individual bases cost $O(X^\eta\max n_D/L)$ in the normalized score. For same-base and exceptional-product pairs use $\sum n_D^2/L^2\le\max n_D/L$. Good pairs have total normalized weight bounded by a constant. The resulting relative mean square is

$$\operatorname{average}_{Y\le\ell\le2Y}\left(3A(\ell,X)/(4L)-1\right)^2
  \ll \exp(-c\sqrt{\log Y})+X^{-67/3750}.$$

It suffices that $Y\ge(d\log(2X))^{2+100d^2}$ for all sufficiently large $X$. Here $2+100d^2=850305602$ is a theoretical sufficient exponent. The theorem concerns a limiting regime. Since $3A/(4L)\to1$ in probability, multiplying by the deterministic sequence $48L/N$ proves the stated equivalence to a finite nonzero target, even if this sequence is initially unbounded. For the reverse direction, divide by $3A/(4L)$ on the event that it lies above one half, whose probability tends to one. [Chan and Koymans, Theorem 1.1](https://arxiv.org/pdf/2505.00611) · [Lee, Lee and Yoo's rank-two lower bound](https://pure.ewha.ac.kr/en/publications/infinite-families-of-class-groups-of-quadratic-fields-with-3-rank/)

The proof works for the indicator of any splitting type. Center each field's indicator by its uniform group fraction. The four fields from a single plane can be grouped into one bounded score. For distinct quadratic bases the centered scores still have product mean zero. For almost every common prime, the proportions among the $4L$ fields therefore approach the following values simultaneously.

| Residue degrees in one degree-nine field | Fraction of fields |
|---|---:|
| $1,1,1,1,1,1,1,1,1$ | $1/54$ |
| $1,1,1,3,3$ | $6/54$ |
| $3,3,3$ | $20/54$ |
| $1,1,1,2,2,2$ | $9/54$ |
| $3,6$ | $18/54$ |

At primes ramifying in a field its contribution to each row is zero. The vanishing error for all five rows also bounds that omitted proportion. To check the group counts, the 27 rotations have the form $(x,y)\mapsto(x+b,y+c+ax+ab/2)$. The identity fixes nine points. Exactly six elements with $b=0,a\ne0$ fix three points and have two other cycles of length three. The remaining twenty rotations have three cycles of length three. There are nine reflections with $z=0$ and eighteen elements with $z\ne0$ over a reflection of the quadratic base. The finite verifier enumerates every permutation and checks closure under composition. [Independent verification](check-common-inert-nonics.py)

In the table's order, the counts for the 28 nonic fields through $|D|=10,000$ at primes through 30,000 were $1472,10109,33463,15388,30380$. Another 48 field-prime pairs ramified. Together these account for all $28\cdot3245=90860$ pairs. [Actual prime factorizations](check-common-inert-nonics.gp)

For almost every common prime in this range, $\gg X^{2/3}$ **distinct quadratic discriminants** have a contributing plane. Choose one plane per field in the rank-two lower-bound family and apply the bounded-degree variance estimate. The required main term for the full family is linear. [Proof for simultaneous noncube witnesses](InertCubicRadicals.md#many-fields-have-simultaneous-noncube-witnesses)

## A concentration bound for bounded cubic counts

For the earlier score $w_{0,J}$ at any fixed truncation $J$, let $S(\ell,X)$ denote the normalized score, including the factor two at inert primes. Write $\mu(X)$ for its prime mean. For every positive integer $k$ its prime-density centered $2k$th moment is $O_{J,k,\epsilon}(X^{-k+\epsilon})$. In particular for each $\delta,A>0$ the prime density of errors larger than $X^{-1/2+\delta}$ is $O_{A,J,\delta}(X^{-A})$ as $X$ grows.

Conditional on all quadratic signs, the centered odd-cover contributions are independent and uniformly bounded. Only index tuples with no singleton survive expansion of their $2k$th moment. There are $O_k(N^k)$ such tuples. The remaining shift in the conditional mean is $-N^{-1}\sum_D b_D\chi_D(\ell)$ with bounded weights $b_D$ given by the conditional inert means. Orthogonality leaves only tuples whose product character is trivial. The product of their positive squarefree radicands is then a square $m^2$, $m\le X^k$. Its number of ordered factorizations into $2k$ integers is $O_{k,\epsilon}(m^\epsilon)$ by the divisor bound. Thus at most $O_{k,\epsilon}(X^{k+\epsilon})$ tuples contribute. Dividing both estimates by $N^{2k}$ proves the moment bound. Markov's inequality with sufficiently large $k$ gives the density estimate. These rates concern the prime-density law at each cutoff. The simultaneous bounded-score prime estimate and its bias are in the companion proof. [Bounded cubic counts](InertCubicRadicals.md#using-the-same-prime-in-every-field)

Syxtek on GitHub account **Atlascassiel**, working with Codex. The local cycle, variance and normalization statements are checked in Lean. The field correspondences, concentration and analytic error estimates have written proofs above.
