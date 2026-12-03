# Counting all the fields with integral trace-zero generators

The first missing two-generator moment at 3 can be expressed as a weighted count of algebraic integers in explicitly bounded regions of sextic fields. The weight corrects for the number of generators of each degree-nine field. Its relative error is uniform across the entire family, including fields of large cubic order index. Taking radius $R=X^{1/3}\log(2X)$ makes that error $O(1/\log(2X))$. The mean value of the resulting sum across discriminants is open.

Let $D<0$ be a fundamental discriminant. Let $F$ run over cubic fields of discriminant $D$, up to isomorphism, and let $L/F$ run over their nontrivial everywhere unramified cyclic cubic extensions. These $L$ are exactly the degree-nine fields in the earlier moment identity. Each has a unique cubic subfield, and $F$ has trivial rational automorphism group. Thus the tower counts have multiplicity one as rational fields. Write $N(X)$ for the number of these quadratic discriminants with $|D|\le X$. [Field correspondence and moment normalization](NonicSecondMoment.md)

## A lattice with the same volume for every field over one discriminant

In the ring of integers $\mathcal O_L$, take the rank-six lattice $\Lambda_L$ of elements with relative trace zero. Use the Euclidean metric $\|\theta\|^2=\sum_{\rho:L\hookrightarrow\mathbf C}|\rho(\theta)|^2$, counting complex embeddings separately. Then

$$\operatorname{covol}(\Lambda_L)=3^{3/2}|D|.$$

Indeed the integral relative trace maps onto $\mathcal O_F$. Locally, at a nonsplit prime the residue extension is separable and its trace is surjective, including in characteristic three. At a split prime the sum of the three components is surjective. In either case the trace ideal is the unit ideal locally. For a generator $\sigma$ of $\operatorname{Gal}(L/F)$, the orthogonal projection onto the fixed space is $(1+\sigma+\sigma^2)/3$. Its image on $\mathcal O_L$ is $\tfrac13\mathcal O_F$. The inclusion of $F$ scales lengths by $\sqrt3$, so the projected lattice has covolume $3^{-3/2}\sqrt{|D|}$. The full lattice has covolume $\sqrt{|\operatorname{disc}L|}=|D|^{3/2}$. Dividing gives the formula. Every nonzero element of $\Lambda_L$ generates $L$ over $\mathbf Q$, since it lies outside the unique proper nontrivial subfield $F$. Minkowski's first theorem gives one such generator of length $O(|D|^{1/6})$. [Minkowski's theorems, statements 1 and 2](https://mathweb.ucsd.edu/~jverstra/minkowski.pdf)

There is a second bound on the covering radius, the greatest distance from a point of the trace-zero space to this lattice. It is $O(|D|^{1/3})$, with an absolute constant. Here is a proof giving uniformity. Write $\lambda_1,\ldots,\lambda_6$ for the successive minima of the unit ball. At any given radius the rational span of the lattice vectors in the ball is stable under $\sigma$. It is a vector space over $\mathbf Q(\zeta_3)$, since $1+\sigma+\sigma^2=0$ there. Hence the minima occur in equal pairs. Choose $e$ of length $\lambda_1$ and $f$ of length at most $\lambda_3$ outside the rational span of $e,\sigma e$. The latter two form an $F$-basis of the trace-zero space in $L$. Dependence would give an eigenvalue in $F$ satisfying $x^2+x+1=0$, impossible for a cubic field.

Put $a_e=\operatorname{Tr}_{L/F}(e^2)/2$. This equals the negative second elementary symmetric function of the three conjugates, so it is integral. It is nonzero because all three places of $L$ over the real place of $F$ are real. In the basis $e,\sigma e$, the form $(u,v)\mapsto\operatorname{Tr}_{L/F}(uv)$ has entries $2a_e$ on the diagonal and $-a_e$ off the diagonal. If $a_e,\operatorname{Tr}_{L/F}(ef),\operatorname{Tr}_{L/F}((\sigma e)f)$ were all rational, inverting this matrix would put $f$ in the excluded rational span. At least one is an integral generator of $F$. Each of its conjugates is $O(\lambda_1\lambda_3)$. Its three conjugate differences give $|D|\ll(\lambda_1\lambda_3)^6$. Minkowski's second theorem gives $(\lambda_1\lambda_3\lambda_6)^2\ll |D|$, hence $\lambda_6\ll |D|^{1/3}$. Six independent vectors of length at most $\lambda_6$ give a sublattice with covering radius at most $3\lambda_6$. The covering radius of $\Lambda_L$ is at most this large.

Let $v_6=\pi^3/6$, the unit six-ball volume. The Voronoi cells about lattice points of a ball of radius $R$ cover the ball of radius $R-\rho$ and lie in the ball of radius $R+\rho$, where $\rho$ is the covering radius. Comparing these volumes and removing the origin gives, for $R\ge C|D|^{1/3}$,

$$\#\{\theta\in\Lambda_L:0<\|\theta\|\le R\}=
\frac{v_6R^6}{3^{3/2}|D|}\left(1+O\left(\frac{|D|^{1/3}}R\right)\right).$$

## An integral parameter with a computable field test

Set $s=\sqrt{-3}$, $K=F(s)$, and let the bar denote the automorphism of $K/F$ sending $s$ to $-s$. For the three relative conjugates $u,v,w$ of $\theta$, put $a=-(uv+vw+wu)$, $b=uvw$ and $c=(u-v)(v-w)(w-u)$. They lie in $\mathcal O_F$, $c\ne0$, and the relative polynomial is $T^3-aT-b$. Its discriminant gives $c^2+27b^2=4a^3$. In characteristic two each difference of conjugates equals the remaining conjugate, so $c-b\in2\mathcal O_L\cap F=2\mathcal O_F$. Since $s=1+2\zeta_3$, the element

$$z=(c+3s b)/2\ \in\mathcal O_K,\qquad z\bar z=a^3$$

is integral. Here $a\ne0$ by the same real-place argument as for $a_e$.

Conversely, count the following elements $z\in\mathcal O_K$.

1. Require $z\ne0$ and $z\bar z=a^3$ for $a\in F$. The cube root in $F$ is unique and integral. Require $b=(z-\bar z)/(3s)\in\mathcal O_F$ and $c=z+\bar z\ne0$.
2. Require $z$ to be a noncube in $K$ and the relative discriminant ideal of $K(\sqrt[3]z)/K$ to be the unit ideal. This is a test on $K$ and $z$. The places over three matter.
3. If a prime test is wanted, keep only $D$ for which the rational prime $\ell$ is inert in $\mathbf Q(\sqrt D)$. There is one degree-one place of $F$ over $\ell$. Require $z$ to be a noncube in a completion of $K$ above that place. The answer is the same at every place above it.
4. Require $S(z)=\sum_{\tau:K\hookrightarrow\mathbf C}|\tau(z)|^{2/3}\le R^2$.

To prove the converse, choose $\eta^3=z$. Then $(a/\eta)^3=\bar z$. The three numbers $(\zeta_3^{-j}a/\eta-\zeta_3^j\eta)/s$ for $j=0,1,2$ are the roots of $T^3-aT-b$. For one root $\theta$, $\eta^2+s\theta\eta-a=0$, so a noncube $z$ gives $K(\theta)=K(\eta)$ by coprime degrees. The polynomial is irreducible over $F$ and has nonzero square discriminant $c^2$. Thus $F(\theta)/F$ is cyclic cubic. Its composite with $K$ is $K(\eta)$. Passage to an extension of degree at most two preserves and reflects ramification and splitting of this cyclic cubic at a finite place. This gives both the discriminant test and the noncube test for residue degrees $(3,6)$ in the nonic. In the forward construction, a cube $z$ would instead put every root in $K$, impossible for the given irreducible cubic. [Prime splitting in the nonic](CommonInertNonics.md#which-fields-the-prime-counts)

Over each embedding of $F$, expand the squared absolute values of the three displayed roots and add. The cross terms vanish by $1+\zeta_3+\zeta_3^2=0$. The sum is $|\eta|^2+|a/\eta|^2=|z|^{2/3}+|\bar z|^{2/3}$. Thus $S(z)=\|\theta\|^2$ exactly. For a given polynomial $(a,b)$ there are three roots in its field and two choices of $z$, from $c$ and $-c$. The second choice is $-\bar z$, distinct since $c\ne0$. Both yield the same cutoff and field tests. Conversely $z$ determines $(a,b)$. This proves that each selected field contributes exactly two thirds of its nonzero lattice points in the ball to the finite count of $z$.

## Two equivalent averages and the unresolved estimate

Write $n(F,R)$ for the number passing tests 1, 2 and 4. Define

$$W(X;R)=\sum_{\substack{D<0\ \mathrm{fundamental}\\|D|\le X}}
  \ \sum_{\operatorname{disc}F=D}
  \frac{3^{5/2}|D|}{2v_6R^6}\,n(F,R).$$

Let $M(X)$ be the number of these nonics without a prime restriction. For $R\ge CX^{1/3}$ the field-by-field lattice estimate proves $|W(X;R)-M(X)|\ll (X^{1/3}/R)M(X)$. Taking $R=X^{1/3}\log(2X)$, the mean number of surjections onto $C_3^2$ tends to one **if and only if** $W(X;R)/N(X)\to 1/12$. This version uses no auxiliary prime. With test 3 included, the analogous weighted sum satisfies the same relative error bound against $A(\ell,X)$, uniformly in $\ell$. In the prime range of the earlier reduction, the equivalent limit is $1/36$ in prime probability. Both error statements also hold when the field count is zero. [Unrestricted moment identity](NonicSecondMoment.md#counting-the-fields-with-one-discriminant) · [Prime range and normalization](CommonInertNonics.md)

The missing step is an asymptotic for the sum over *varying* cubic fields. One route starts from $(z)=\mathfrak a^3$, necessary for an unramified Kummer extension at every finite place. Taking ideal norms gives $N_{K/F}\mathfrak a=(a)$. A count by ideal classes must still include the norm constraint on generators, the local condition at three and the region $S(z)\le R^2$. A calculation for one field only checks its weight. The original conjecture also requires the other target groups and odd primes.

## A worked field and reproducible checks

Take $D=-4027$ and $F=\mathbf Q(t)$ with $t^3+10t-1=0$. One generator gives $a=4-3t$, $b=1+2t$ and $c=11+18t$. The ideal of $z=(c+3sb)/2$ is the cube of a prime of norm 397. The absolute norm of $z$ is $397^3$ and the relative discriminant ideal of its cubic Kummer extension has norm one. For all 21 inert primes through 199, the local noncube test agreed with direct factorization in the degree-nine field. Sixteen had residue degrees $(3,6)$. The test input $a=3$, $b=-1$, $c=9$ has all ideal valuations divisible by three and relative discriminant norm $3^{18}$. It fails test 2.

| Squared radius $R^2$ | Nonzero lattice points in all four nonics above $-4027$ | Weighted estimate of the four fields |
|---:|---:|---:|
| 100.5 | 948 | 3.781597 |
| 200.5 | 7,884 | 3.960670 |
| 400.5 | 63,534 | 4.004643 |

PARI/GP checked the integral trace image, index 27 and absolute restricted trace determinant $27D^2$ exactly in the four fields and in one additional field above $D=-18555$. It also found 528 sampled generators in 176 complete sets of three. The real ball counts used numerical embeddings at 70-digit precision and gave the same counts in a repeat at 105-digit precision. Fifty numerical checks of $S(z)=\|\theta\|^2$ agreed to relative error below $10^{-45}$. The six Lean declarations check the algebraic identities used above. The lattice estimate, field correspondence and mean-value equivalence are written proofs. The sextic sum has yet to be evaluated over a growing discriminant range. [PARI/GP source](check-integral-trace-fibers.gp) · [Lean source](IntegralTraceFibers.lean) · [Activity draft with the checked identities](IntegralTraceFibersActivity.txt)
