# Two independent classes at the square-root norm scale

I counted a family of distinct imaginary quadratic fields in which **two different order-three lines both have least ideal norm proportional to $\sqrt{|D|}$**. Their cube generators both have conductor proportional to $|D|^{1/4}$. The number of fields of this family with $X<|D|\le2X$ is asymptotic to $cX^{1/4}$, with $c>0$ given below. Both lines have height below three, so they lie inside the bounded search for the leading equal-discriminant count. The predicted count over all fields has order $X$. This family alone leaves its leading term open. [Required pair count](CubicCollisionFactors.md) · [Height cutoff and cubic coordinates](CubicHessianDistribution.md)

Earlier I counted a sextic family whose entire plane stays at the smaller norm scale $|D|^{1/3}$. I also found that a rational *linear* space of cubic pairs containing an independent pair can produce only one fundamental discriminant if the two discriminants agree identically. Here the cubic coefficients are homogeneous **quadratics** in the parameters. [Sextic plane and least norms](ConductorOnePairFamily.md#all-four-lines-in-the-plane) · [Linear-space restriction](CubicPencilGeometry.md)

## A construction and its two reduced ideals

Take $s>0$ odd, $t>0$ even and $1/20\le s/t\le1/16$. Put

$$
 U=5s^2+27t^2,\qquad N=5s^2-27t^2,\qquad V=10st.
$$

Use the coefficient convention $f=(A,B,C,E)=AX^3+3BX^2Y+3CXY^2+EY^3$. Set

$$
 f_1=(-5U,3V,U,-7V),\qquad f_2=(-5N,6V,N,2V).
$$

I obtained these by looking for cubics with coefficients alternating between two linear variables, say $U,V$. Their quadratic-order discriminants are even quartics. For the first cubic the quartic has coefficients $(-20,568,-756)$ in $U^4,U^2V^2,V^4$. For the second the coefficients are $(-20,352,1728)$ in the corresponding powers of $N,V$. Both quadratic polynomials in the squared variable have discriminant $512^2$. A translation makes them equal. The substitution above gives exactly $5(U^2-N^2)=27V^2$.

Their common quadratic-order discriminant is $D=-4G$, where

$$
\begin{aligned}
 G&=(5U^2-7V^2)(U^2-27V^2)=5Q_1 Q_2,\\
 Q_1&=25s^4+130s^2t^2+729t^4,\qquad
 Q_2=25s^4-2430s^2t^2+729t^4 .
\end{aligned}
$$

In the given sector $U/V>40$ and $-N/V>40$. In particular $G>0$. Since $U$ is odd and $V$ is even, $G=1\bmod4$. Keep the squarefree $G$. Then $D$ is a negative **fundamental** discriminant, so the ideals live in the maximal quadratic order. [Common-octic and least-norm identities in Lean](CentralCubicPair.lean)

The Hessian of a cubic has coefficients $(a,b,c)=(B^2-AC,BC-AE,C^2-BE)$. Swapping its basis takes the ideal form to $(c,-b,a)$. For the two cubics the resulting forms are

$$
 (U^2+21V^2,\ 32UV,\ 5U^2+9V^2),\qquad
 (N^2-12V^2,\ -16NV,\ 5N^2+36V^2).
$$

In each row the middle coefficient is positive and smaller than the first, and the last is larger than the first. These are strictly reduced positive forms. Their first coefficients $a_1,a_2$ are the least ideal norms. They satisfy $5(a_1-a_2)=192 V^2>0$. Both exceed one. The swapped cubics have leading coefficients $-7V$ and $2V$, so the cube conductors are $7V$ and $2V$.

Here is an elementary check of the ideal interpretation. For any of these integral cubics in its chosen basis, let $u=(-b+\sqrt D)/2$, $I=(a,u)$, and $\alpha=aB+Au$. Then $u^2=-bu-ac$, $N(I)=a$ and $N(\alpha)=a^3$. In order, $u^j\bar\alpha/a^j$ for $j=1,2,3$ equals

$$
 Ac+Bu,\qquad -Bc-Cu,\qquad Cc+Eu .
$$

Each belongs to the quadratic ring. Thus all four generators of $I^3$ belong to $(\alpha)$. Equality of norms proves $I^3=(\alpha)$. Its raw conductor is $|A|$, the absolute coefficient on the integral basis element. This agrees with Bhargava and Varma's cubic correspondence. Different least norms exclude equality and inversion. Thus the two nonprincipal classes of order three are independent. [Bhargava and Varma](https://arxiv.org/abs/1401.5875)

Writing $d=-D$, both heights $\sqrt d/(2a_i)$ are below three. Indeed $d<20U^4$, $a_1>U^2$, and $a_2=U^2-(87/5)V^2>0.98U^2$. On the compact slope interval the functions $a_i/\sqrt d$ and $|A_i|/d^{1/4}$ are positive and bounded above and below. The two conductor coordinates have ratio $7/2$ throughout the family.

## Counting parameters and removing repetitions

Let $\rho(\ell^2)$ count the residue vectors modulo $\ell^2$ on which $G=0\bmod\ell^2$. The constant in the field count is

$$
 c=\frac{2^{1/4}-1}{8}
 \int_{1/20}^{1/16} [4G(r,1)]^{-1/4}\,dr
 \prod_{\ell>2}\left(1-\frac{\rho(\ell^2)}{\ell^4}\right)>0 .
$$

The two quartics defining $G$ have no repeated or common projective roots. Their quadratic polynomials in $s^2/t^2$ have distinct nonzero roots, and their difference is a nonzero multiple of $s^2t^2$. Thus the octic is separable and its irreducible factors have degree at most four. There is no fixed odd prime square. At $(1,0)$ one has $G=5^5$, and at $(0,1)$ one has $G=5\cdot27^4$, with 5-adic valuation one. The prescribed parity excludes the square at two. The binary squarefree-value theorem therefore applies. For fixed small-prime cutoff, lattice counting in the sector gives its area times the local density. The cost of larger prime squares is bounded by the corresponding finite-sieve minus full-squarefree count in a surrounding box. Its upper density tends to zero as the cutoff grows. The odd-prime product converges since at good primes the excluded fraction is $O(1/\ell^2)$. Changing variables to $r=s/t$ gives area $(2^{1/4}-1)\int [4G(r,1)]^{-1/4}dr/2$ for $1<4G\le2$. The parity restriction supplies $1/4$. [Xiao, Theorem 1.1, and the binary squarefree sieve](https://arxiv.org/html/1505.05587)

A rational linear automorphism of $G$ must permute its four real roots. All four come from $Q_2$, since $Q_1$ is positive on the real projective line. Write them as $\pm u,\pm v$ with $u>v>0$. Then $u^2+v^2=486/5$, $uv=27/5$, and their cross-ratio in the ordering $(u,-u;v,-v)$ is $(u-v)^2/(u+v)^2=4/5$. Its six possible values under permutation are all distinct. Hence just four of the 24 permutations can come from projective maps preserving the set. Four such maps are $r\mapsto r,-r,(27/5)/r,-(27/5)/r$. Only the identity takes any slope of the selected sector back into the sector.

Consider the smooth projective surface $G(s,t)=G(s',t')$. A line with nonzero common value is a graph of a linear automorphism. If one coordinate-pair projection on the line has rank two, the other must have rank two, since a separable octic cannot be a pure eighth power. Two rank-one projections would have independent parameters and would force both values to vanish. The rational lines therefore give only identical parameter pairs in our positive sector. A nonrational line contributes finitely many rational points since each such point also lies on a distinct conjugate line, and a smooth octic surface has finitely many lines.

Squarefree $G$ forces $(s,t)$ to be primitive. The projective height in the dyadic interval is $O(X^{1/8})$. The bound away from lines is $O_\epsilon(H^{3/\sqrt8+\epsilon}+H^{1+\epsilon})$ at height $H$. Thus different parameters produce equal fundamental discriminants in at most $O_\epsilon(X^{3/(8\sqrt8)+\epsilon})$ ordered pairs. This is $o(X^{1/4})$ for sufficiently small $\epsilon$. Removing repetitions preserves the leading constant. [Stewart and Xiao, equation (2.5), following Salberger](https://arxiv.org/html/1605.03427)

## Field data and scope

At $(s,t)=(1,16)$ the fundamental discriminant is $-45{,}087{,}460{,}558{,}635{,}220$. The two least norms are 48,382,489 and 47,399,449. Their respective cube conductors are 1,120 and 320. PARI checked the ideal cubes by exact divisibility and found nine distinct products in the subgroup they generate.

Through $t=800$ there were 467 eligible parameters and 467 distinct fields. The two reduced ideals, generators, conductors, height bounds and subgroup of order nine passed in every case. The field-count argument is a written proof. The Lean file verifies the polynomial identities. The open step is to count pairs over the full coefficient range as the discriminants vary, including pairs with varying conductor ratios. [PARI checks](check-central-cubic-pair.gp) · [Lean identities](CentralCubicPair.lean)
