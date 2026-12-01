# A linear family of independent 3-classes stays in one quadratic field

I proved a restriction on the equal-discriminant count. Take two binary cubics whose eight coefficients are rational linear forms in the same two parameters. Suppose their discriminants agree identically. If they give two independent order-three ideal classes at even one negative fundamental discriminant, the common discriminant polynomial is a rational constant times a square. Every negative fundamental discriminant obtained on this line is therefore the same. The result also holds for linear spaces of any dimension. The frequency of independent pairs across all imaginary quadratic fields remains open. [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [The pair count it would predict](CubicCollisionFactors.md)

A degree-six construction reaches the degree bound behind this restriction. On its genus-two curve I determined the **entire rational torsion subgroup** of the Jacobian, the group of degree-zero divisor classes. It is $C_3\times C_3$. Its two generators give independent ideal classes in the previously counted family of quadratic fields. [Explicit sextic, specialization and field count](ConductorOnePairFamily.md)

## Why linear interpolation fails

I use the integer-matrix cubic $f=(A,B,C,E)$, with polynomial $A U^3+3B U^2V+3C UV^2+E V^3$. Its Hessian and its quadratic-order discriminant are

$$
 a=B^2-AC,\qquad b=BC-AE,\qquad c=C^2-BE,\qquad D(f)=b^2-4ac.
$$

For $J=2aB-Ab$, the element $\alpha=(J+A\sqrt D)/2$ has norm $a^3$. In the maximal quadratic order its ideal is the cube of the ideal classified by the cubic, up to simultaneous conjugation. For a reduced representative with $A>0$ and $0<b<a<c$, each inverse pair of nonidentity order-three classes occurs exactly once. I use the cubic correspondence of Bhargava and Varma. [Coordinates and derivation](CubicHessianDistribution.md) · [Bhargava and Varma](https://arxiv.org/abs/1401.5875)

For example, the two coefficient quadruples $(1,5,2,-7),(2,5,-1,-6)$ give independent classes at $D=-3299$. The quadruples $(1,4,-7,-41),(1,0,-17,-15)$ do the same at $D=-19427$. Interpolate from the first pair by adding $t$ times the second pair, component by component. The difference of the two discriminants is

$$
 -16t(523+827t+457t^2).
$$

The endpoints $t=0,\infty$ give equality. The quadratic has negative discriminant, so this particular line contains no other real point with equal discriminants. In general, two genuine pairs from different fields determine a line with at most **two further** points of equal discriminant over the algebraic closure. A nonzero homogeneous quartic on a projective line has at most four distinct zeros. The theorem below rules out the possibility that it vanishes identically. Maurice Craig gave $D=-3299$ as a rank-two example in 1977. [Craig, introduction](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-01402-7.pdf)

## A degree bound for every odd prime

Let $p$ be an odd prime. Let $D(S,V)$ be a nonzero homogeneous rational polynomial of degree $2m$ which is not a constant times a square. Suppose several polynomial norm identities have the form

$$
 x_i^2-Dy_i^2=4a_i^p .
$$

For each identity assume that $a_i,x_i,y_i$ are homogeneous of degrees $2h_i,ph_i,ph_i-m$, respectively, and that $x_i,y_i$ have no common projective zero outside the zeros of $D$. At a rational specialization with negative fundamental discriminant, assume $a_i\ne0$ and $(\alpha_i)=I_i^p$, where $\alpha_i=(x_i+y_i\sqrt D)/2$ and $I_i$ is a fractional ideal in the maximal order. Then the classes $[I_i]$ span dimension **at most $m-1$** over $\mathbb F_p$.

Here is a sharper bound that also handles repeated roots. Over the algebraic closure, let $b_0$ count the distinct projective roots of $D$ with odd multiplicity. Let $e_0$ count the distinct roots with positive even multiplicity. Normalizing $w^2=D$ gives a smooth geometrically integral curve $C$ mapping two-to-one to the parameter line. Precisely the $b_0$ odd roots are branch points. Riemann–Hurwitz gives genus $g=(b_0-2)/2$. The upper bound is $g+e_0\le m-1$, since $b_0+2e_0\le2m$.

Choose a rational coordinate with its point at infinity outside the roots of $D$ and outside the specialization. Treat $\alpha_i$ as rational functions on $C$. Changing the local trivialization of degree $ph_i$ multiplies $\alpha_i$ by a $p$th power. Thus orders modulo $p$ can be read in any affine chart, including at infinity.

* Away from the roots of $D$, a common zero of $\alpha_i$ and its conjugate would force $x_i=y_i=0$. At most one vanishes. Their product is $a_i^p$, so each order is divisible by $p$.
* Above an odd-multiplicity root, conjugation fixes the point. The two functions have the same order there. Twice this order is divisible by $p$, so the order is divisible by $p$.
* Above an even-multiplicity root, the two points can each have a nonzero order modulo $p$. Their orders sum to zero modulo $p$ by the norm identity. This gives at most one independent residue per root.

Consider the span of the $\alpha_i$ in $\mathbb Q(C)^\times/(\mathbb Q^\times\mathbb Q(C)^{\times p})$. Recording these orders gives image of dimension at most $e_0$. Its kernel injects into $\operatorname{Jac}(C)(\mathbb Q)[p]$ by sending a function $f$ to $[\operatorname{div}(f)/p]$. Indeed, if this divisor class is zero, the rational divisor is principal over $\mathbb Q$. A function for it over the algebraic closure descends up to a scalar by Hilbert 90. Hence $f$ is a rational constant times a $p$th power. The Jacobian's nondegenerate, Galois-equivariant Weil pairing takes pairs of rational points to $\mu_p(\mathbb Q)=\{1\}$. Their subspace is isotropic in a $2g$-dimensional symplectic space, so its dimension is at most $g$. [Weil-pairing bound for Jacobians](https://link.springer.com/article/10.1007/s11139-025-01184-6) · [Gillibert and Levin on specializing torsion line bundles](https://arxiv.org/abs/1109.3723)

It remains to relate a function identity to the actual ideals. If $\prod\alpha_i^{n_i}=c\,z^p$ with $c\in\mathbb Q^\times$, evaluation is valid at the chosen point because every $\alpha_i$ is finite and nonzero. The homogeneous scale contributes a rational $p$th power. Taking ideals shows that $(c)$ in the quadratic field is a $p$th ideal power. At a rational prime $\ell$ the valuations above it are $e_{\mathfrak l}v_\ell(c)$ with $e_{\mathfrak l}\in\{1,2\}$. Thus $p\mid v_\ell(c)$ for every $\ell$. The sign is a $p$th power since $p$ is odd, and $c$ is a rational $p$th power. The group of fractional ideals is torsion-free, so $\prod I_i^{n_i}$ is principal. Every function relation therefore holds on the specialized ideal classes. This proves the bound at the specified point.

## Consequences for the cubic count

For linear coefficients, the cubic identities have $p=3$, $m=2$, $h=1$, and $y=A$. If $A=J=0$ then $J=2B^3$ at this point, which forces $B=0$ and $D=0$. The required common-zero condition holds, including at infinity. The bound gives dimension at most one whenever $D$ has nonconstant square class. For cubic coefficients homogeneous of any degree $n\ge1$ in two parameters the same proof gives dimension at most $2n-1$. [Checked common-zero and pencil identities](CubicPencilGeometry.lean)

For a higher-dimensional rational linear space contained in the equal-discriminant hypersurface, fix a rational point $P$ carrying an independent pair with fundamental discriminant $D_0$. On every rational line through $P$, the quartic divided by $D_0$ is a square normalized to one at $P$. Write its Taylor coefficients along a direction $v$ as $1+c_1t+c_2t^2+c_3t^3+c_4t^4$. Its square root with constant term one must be $1+Lt+Qt^2$, with $L=c_1/2$ and $Q=(c_2-L^2)/2$. Here $L,Q$ are homogeneous polynomials of degrees one and two in $v$. Since $c_3=2LQ$ and $c_4=Q^2$ hold in all rational directions they are polynomial identities. Homogenizing gives $D=D_0 H^2$ throughout the space for a rational quadratic $H$. A quadratic field has only one fundamental discriminant.

There really are lines of constant square class through independent pairs. For a cubic $f$, define its companion $j(f)$ by the four coefficients in the linked Lean file. Direct expansion gives

$$
 \operatorname{Hess}(sf+t\,j(f))=(s^2-D(f)t^2)\operatorname{Hess}(f),\qquad
 D(sf+t\,j(f))=D(f)(s^2-D(f)t^2)^2.
$$

Applying this to both cubics with the same parameter gives a line of equal discriminants through the pair. For negative $D(f)$ and a positive definite Hessian, $j(f)$ cannot be a real multiple of $f$. Otherwise the Hessian scaling would make the square of a real linear form equal to the positive definite quadratic $s^2-D(f)t^2$. Thus this is a genuine projective line. These lines explain how searches can reproduce a fixed field. The theorem does not count the pairs across different fields.

## The sextic attains the bound

Use the sextic $F$ and the identities $x_i^2+F=4a_i^3$ from the two-class construction. On $C:w^2=-F(t,1)$ the degree is six, $m=3$, and both $y_i=1$. Every order of $\alpha_i$ is divisible by three. The two divisor classes $[\operatorname{div}(\alpha_i)/3]$ are independent in $\operatorname{Jac}(C)(\mathbb Q)[3]$. A dependency would specialize to one at $t=2$, where the ideals have different least norms 23 and 17 and each has exact order three. Both nonidentity order-three elements can be dependent only when equal or inverse. [Norm equations and complete field check](ConductorOnePairFamily.md)

Two good primes determine the rest of the rational torsion. Put $N_j=\#C(\mathbb F_{q^j})$. In genus two the Abel map from the symmetric square to degree-two divisor classes has one point in each fiber except the canonical class, whose fiber is a projective line. The hyperelliptic map supplies a rational degree-two class. Thus $\#\operatorname{Jac}(C)(\mathbb F_q)=(N_1^2+N_2)/2-q$.

| $q$ | $N_1$ | $N_2$ | Jacobian order |
| ---: | ---: | ---: | ---: |
| 13 | 10 | 196 | 135 |
| 53 | 51 | 2,977 | 2,736 |

The last two orders have greatest common divisor nine. Prime-to-$q$ torsion injects at good reduction. The order at 53 excludes 13-torsion, and the order at 13 excludes 53-torsion. Together with the two independent rational points of order three this proves $\operatorname{Jac}(C)(\mathbb Q)_{\rm tors}\cong C_3\times C_3$. PARI's independent Frobenius polynomials at 13 and 53 are $T^4-4T^3+21T^2-52T+169$ and $T^4-3T^3+88T^2-159T+2809$. Evaluating at one reproduces the table. The rational Mordell–Weil rank is a separate question. [Reduction of rational torsion](https://arxiv.org/abs/2211.03372)

The Python check also verified ideal-cube generators for the marks in 148 fields in the coefficient box. It found 780 unordered independent pairs. It tested all 10,878 lines between one representative pair from each distinct field and found a nonzero discriminant difference on each. The four named algebraic identities passed the pinned Lean audit. The degree bound, specialization argument and Jacobian torsion computation are written proofs. [Exact field, secant and finite-field checks](check-cubic-pencils.py) · [Lean declarations](CubicPencilGeometry.lean)
