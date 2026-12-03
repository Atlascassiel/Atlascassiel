# Unramified planes requiring two independent real ideal classes

In a family of imaginary quadratic fields, three explicitly given elements of the real mirror certify an unramified extension with group $C_3^3$. The same three elements distinguish its thirteen unramified $C_3^2$ subextensions. **At least nine of the thirteen require two independent real ideal classes.** For every sufficiently large discriminant cutoff $X$, at least a constant times $X^{1/12}/(\log X)^2$ distinct imaginary quadratic fields have these three prescribed residue signatures in this family.

A second construction gives at least a constant times $\log X$ distinct fields in which the ordinary real unit *fails* the test at three. Two specified elements still give a genuine unramified $C_3^2$ extension in each field. These results treat part of the count missing from the Cohen–Lenstra problem. Its proposed mean is $1/48$ planes per imaginary quadratic field. The contribution of fields outside the constructions and the linear main term remain unknown. [The plane count and its two parts](RealUnitPlanes.md#which-planes-contribute) · [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## What the elements certify

Let $R$ be a real quadratic field in which three is inert, let $d$ be its fundamental discriminant and put $K=\mathbf Q(\sqrt{-3d})$. The fundamental discriminant of $K$ is $D=-3d$. A virtual unit is a class $[v]\in R^\times/R^{\times3}$ such that $(v)=I^3$ for a fractional ideal $I$. The map $[v]\mapsto[I]$ has kernel the one-dimensional space $L$ from ordinary units. Write $W$ for the classes satisfying the additional local unramified condition at three. For a representative which is a unit at three, this test is $v^8\equiv1\bmod9\mathcal O_{R,3}$. Kummer descent identifies the planes in $W$ with the unramified $C_3^2$ extensions of $K$. A plane disjoint from $L$ maps injectively into the real ideal class group. Its two independent generators thus require two independent ideal classes. [Descent and the congruence at three](MirrorCupFibers.md#the-same-open-count-from-totally-real-cubic-fields)

For a rational slope $\lambda\ne0$, introduce a shift $b$, and set

$$ t=1+\lambda b,\qquad F_\lambda(b)=\lambda^3b^2+(3\lambda^2-1)b+3\lambda. $$

If $B=F_\lambda(b)>2$, set $u=(B+\sqrt{B^2-4})/2$ in $R=\mathbf Q(\sqrt{B^2-4})$. Then $u\bar u=1$ and $N(u+b)=1+bB+b^2=t^3$. Taking both roots $b,c$ of the *same* trace polynomial cannot supply the required independence. With $a=1/\lambda$ one has $b+c=a^3-3a$, $bc=3a^2-a^3B$ and
$$u(u+b)(u+c)=(u-a)^3.$$
The construction below uses two distinct slopes. [Checked norm and dependence identities](TransverseConicPlanes.lean)

| At the common trace $B_0=183033$ | $\lambda_i$ | $b_i^0$ | $t_i^0$ |
|---|---:|---:|---:|
| First shift | $3/313$ | $1295820$ | $12421$ |
| Second shift | $18/193$ | $15633$ | $1459$ |

For each row $\gcd(t_i^0,B_0+2b_i^0)=1$. The trace and both shifts are zero modulo nine. Thus $u^2=-1\bmod9$, and $u,u+b_1^0,u+b_2^0$ all pass at three. At a split prime $p$ in the next table, send $u$ to the indicated simple root of $z^2-B_0z+1$. For a nonzero residue $v$, its character is $e\in\{0,1,2\}$ with $v^{(p-1)/3}=\omega_p^e$.

| $p$ | Image of $u$ | $\omega_p$ | Characters of $(u,u+b_1^0,u+b_2^0)$ |
|---:|---:|---:|---|
| 61 | 31 | 47 | $(2,0,1)$ |
| 127 | 114 | 107 | $(1,1,0)$ |
| 229 | 192 | 134 | $(1,0,1)$ |

The matrix has determinant one. A global cube relation would give zero in every row. This proves independence over $\mathbf F_3$. PARI's unconditional class group certificates give real discriminant $33501079085$ and cyclic factors $[462,6]$, and imaginary discriminant $-100503237255$ and factors $[2034,6,6,2]$. At this seed the real rank is exactly two, the imaginary rank is exactly three and nine of its thirteen planes are disjoint from the unit line. [Exact certificates and reproduction program](check-transverse-conic-planes.gp)

## Varying both shifts while preserving the test

Write $h_i=3\lambda_i^2-1$, $d_i=1-6\lambda_i^2-3\lambda_i^4$ and $x_i=2\lambda_i^3 b_i+h_i$. Completing the square gives $x_i^2=4\lambda_i^3 B+d_i$. Put $\kappa=(\lambda_2/\lambda_1)^3$ and $c=d_2-\kappa d_1$. For these slopes $\kappa$ is a positive nonsquare and $c\ne0$. The equation $x_2^2-\kappa x_1^2=c$ is a conic with the displayed rational seed. In $\mathbf Q(\sqrt\kappa)$ set $\xi_0=x_2^0+x_1^0\sqrt\kappa$. For $j=1$ or $3$ use the rational parameter $z$ by defining

$$x_2+x_1\sqrt\kappa=\xi_0\left(\frac{1+z\sqrt\kappa}{1-z\sqrt\kappa}\right)^j,\qquad
 b_i=\frac{x_i-h_i}{2\lambda_i^3}.$$

The quotient in parentheses has norm one. Consequently both shifts give the same trace $B$ and both norm identities hold. Write $\alpha_i=u+b_i$ and $\beta_i=\alpha_i/u$. For rational $z$ sufficiently close to zero at a fixed finite set of places, the following assertions hold.

| Parameter | Explicit independent classes in $W$ | Distinct imaginary fields through $X$ |
|---|---|---:|
| $j=1$ | $[\beta_1],[\beta_2]$ | $\gg X^{1/4}/(\log X)^2$ |
| $j=3$ | $[u],[\alpha_1],[\alpha_2]$ | $\gg X^{1/12}/(\log X)^2$ |

Include the real place, $2,3,61,127,229$, the prime divisors of the nonzero numerators and denominators of $\lambda_i,\lambda_i^2-1,\kappa,c$, and the denominator primes of $x_i^0$. Near zero at these places, $B>2$ at the real place. At each listed finite prime $p$, $B,b_i,t_i$ are integral, and $t_i,B+2b_i$ cannot both vanish modulo $p$, by the seed gcd. The residues modulo nine and the three split-prime tables persist. All three candidate elements are units at three and pass there. Three stays inert since $B^2-4$ is a nonsquare modulo three.

Consider a prime outside this set where both shifts are integral. Here $u$ is an ordinary local unit. If $p$ divides $t_i$, the identity
$$\lambda_i(B+2b_i)=\lambda_i^2(t_i^2+t_i+1)+t_i-1$$
makes the trace nonzero modulo $p$. A prime ideal dividing both $\alpha_i$ and its conjugate would divide both their trace and their cube norm. Thus their ideals are coprime locally, and their product is $(t_i)^3$. Each valuation is a multiple of three. This also proves the claim at the listed finite primes using the seed gcd.

At any remaining prime with a denominator, $\xi_0$ is locally a unit at every place since it is integral there with unit norm. A pole can occur only when $p$ splits in $\mathbf Q(\sqrt\kappa)$. At the two places the quotient defining the parameter has opposite valuations. Raising it to the $j$-th power makes the pole order $h$ a positive multiple of $j$. The sum and difference of the two conjugates have the same pole order, so $v_p(b_1)=v_p(b_2)=-h$ and $v_p(B)=-2h$. The reciprocal roots of $u^2-Bu+1$ are both in $\mathbf Q_p$ and have valuations $-2h,2h$, by the two length-one segments of its Newton polygon. At these two embeddings $\beta_i=1+b_i/u$ has valuations $0,-3h$. This proves that both $\beta_i$ are virtual units for $j=1$. For $j=3$ also $u$ and both $\alpha_i$ have all valuations divisible by three. The unchanged split-prime matrix proves independence in each row of the table. The need to handle these denominator primes explains the cubic power in the second row. [Two polynomial identities and both valuations at six denominator primes for each curve](check-transverse-conic-planes.gp)

A three-dimensional space over $\mathbf F_3$ contains thirteen planes. If it contains $L$, exactly four pass through $L$. If it misses $L$, all thirteen planes project injectively into the ideal class group. Thus the second construction specifies at least nine transverse planes per field. In the first construction the two classes give a genuine plane, and its intersection with the ordinary unit line can depend on the field.

To count *distinct* fields, form the smooth projective model of $y^2=B(z)^2-4$, with degree-two map to the $z$-line. In reduced polynomial coordinates $B=P/Q$ with fixed integral coefficients after clearing constants. Both $P$ and $Q$ have degree $4j$. Exact polynomial Euclidean division gives $\gcd(P,Q)=1$ over $\mathbf Q$ up to constants and $\gcd(P^2-4Q^2,(P^2-4Q^2)')=1$ up to constants, with $\deg(P^2-4Q^2)=8j$. Thus the curves are geometrically integral and have genera three and eleven. The computations use the rational formulas above. [Polynomial degree and separability checks](check-transverse-conic-planes.gp)

Theorem 1.2 of Kulkarni and Levin supplies $\gg H^2/(\log H)^2$ distinct quadratic residue fields at rational $z$ of height at most $H$ under these simultaneous local conditions. At $z=m/n$ in lowest terms, clear the square denominator and homogenize $P^2-4Q^2$ to degree $8j$. The resulting integer has absolute value $O(H^{8j})$. The corresponding fundamental discriminant is at most four times this size. The real-to-imaginary twist $R\mapsto K$ is injective and multiplies the absolute discriminant in this family by three. Taking $H$ a sufficiently small constant times $X^{1/(8j)}$ proves the two bounds. For unrestricted imaginary rank at least three the authors already give the stronger bound $\gg X^{1/5}/(\log X)^2$ in Theorem 1.5. The additional information here is the three fixed character signatures of named classes and the identification of transverse subextensions. [Kulkarni and Levin, Theorems 1.2 and 1.5](https://arxiv.org/pdf/2111.15582#page=2)

## An integral family whose ordinary unit fails at three

Take slopes $2,6$, and name their shifts $b,c$. At the seed $B=1641$ take $b=-15,c=-3$ and $t_1=-29,t_2=-17$. The equal traces read
$$8b^2+11b+6=216c^2+107c+18=B.$$
With $x=16b+11$, $Y=432c+107$ and $Z=3x$, this gives
$$x^2=32B-71,\qquad Y^2=864B-4103,\qquad Y^2-3Z^2=-2186.$$
Start at $(Y_0,Z_0)=(-1189,-687)$. Multiply $w_0=Y_0+Z_0\sqrt3$ successively by $\eta=(2+\sqrt3)^{136080}$. This unit is one modulo $M=56783190240$ in $\mathbf Z[\sqrt3]$ by exact modular powering. Here $M=864\cdot9\cdot5\cdot7\cdot19\cdot79\cdot139$. The resulting $Y,Z$ recover integral $b,c$, preserving their residues modulo $9,5,7,19,79,139$. The equation of the conic recovers both traces. All sufficiently large terms have $B>2$.

The trace gcd test above for slopes $2,6$ requires checking only the primes dividing $2^2-1=3$ and $6^2-1=35$ when the slope is a unit. At primes dividing the slope, $t_i=1+\lambda_i b_i$ is a unit automatically. All the necessary residues hold at the seed. Thus the integral $\alpha_1=u+b,\alpha_2=u+c$ have cube ideals. The three split primes $19,79,139$ give character rows $(1,1,1),(0,2,2),(2,2,0)$ for $(u,\alpha_1,\alpha_2)$. The determinant is nonzero modulo three. At three $B\equiv3$, $b\equiv3$, $c\equiv6\bmod9$. Reduction using $u^2=3u-1\bmod9$ gives $u^8\ne1$, $\alpha_1^8=1$ and $(u\alpha_2)^8=1\bmod9$. Since $u$ is now an ordinary unit and fails at three, $W\cap L=0$. Therefore **$[\alpha_1],[u\alpha_2]$ themselves project to independent ideal classes**. At the seed PARI certifies the cyclic factors $[6,6]$ at $d=2692877$ and $[66,6,2,2]$ at $D=-8078631$. Both ranks are two and this plane is the unique one. [Integral period, residue tests and unconditional field certificates](check-transverse-conic-planes.gp)

Finally the logarithmic lower bound counts distinct fields. With $w_n=w_0\eta^n$, the recovered traces have the form
$$B_n=A\eta^{2n}+A'\eta^{-2n}+C,\quad
 A=w_0^2/3456,\quad A'=\bar w_0^2/3456,\quad C=1505/432.$$
All three constants are positive. In a fixed real quadratic field $R$, any such $B_n$ equals $v+v^{-1}$ for a positive norm-one unit $v>1$. Move $C$ to the other side and divide by $-C$. The resulting four-term linear equation has variables $(\eta^{2n},\eta^{-2n},v,v^{-1})$ in a multiplicative group of rank at most two, since the positive norm-one units of $R$ form a cyclic group. The uniform theorem of Evertse, Schlickewei and Schmidt bounds the number of solutions having no vanishing subsum by an absolute constant independent of $R$. [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04)

A vanishing pair must equate one positive term $A\eta^{2n}$ or $A'\eta^{-2n}$ with $v$ or $v^{-1}$. Substitution in the residual equation gives a fixed multiple of $\eta^{2n}$ or $\eta^{-2n}$ equal to $-C\ne0$, with at most one $n$ per choice. If three terms sum to zero, the remaining term is fixed. This fixes $n$ or $v$, and fixed $v$ gives a quadratic equation for $\eta^{2n}$ with at most two roots. Thus each field occurs only a uniformly bounded number of times. Since $B_n\asymp\eta^{2n}$ and $|D_n|\le12B_n^2$, at least a constant times $\log X$ distinct imaginary fields occur through $X$.

Syxtek (GitHub **Atlascassiel**), working with Codex. **perturbedmuffin** supplied the earlier first-moment observation and **xor2k** holds the earlier R3.H3 submission. The field count uses the cited theorems of Kulkarni–Levin and Evertse–Schlickewei–Schmidt. The eight Lean declarations verify the displayed algebra and finite residue certificates. The specialization, class-field and counting arguments are written proofs. The full mean at three and the remaining groups and odd primes are open. [Activity text prepared for the original problem](TransverseConicPlanesActivity.txt)
