# Changing the 3-rank at several primes

Take an imaginary quadratic field $K$ of fundamental discriminant $D<-4$. For each of $s$ distinct split primes $q_i\equiv1\bmod3$, choose one prime $P_i$ over $q_i$. Take the ray class group with modulus $\prod P_i$, quotient by the classes of all $\bar P_i$, and call the resulting group $B$. Write $r=\dim_{\mathbf F_3}B/3B$. An orientation is the choice of one of the two primes over each $q_i$.

I proved two results for this single group. With the field and all previous choices fixed, the next oriented prime changes rank $r$ to $r-1$ with probability $(1-3^{-r})^2$ and to $r+1$ with probability $3^{-2r-1}$. The rank stays at $r$ otherwise. With the rational primes fixed and the imaginary quadratic fields varying, the orientation-averaged size of $B[3]$ tends to **two** for every $s$. Its secondary term depends on the cubic residue symbols between the fixed primes and has smaller magnitude than the ordinary secondary term if $s\ge1$. The limiting group frequencies of the original quadratic fields remain open. [Cubic spin estimates](https://doi.org/10.1017/S0305004125000428) · [Cubic fields with local specifications](https://arxiv.org/pdf/2107.12819) · [Independent computations](check-one-sided-walk.gp)

## Fixing the field and adjoining one more prime

The varying prime may be restricted to $q\equiv1\bmod9$. Choose the orientation uniformly, and count primes by size. Write $m=\prod P_i$. A square presentation of $B/3B$ has one generator for each cyclic factor of $\mathrm{Cl}(K)$ and one for each $P_i$. Choose ideal representatives $I_j$ away from all old primes, with ordinary orders $n_j$ and $(\alpha_j)=I_j^{n_j}$. Choose $(\lambda_i)=\bar P_i\prod I_j^{-a_{ji}}$ by expressing the ordinary class of $\bar P_i$ in these generators. Local generators are the multiplicative residues at the $P_i$ modulo cubes. Their orders are divisible by three. The ordinary ideal relations and the relations inverting the $\bar P_i$ therefore give the same number of columns as generators over $\mathbf F_3$. The units $\pm1$ are cubes.

At a new prime $q=P\bar P$ this matrix gains one row of residues at $P$ and one column from $\bar P$. The projection $x$ of this column to the old cokernel is the old class of $\bar P$ in $B/3B$. The new row restricts to a linear functional $y$ on the kernel of the old matrix. Both spaces have dimension $r$. Over $\mathbf F_3$, nonzero $x,y$ decrease the cokernel dimension by one. Exactly one nonzero leaves it unchanged. When both vanish, reducing the old pivot rows and columns leaves a single new scalar. Its vanishing raises the dimension by one.

The vectors $x,y$ are independent and uniform. The first is the Frobenius in the fixed elementary ray class field with the old splitting conditions. The values of the second are cubic residue symbols of products of $\alpha_j$ and $\lambda_i$ at $P$, with signs given by the presentation. To see the independence of the radicands on the old kernel, suppose one such product is a cube. Its valuations at the old $\bar P_i$ force each coefficient of $\lambda_i$ to vanish modulo three. The top rows of the matrix then give $n_j v_j=0\bmod3$ for the remaining coefficients $v_j$. Extract the cube root of the principal ideal of $\prod\alpha_j^{v_j}$. Its ordinary ideal class has coordinates $n_jv_j/3$, forcing the remaining $v_j$ to vanish modulo three. Thus the $r$ radical classes are independent. Their independence persists over the quadratic extension $M=K(\zeta_3)$. As in the single-prime proof, the cyclotomic involution acts by inversion on the cubic Kummer group and trivially on the old ray field over $M$. The cyclotomic cubic layer at three is disjoint from the old ray 3-field, which is unramified there. Chebotarev proves the two uniform laws conditional on the rational congruence. [Single-prime independence argument](OnePrimeSylowLaw.md)

It remains to determine the new scalar when $x=y=0$. Fix the full old ray class of $\bar P$. Since $x=0$, there are a fixed ideal $C$ and fixed integers $a_i$ such that

\[
 (\alpha)=\bar P C^3\prod_i\bar P_i^{a_i},
 \qquad \alpha\equiv1\bmod m .
\]

Here equality of ray classes supplies the generator and congruence. The ideal $C$ and the integers can be kept fixed throughout this old ray class. We may choose $C$ away from the old primes. The new local generator at $P$ survives after imposing the old relations because $y=0$. Modulo cubes, the class of $\bar P$ in this group equals the local logarithm of $\alpha\bmod P$, since $C^3$ is a cube and the old conjugate primes are inverted. The scalar vanishes if and only if this residue is a cube.

For completeness, choose a degree-one $M$-prime $\mathfrak b$ whose norm $J$ has the inverse old **ray class** of $\bar P$. Such a prime exists: a degree-one place $\mathfrak l$ above $\bar P$ is itself a norm preimage, and the norm is a homomorphism on ray classes for the extended modulus. Apply Chebotarev to its inverse ray class and avoid all fixed supports. Choose $(\pi)=\bar P J$ and $(\gamma)=C^3\prod\bar P_i^{a_i}/J$ with both generators congruent to one modulo $m$. Then $\alpha=\pi\gamma$ up to a cube unit. Freeze the symbol of $\bar\gamma$ at $\mathfrak l$ and of $\bar\pi$ at $\mathfrak b$. The first is a fixed Kummer condition, the second is a ray-class condition modulo $\bar J$. Both have modulus coprime to $\mathfrak b$, by the distinct conjugate supports of $J$ and the choice of $\mathfrak b$. All earlier fixed conditions also have conductor prime to $\mathfrak b$. On the resulting classes the scalar differs by a fixed factor from the translated spin $[\mathfrak b\mathfrak l]$. The Type I and Type II estimates and the sieve in the cited paper apply after this fixed translation. Each scalar value has frequency $1/3$. This proves the two rank probabilities. Koymans and Vang Uttenthal's Theorem 1.4 treats splitting in a field depending on the prime when the prime splits completely in its ring class and governing fields. The translation here includes arbitrary admissible old ray classes and previous one-sided changes. [Translation proof](OnePrimeSylowLaw.md) · [Original spin paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F8836B62AE3A482557F83E5E40F671/S0305004125000428a.pdf/elliptic-curves-and-spin.pdf)

Taking successive prime limits gives the usual random square-matrix rank transition at every step. For $T=3^r$ the next mean is $(T+4)/3$. After $s$ changes, the mean is $2+3^{-s}(T_0-2)$. Starting from rank zero, the probability that all $s$ changes raise the rank is $3^{-s^2}$. Since the lower limiting fraction of rank-zero imaginary quadratic fields is at least $1/2$ by Davenport–Heilbronn, the lower limiting field average of the probability of reaching rank $s$ after $s$ changes is at least $3^{-s^2}/2$. This conclusion takes the prime limits before the field limit. [Finite rank transition and limiting law](RingPrimeChanges.md) · [Lean mean identity](PrimeChangeMoments.lean)

## Fixing the rational primes and varying the field

Now fix $q_1,\ldots,q_s$, count the negative fundamental $D$ where all $q_i$ split, and average uniformly over their $2^s$ orientations. Write $T_0=|\mathrm{Cl}(K)[3]|$. An order-three character of $B$ has a unique decomposition over $K$ into the product of a rational cubic character $\theta$ and an anti-invariant character $\eta$. Indeed conjugation has order two, which is invertible modulo three. The invariant characters descend to $\mathbf Q$, since an abelian group of order six splits as a product. Ramification of their cubic part can occur only at the selected primes. The nontrivial anti-invariant characters correspond in inverse pairs to cubic fields with quadratic resolvent $K$. [Varma's ray-class correspondence](https://arxiv.org/pdf/1609.02292) · [Unramified cubic correspondence](https://arxiv.org/pdf/1401.5875)

Fix a primitive root $g_i$ modulo each prime. The rational characters are indexed by vectors $a\in\mathbf F_3^s$ of conductor exponents for cubic characters. Define $c_i=\sum_{j\ne i}a_j\operatorname{ind}_{g_j}(q_i)\bmod3$. Local reciprocity gives $\theta(q_i)=\zeta_3^{c_i}$ and $\theta(g_i)=\zeta_3^{-a_i}$ at $q_i$, using arithmetic Frobenius for uniformizers. The first formula comes from the characters at the other rational primes. The second follows from their product on global principal elements.

At $\bar P_i$ the two local characters must be inverses on the whole local multiplicative group. If $\theta$ is locally nontrivial, exactly one orientation works when the local cyclic extensions match, and neither works if they differ. If $\theta$ is locally trivial, both orientations work precisely when the cubic splits completely. For a fixed $a$ the required cubic discriminant is $D\prod_{a_i\ne0}q_i^2$. The specified local cubic type is as follows.

| $a_i$ | $c_i$ | Required local type | Orientation weight |
|---:|---:|:---|---:|
| $0$ | $0$ | Fully split | $1$ |
| $0$ | Nonzero | Unramified cubic field | $1/2$ |
| Nonzero | Any | The ramified cyclic cubic field with norm subgroup containing $q_i g_i^{c_i/a_i}$ | $1/2$ |

At a ramified prime the exponent in the last row is read modulo three. Equivalently $q_i g_i^{c_i/a_i}$ is a cube in this local field. For a uniformizer $\pi_i$, test whether the residue of $q_i g_i^{c_i/a_i}/\pi_i^3$ is a cube. The residue field is $\mathbf F_{q_i}$ and cubing is invertible on the principal units. The equivalence with the norm condition follows either from tame local reciprocity or from the three Kummer lines generated by $q_i$ times a unit. Each nontrivial $\eta$ gives one oriented character, and each qualifying cubic field supplies two inverse choices for $\eta$. The single trivial character is added separately.

In the leading cubic-field density, the ordinary sum under the split quadratic condition has local mass $1/6+1/3=1/2$. In the three rows respectively, the weighted local masses after the discriminant rescaling are $1/6$, $(1/3)/2$ and $(1/3)/2$. The last uses one of three tamely ramified local completions. All three rows have relative weight $1/3$. There are $3^s$ rational characters, so the leading average of $|B[3]|-1$ is one. In particular at least $1/2$ in lower limiting proportion of the oriented fields have trivial $B[3]$, for any finite set of fixed primes.

For the secondary term put $z=q_i^{-1/3}$, $A=(1+z)^3/6$, $C=(1+z^3)/3$, $H=A+C$. The relative weights of the three rows are

\[
 w_i(0,0)=A/H,\qquad w_i(0,c_i\ne0)=C/(2H),\qquad
 w_i(a_i\ne0,c_i)=z(1+z)/(6H).
\]

The secondary coefficient for the sum of the orientation averages of $|B[3]|-1$ equals the ordinary coefficient for $\sum_D(T_0-1)$ in the same split family, multiplied by

\[
 J_S=\sum_{a\in\mathbf F_3^s}\prod_i w_i(a_i,c_i).
\]

The local masses and the allocation to one specified ramified field follow from Bhargava, Taniguchi and Thorne, Theorem 1.3 and the text following Table 1. For $s\ge1$, each factor is positive and $w_i(0,c_i)\le w_i(0,0)$. Summing with that upper bound gives $J_S\le\prod_i J(q_i)<1$, where $J(q)=(1+4z+z^2)/(3(1+z^2))$. Since the ordinary secondary coefficient is negative, the changed torsion total eventually exceeds the ordinary total. For $7,13$ the multiplier is about $0.617942$ and its product upper bound is $0.716518$. For $7,13,19$ the corresponding values are $0.329362$ and $0.552775$. [Cubic local densities, secondary terms and errors](https://arxiv.org/pdf/2107.12819) · [One-prime calculation](OneSidedClassChanges.md)

The sign holds uniformly for fixed $s$ if $\min_i q_i\to\infty$ and $\prod_i q_i\le X^{1/24-\delta}$ for fixed $0<\delta<1/24$. Indeed $J_S\to3^{-s}$ and the ordinary split-family coefficient approaches $2^{-s}B_0$, with $B_0<0$ the unrestricted secondary coefficient. For any local type the cubic counting error is at most $O_{s,\epsilon}(X^{2/3+\epsilon}(\prod q_i)^{4+2\epsilon})$ by the same theorem. Choose $\epsilon$ sufficiently small in terms of $\delta$. The difference of the changed and ordinary totals is then asymptotic to $-2^{-s}(1-3^{-s})B_0X^{5/6}$. Neither the fixed-prime mean nor any number of successive prime-first means determines the original rank frequencies: both a distribution with equal mass at ranks zero and one, and a distribution with masses $7/8,1/8$ at ranks zero and two, have $\mathbb E3^r=2$.

## Checks

I checked 1,648 actual oriented rank changes in three imaginary quadratic fields, including states after two earlier primes. At $D=-4027$ the ordinary rank is two. After first using 19, the rank is one. Of 214 new oriented primes through 10,000, the new ranks were zero, one and two in 92, 117 and 5 cases. The predicted probabilities are $4/9$, $14/27$ and $1/27$.

Through discriminant 20,000 the pair $7,13$ gave 4,924 oriented fields. The ordinary torsion total was 8,716 and the changed total was 9,188. For $19,37$ the corresponding counts were 5,656, 9,984 and 10,920. Separate cubic enumerations reproduced the orientation sums at 77 discriminant–prime-set pairs, including 492 local tests with simultaneous ramification and a nonzero unramified twist. [Reproduce the ray and cubic computations](check-one-sided-walk.gp)

Syxtek (GitHub **Atlascassiel**), with Codex. I combined the published cubic spin bounds with the ray presentation and used the cubic-field local densities to compute the fixed-prime mean and the secondary multiplier.
