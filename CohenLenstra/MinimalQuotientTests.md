# Which unramified extensions distinguish groups of the same order?

Fix an odd prime $p$ and $k\ge1$. Among imaginary quadratic fields with the same class-group $p$-part order $p^k$, a specific list of smaller unramified extension counts determines the frequency of **every** group type. The list contains one entry per partition of $k$, including the field count itself. Each extension group on the list has exponent at most $p^{\lfloor k/2\rfloor}$. Both the number of measurements and the exponent bound are sharp. At order one there is a single group type. The statistical limits for these counts over growing discriminants remain open. [Exact Left to Solve target](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## An example that only needs cubic fields

In the problem's Activity, @perturbedmuffin identified the gap left by the known mean of 3-torsion. The calculation below shows exactly what a count of cubic-field pairs supplies on the order-27 slice. [Activity note 825176 in the public board](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=596939)

At $p=3$ and $k=3$, select fundamental discriminants $D<0$ with $27\mid h(D)$ and $81\nmid h(D)$. Let $N$ count them. Let $S$ count cubic fields of these discriminants, and let $T$ count unordered pairs of distinct cubic fields with the same selected discriminant. For one $D$, write $m$ for its number of cubic fields. Hasse's correspondence gives $m=(3^r-1)/2$, where $r$ is the number of cyclic factors of the 3-part of the quadratic class group. [Bhargava, Shankar and Tsimerman, §2](https://www.math.toronto.edu/~ila/BST.pdf)

| Quadratic 3-part | Cubic fields $m$ | Cubic pairs $\binom m2$ | $\binom m2-2m+2$ |
|---|---:|---:|---:|
| $C_{27}$ | 1 | 0 | 0 |
| $C_9\times C_3$ | 4 | 6 | 0 |
| $C_3^3$ | 13 | 78 | 54 |

Consequently the number $Z$ of elementary groups $C_3^3$ is **exactly** $(T-2S+2N)/54$. The number of mixed groups is $(S-N-12Z)/3$. Subtracting those two counts from $N$ gives the cyclic count. The formula applies at every cutoff, including an empty order slice. If $M$ counts **all** imaginary quadratic fields through the same cutoff and $w_0=\prod_{i\ge1}(1-3^{-i})$, the original conjecture for $C_3^3$ alone is equivalent to $(T-2S+2N)/M\to w_0/208$. This uses $|\mathrm{GL}_3(\mathbf F_3)|=11232$. The prediction for all three **conditional** probabilities is equivalent to $S/N\to13/9$ and $T/N\to26/27$ on eventually nonempty slices. The predicted probabilities in table order are $624/729,104/729,1/729$. [Conditional Hall weights](ProperQuotientCounts.md)

Through $|D|=100{,}000$, the independent cubic enumeration gives $N=828$, $S=972$, and $T=288$. The formulas recover $780,48,0$, in agreement with the certified quadratic class groups. Larger cutoffs and two positive-rank checks use the same reproducible program. At $D=-4{,}447{,}704$, PARI certified class group $C_{24}\times C_6\times C_6$ and found thirteen pairwise nonisomorphic cubic fields. This field contributes 54 to the numerator. At $D=-3{,}321{,}607$ there are also thirteen, but the certified group is $C_{63}\times C_3\times C_3$. Its 3-part has order 81 and the order filter correctly excludes it. Daniel C. Mayer tabulated both fields. [PARI reproducer](check-order-27-cubic-pairs.gp) · [Mayer, Table 1](https://www.algebra.at/FieldsOf3Rank3.pdf#page=2)

| Maximum $\lvert D\rvert$ | All quadratic fields $M$ | Order-27 fields $N$ | Cubic fields $S$ | Cubic pairs $T$ | $C_{27}$ | $C_9\times C_3$ | $C_3^3$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100,000 | 30,392 | 828 | 972 | 288 | 780 | 48 | 0 |
| 1,000,000 | 303,968 | 9,849 | 12,474 | 5,250 | 8,974 | 875 | 0 |
| 5,000,000 | 1,519,802 | 50,559 | 66,021 | 31,140 | 45,417 | 5,138 | 4 |
| 10,000,000 | 3,039,632 | 101,743 | 134,344 | 65,958 | 90,918 | 10,811 | 14 |

For the last row, $65{,}958-2(134{,}344)+2(101{,}743)=756=54\cdot14$. Each of the 14 discriminants agrees with Mayer's independent Magma table. The measured conditional frequency $14/101743$ is about one tenth of the prediction $1/729$. A finite range gives no bound on its limiting value. PARI documents its default negative-discriminant class-number algorithm as unconditional for the entire range used here. [PARI class-number documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Arithmetic_functions.html#qfbclassno)

## A minimal list at every order

Write $A_\lambda=\prod_i C_{p^{\lambda_i}}$ for the group attached to a partition $\lambda=(d,\lambda_2,\dots)$ of $k$, with entries in decreasing order. Delete its largest part and call the remaining partition $\beta$. The test counts quotient groups isomorphic to $B=A_\beta$, once per kernel. Equivalently it counts unramified extensions of the base quadratic field with Galois group isomorphic to $B$. The empty partition counts the field once. The targets are exactly the partitions satisfying $|\beta|+\beta_1\le k$, with both terms zero for the empty partition. Here $|\beta|$ is the sum of the parts. For order $p^4$, the list is $1,C_p,C_{p^2},C_p^2,C_p^3$.

Let $n(A,B)$ be the number of these quotients of $A$. Finite abelian duality also makes it the number of subgroups of $A$ isomorphic to $B$. Form the square integer matrix with rows indexed by the listed targets and columns by **all** group types of order $p^k$. Its determinant has absolute value

$$ p^{\sum_{\lambda\vdash k}(k-\lambda_1)}. $$

Thus these measurements identify any rational histogram of group counts. They also identify integer histograms modulo every prime different from $p$. There are $P(k)$ types and $P(k)$ independent linear measurements, where $P(k)$ is the number of partitions. If the population size is known, $P(k)-1$ nonconstant measurements are necessary and sufficient for arbitrary populations. The lower bound follows by perturbing a positive rational probability vector in a rational null direction and clearing denominators. This minimality concerns linear measurements, such as averages of extension counts.

**Why the determinant has this value.** Write $h(A,B)$ for the number of homomorphisms and $s(A,B)$ for the number of surjections. Count every homomorphism once, by its image, to get $h(A,B)=\sum_{H\le B}s(A,H)$. Define an integer for every pair of groups by recursion on the order of $B$,

$$J(A,B)=h(A,B)-\sum_{H<B}[B:H]J(A,H).$$

The sum ranges over actual proper subgroups, including each distinct copy of a type. In particular $J(A,1)=1$. Every subgroup of a listed target is still on the list, up to isomorphism. Replacing the rows $h(A,B)$ by $J(A,B)$ is therefore an integer triangular change with diagonal one.

Suppose $A=C_{p^a}\times A'$ and $p^a$ kills every element of $B$. A map from the cyclic factor to $B$ is determined by the image of its generator, which can be any of the $|B|$ elements. Thus $h(A,B)=|B|h(A',B)$. The same fact holds for all subgroups $H$ of $B$. Induction in the displayed recursion, followed by the image count, gives $J(A,B)=|B|s(A',B)$.

Apply this identity to a row $B=A_\beta$, with $d=k-|\beta|$, and a source whose longest cyclic factor has length $a\ge d$. The remaining factor $A'$ has size at most $|B|$. A surjection $A'\twoheadrightarrow B$ then forces equality of orders and an isomorphism. This happens at exactly the source $(d,\beta)$. In this column the entry is $|B|\,|\operatorname{Aut}B|$. Ordering by the length of the largest factor makes the matrix triangular. Finally $h(A,B)=\sum_{[H]} n(B,H)|\operatorname{Aut}H|\,n(A,H)$ by image counting. This change of rows is triangular by target order with diagonal $|\operatorname{Aut}B|$. Cancelling those factors leaves the determinant $\prod_B |B|$, as claimed. [Lean image decomposition](HomImageCounts.lean) · [Exact triangular identities](check-order-flags.py)

The Lean files construct $J$ by Möbius inversion on the finite subgroup lattice. The coefficient of $h(A,H)$ is $[B:H]\mu(H,B)$, where $\mu$ is the inverse of summation over subgroups. Lean proves the cyclic-factor identity, orders the group types, performs triangular elimination and obtains one finite list of coefficients that works for every ambient group in the slice. This proves exact recovery from the specified smaller targets. The determinant value above has a written proof. [Cyclic-factor identity](CyclicFactorInterpolation.lean) · [General interpolation and Sylow restriction](FixedOrderInterpolation.lean)

The checked declaration and the numerical results are available together in a [prepared Activity note](MinimalQuotientActivity.txt). The root lease had reached its twelve-note limit, and the exact conditional-shape desk returned 404. This file preserves the material for an integrating contributor.

**Why one cannot lower the exponent bound.** If all targets have exponent at most $p^t$, every map factors through $A/p^tA$. For $2t+2\le k$, the groups with exponent partitions $(k-t,t)$ and $(k-t-1,t+1)$ give the same quotient by $p^t$ and have different types. Omit a zero part in the first partition. On the other hand, among the canonical targets, $2\beta_1\le |\beta|+\beta_1\le k$. The target $C_{p^{\lfloor k/2\rfloor}}$ attains the bound for $k\ge2$.

There is also a direct check for one group. Put $t=\lfloor k/2\rfloor$, and let $L_j=\log_p|A[p^j]|$, where $A[p^j]$ consists of elements killed by $p^j$. At most one cyclic factor exponent can exceed $t$. Hence for every $j\ge t$,

$$L_j=\min\{k,L_t+j-t\}.$$

Differences $L_j-L_{j-1}$ count factors of length at least $j$. Thus the order and the torsion counts through $t$ identify the group. The Lean file proves the formula and the isomorphism criterion for actual finite abelian $p$-groups. The determinant proof above is a separate written argument. [Lean source](HalfOrderTorsion.lean)

## Counts for the original conjecture

Put $m_0=1$ and $m_j=p^{-j}\prod_{i=1}^j(1-p^{-i})^{-1}$. The conditional model mean of $n(A,B)$ at order $p^k$ is $m_{k-b}/(m_k|\operatorname{Aut}B|)$ for $b=|\beta|$. This follows by counting abelian extensions with a fixed quotient and summing over the kernel. A second proof counts pairs of integer sublattices and also determines the source rank after choosing a quotient. The determinant gives the converse. Matching just these $P(k)$ bounded means forces all group frequencies at that order. [Extension mass argument](ProperQuotientCounts.md#exactly-how-much-the-smaller-tests-distinguish) · [Lattice proof and rank predictions](MarkedQuotientRanks.md)

For the **full** conjecture, take a common denominator of all quadratic fields. Write $P_k$ for the observed frequency of order $p^k$ and $Q_{B,k}$ for the sum of $n(A,B)$ over those fields divided by the common denominator. A sufficient and necessary collection of arithmetic comparisons is

$$ (p-p^{1-k})P_k-P_{k-1}\to0\quad(k\ge1),\qquad
 |\operatorname{Aut}B|Q_{B,k}-P_{k-b}\to0\quad(B\ne1\text{ on the list}). $$

At general odd $p$, also require $\liminf P_0\ge w_0(p)=\prod_{i\ge1}(1-p^{-i})$. Indeed the order equations give $P_k-m_kP_0\to0$, and the fact that the order frequencies sum to one gives $\limsup P_0\le w_0(p)$. The determinant then gives every type frequency. At **three**, the displayed comparisons alone suffice. The target $C_p$ belongs to every list for $k\ge2$. Its comparisons, together with the $k=1$ order equation, compare its surjection counts at every order with the preceding order frequency. Davenport–Heilbronn gives global mean one for those surjection counts. Subtracting the counts through order $p^k$ yields $(p-1)\limsup_X\Pr_X(v\ge k+1)\le\limsup_X\Pr_X(v\ge k)$, where $v$ is the class-number valuation. That inequality prevents missing mass and fixes $P_0$. The arithmetic convergence in the display is still required. [Full tail argument](ProperQuotientCounts.md#at-three-bounded-comparisons-suffice-for-the-full-conjecture) · [Davenport–Heilbronn theorem](https://www.math.toronto.edu/~ila/BST.pdf)

## An alternative using only degrees in field towers

It is possible to drop the group labels on the extensions. For each partition $\lambda$ of $k$, count chains of subgroups from $A$ to zero with successive indices $p^{\lambda_1},p^{\lambda_2},\ldots$. Denote the count by $F_\lambda(A)$. Under class field theory this is a chain of intermediate fields in the maximal unramified abelian $p$-extension of the quadratic field, with the successive degrees in the indicated order from the base. One counts only chains inside that abelian extension. Hall commutativity also permits any reordering of the degrees. The conditional model mean is $\prod_i m_{\lambda_i}/m_k$ by repeated application of the extension mass identity.

The Smith normal form of the integer matrix $(F_\lambda(A))$ has diagonal entries

$$p^{e_\lambda},\qquad e_\lambda=\sum_i\binom{\lambda_i}{2},$$

listed in increasing order. Smith normal form means diagonalization by integer row and column operations with integer inverses. In particular the largest denominator required to reconstruct arbitrary signed integer histograms from these measurements is exactly $p^{\binom k2}$. This follows since the least positive multiplier taking every integral measurement vector into the image lattice is the largest Smith invariant. Arbitrary integer measurements can fail to be feasible observations.

To see the diagonalization, let $E_j$ indicate the elementary group $C_p^j$ in the Hall algebra. The elementary products $\prod_i E_{\lambda_i}$ form an integral basis. Successive elementary quotients force the cumulative index after $j$ steps to be at most $|A/p^j A|$; when all bounds are attained the chain is uniquely $p^j A$. Ordering conjugate partitions by dominance gives a matrix with diagonal one. The Gaussian binomial identity in degree $d>0$ gives $\sum_{j=0}^d(-1)^jp^{\binom j2}U_{d-j}E_j=0$, with $U_0=E_0=1$. Thus, for $V_j=p^{\binom j2}E_j$, the series $\sum U_jz^j$ and $\sum(-1)^jV_jz^j$ are reciprocals. This is an invertible integral change of polynomial generators in each degree. The monomials in the $U_j$ are precisely the untyped flags. Switching to monomials in the $V_j$ and then to the elementary basis leaves exactly the displayed powers of $p$. For order 27, the three flag totals at cutoff 100,000 are $828,972,1116$. They recover the same three counts. [Integral flag counting and independent matrix checks](check-order-flags.py)

For $p=2,3,5,7$ and $1\le k\le10$, the exact checks cover 40 quotient determinants, 40 flag Smith forms, 552 model means in each family, 3,428 higher torsion cardinalities, and 13,144 cases of the cyclic-factor identity. Independent enumeration of actual subgroups checked 22 matrix columns. All five nonempty positive order slices through 100,000 gave their original counts by both methods. Run the Python script with `--max-order 10 --direct` and optionally `--field-rows` followed by the certified data path. Run the PARI script for the ten-million cubic census. Hall, Macdonald, Hasse, Davenport–Heilbronn and Mayer supply the results attributed above. Syxtek (@Atlascassiel), with Codex, derived the test lists and arithmetic reconstruction here. [Matrix checks](check-order-flags.py) · [Field-data reproduction instructions](ProperQuotientCounts.md) · [Classical Hall algebra](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=194)
