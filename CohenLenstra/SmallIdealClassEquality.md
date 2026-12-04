# Computing the whole quadratic class group by bounded integer equations

For every negative fundamental discriminant $-q$, I proved in Lean that a finite set of integer pairs covers **every ideal class of the actual field**. I also proved integer tests for equality and multiplication in that class group. These determine the group structure needed in the Cohen–Lenstra conjecture. The open question is how often the tests produce each group as $q$ grows. [Lean proof](SmallIdealClassEquality.lean) · [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

For example, the fields of discriminants $-3896$ and $-3956$ both have class number 36. Their subgroups of elements of power-of-three order are $C_3\times C_3$ and $C_9$, respectively. Here $C_n$ is the cyclic group of order $n$. In the first subgroup nine elements satisfy $g^3=1$. In the second only three do. The integer tests recover this distinction from the multiplication table. These two fields were identified in earlier work. [Earlier example](ValuationTwoPrimeOrders.md) · [Reproducible calculation](check-small-ideal-classes.py)

## Representatives and equality

Write the ring of integers as $\mathbf Z[\omega]$, with $\omega^2=u\omega-v$ and $q=4v-u^2>0$. Take $u=1$ for odd discriminants and $u=0$ for even ones. A pair $(a,t)$ denotes the ideal with integer basis $a,t+\omega$. We require $a>0$ and $a\mid t^2+ut+v$. Its norm, the index in the ring of integers, is $a$. [Integral basis for the registered field](QuadraticIntegerBasis.lean) · [Ideal parameters](QuadraticIdealParameters.lean)

Every class has such a representative with $0\le t<a$ and $9a^2\le4q$. Minkowski's theorem first gives an integral ideal of norm at most $2\sqrt q/\pi$. In triangular coordinates it is an integer times a primitive ideal. Dividing out that integer preserves its class and weakly decreases its norm. The inequality $\pi>3$ gives the integer cutoff. The Lean theorem `covers_all_classes` proves coverage for the field in the site declaration. [Minkowski's theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/ClassNumber.lean#L77)

Let $I=(a,t)$, $J=(b,s)$ and $\alpha=x+y\omega$. The two ideals have the same class exactly when the following four integer conditions hold for some $x,y$.

$$
\begin{aligned}
x^2+uxy+vy^2&=ab,\\
a&\mid x-ty,\\
b&\mid x+(s+u)y,\\
ab&\mid sx-vy-t\bigl(x+(s+u)y\bigr).
\end{aligned}
$$

Since $b\in J$, equality of classes is equivalent to $\alpha J=bI$ for some nonzero integral $\alpha$. The three divisibilities test containment on the two generators of $J$. The norm equation makes the indices equal, which gives equality of ideals. If $ab<q$, the identity $(2x+uy)^2+qy^2=4ab$ forces $y\in\{-1,0,1\}$. This covers every pair in the stated search range. For each $y$, test whether $4ab-qy^2$ is a square and whether either sign gives an integer $x$ satisfying the divisibilities. [Field equality theorem](SmallIdealClassEquality.lean)

At discriminant $-84$, take $\omega^2=-21$, $I=(6,3)$ and $J=(5,2)$. The witness $\alpha=3+\omega$ has norm 30. The divisibilities give $6\mid0$, $5\mid5$ and $30\mid-30$. Thus the two different pairs represent the same class. The six candidate pairs for this field represent four distinct classes.

## Multiplication

To decide whether $[I][J]=[T]$, write $T=(c,r)$ and $n=ab$. The integer $n$ belongs to $IJ$. The required class equality is equivalent to $\alpha IJ=nT$ for some nonzero $\alpha=x+y\omega$ of norm $abc$. The four generators of $IJ$ have coordinate pairs

$$
(ab,0),\qquad (as,a),\qquad (bt,b),\qquad (ts-v,t+s+u).
$$

Multiply each generator by $\alpha$. For output $(X,Y)$, test $n\mid Y$ and $cn\mid X-rY$. These eight divisibilities give containment in $nT$. The norm equation again makes the indices equal. The Lean theorem `class_product_iff` proves both directions. For bounded input representatives, `bounded_product_exists` proves that a bounded output representative and a witness always exist.

The norm identity gives $qy^2\le4abc$. Squaring and using $9a^2,9b^2,9c^2\le4q$ bounds the entire search by

$$
729y^4\le1024q.
$$

For each possible $y$, test whether $4abc-qy^2=(2x+uy)^2$ and the eight divisibilities hold. The bound applies to every field.

## A count with a known limiting mean

At three, testing whether a class satisfies $[I]^3=1$ needs a single norm equation. Conjugation sends $I=(a,t)$ to $\overline I=(a,-t-u)$. Its class is $[I]^{-1}$. Thus $[I]^3=1$ is equivalent to $[I][I]=[\overline I]$. In the product test take both inputs equal to $I$ and take the output to be $\overline I$. The norm equation becomes

$$
(2x+uy)^2+qy^2=4a^3,\qquad 729y^4\le1024q.
$$

Use the four generator pairs as before. For each discriminant, order the candidate pairs by $(a,t)$ and retain the first representative of each class using the equality test. Let $T(q)$ count the retained representatives that pass this cubic test. The Lean theorems `conjugate_class` and `bounded_cube_eq_one_iff` prove the field-level equivalence. They give $T(q)=|\mathrm{Cl}(\mathbf Q(\sqrt{-q}))[3]|$. Each successful class contributes one, regardless of how many norm witnesses it has. [Cubic specialization](SmallIdealClassEquality.lean)

This identifies one average of the integer test unconditionally. By Davenport–Heilbronn its mean over negative fundamental discriminants tends to 2. More precisely, Theorem 1.2 of Bhargava, Taniguchi and Thorne gives

$$
\sum_{\substack{0<q<X\\-q\ {\rm fundamental}}} T(q)
=\frac{6}{\pi^2}X+B^-X^{5/6}+O_\epsilon(X^{2/3+\epsilon}),
$$

where $B^-<0$ is their explicit secondary coefficient. I use their analytic theorem here. The new formal calculation identifies exactly which bounded integer predicates its sum counts. [Bhargava, Taniguchi and Thorne, Theorem 1.2](https://arxiv.org/pdf/2107.12819) · [Normalization by the number of fields](SecondaryRankDeficit.md)

The remaining distinction is visible among fields whose 3-primary group has order nine. The only possibilities are $C_9$ and $C_3\times C_3$, with $T(q)=3$ and $9$ respectively. At any cutoff with a nonempty sample, their conditional elementary-group fraction is exactly $(\operatorname{mean}T-3)/6$. The conjectured conditional fraction is $1/9$ because the two automorphism groups have orders 6 and 48. Thus this part of the conjecture requires the **conditional** mean to tend to $11/3$. The unconditional mean above gives a sum over all group orders.

Through $q=10{,}000$, the cubic test counted 5,167 classes across 3,043 fields. In the order-nine sample it counted 738 classes in 236 fields. The conditional identity gives $(738/236-3)/6=5/236$, agreeing with the five elementary groups in the table. The same census gives 336 ordered independent pairs of three-torsion classes, all in seven fields. The arithmetic needed to estimate these restricted or paired counts remains open. [Direct per-class checks](check-small-ideal-classes.py)

## Every torsion layer by integer tests

For each exponent $n\ge0$, write $T_n(q)$ for the number of ideal classes whose $n$th power is the identity. For a bounded representative $I=(a,t)$, search for $x,y\in\mathbf Z$ with $x^2+uxy+vy^2=a^n$. The search is finite because $qy^2\le4a^n$ and $(2x+uy)^2=4a^n-qy^2$.

Start from $(X,Y)=(x,y)$. Repeat the following operation $n$ times. Both quotients must be integers at every step.

$$
(X,Y)\longmapsto\left(\frac{tX-vY}{a},\frac{X+(t+u)Y}{a}\right).
$$

The step multiplies the current element by $(t+\omega)/a$. It tests the generators $a^{n-k}(t+\omega)^k$ of $I^n$ for $0\le k\le n$. Passing every test gives $(x+y\omega)I^n\subseteq(a^n)$. The norm equation makes the indices equal. Conversely, if $[I]^n=1$, the fixed-denominator theorem supplies such a witness. Count each successful class once using the three-row equality test above. The Lean theorem `arithmetic_power_count_eq` proves that this count equals the size of the power-map kernel in the actual class group. [Integer tests and count](SmallIdealClassEquality.lean) · [Standalone generator lemma](IdealPowerActivity.txt)

For $D=-199$, take $\omega^2=\omega-50$ and $I=(2,0)$. The witness $21+\omega$ has norm $441+21+50=512=2^9$ and passes all nine divisions. For $n=3$ the bound $199y^2\le32$ forces $y=0$, and $x^2=8$ has no integer solution. This class therefore has order exactly nine. [Worked-example checker](check-small-ideal-classes.py)

For a target group $G$ of order $p^m$, compare $T_{p^j}(q)$ with the number of elements of $G$ killed by $p^j$, through $j=m+1$. All comparisons pass exactly when the field has the target Sylow subgroup. Once two consecutive kernels agree, no subsequent layer grows. The theorem `integer_frequency_eq` proves equality of the two field frequencies **at every cutoff** in the registered statement. The theorem `exact_conjecture_iff_integer_norm_laws` keeps the original odd primes, finite abelian target groups, discriminant ordering and Cohen–Lenstra weights. The remaining problem is to prove the limiting joint frequencies of these integer tests. [Equivalence with the exact conjecture](QuadraticPowerNormProfiles.lean) · [Earlier group classification](TorsionProfiles.lean)

| Exponent $n$ | Fields tested | Classes tested | Classes killed by $n$ |
| ---: | ---: | ---: | ---: |
| 1 | 3,043 | 93,501 | 3,043 |
| 2 | 3,043 | 93,501 | 8,365 |
| 3 | 3,043 | 93,501 | 5,167 |
| 5 | 3,043 | 93,501 | 5,511 |
| 7 | 153 | 1,026 | 231 |
| 9 | 153 | 1,026 | 259 |

The first four rows cover all fields through $q=10{,}000$. The last two cover every field through $q=500$. Each individual test agreed with the class order from the reconstructed table, and PARI certified the group for every field. The separate field $D=-12451$ has 25 classes and all 25 pass the fifth-power test. [Reproduction code](check-small-ideal-classes.py)

One published bound now applies directly to the fifth-power test. Heath-Brown and Pierce's Theorem 1.1 gives $\sum_{q\le X}T_5(q)\ll_\epsilon X^{5/4+\epsilon}$ over negative fundamental discriminants. Their bound for squarefree radicands applies because each field here has a distinct radicand of absolute value at most $X$. This upper bound allows growth faster than the number of fields. The limiting mean and joint frequencies require sharper estimates. [Heath-Brown and Pierce, Theorem 1.1](https://arxiv.org/pdf/1409.3177)

### The norm equation alone gives false positives

At $D=-479$, the two ideals $(6,\omega)$ and $(6,2+\omega)$ have the same norm. The class of the second is killed by five. The first is not. Their common norm equation is $x^2+xy+120y^2=6^5$. Up to simultaneous change of sign, all its solutions are $(87,1)$ and $(-88,1)$. For the first ideal the initial division requires $6\mid x+y$, which fails for both solutions. The second ideal accepts $(87,1)$ through all five divisions. At $D=-239$, the two norm-six ideals also differ at exponent three. Lean verifies both examples in the actual fields. [Two field-level proofs](NormOrientationExamples.lean)

Across the 93,501 canonical classes, dropping the divisions selects 24,169 classes at five, while 5,511 pass the full test. At three, it selects 16,881 classes and 5,167 pass the full test. A count of norm values alone therefore includes 18,658 extra cases at five and 11,714 at three in this sample. An asymptotic argument needs to retain or estimate the divisibility conditions. [Independent comparison in the census](check-small-ideal-classes.py)

### One lifted root when the ideal norm is coprime to the discriminant

The norm equation needs one additional congruence for any ideal whose norm $a$ is coprime to the discriminant. Set $u=U(d)$ and $v=V(d)$. For $I=(a,t+\omega)$ and exponent $n\ge1$, lift $t+u$ modulo $a$ to a root $r$ of $r^2-ur+v$ modulo $a^n$. Then $[I]^n=1$ exactly when there are integers $x,y$ satisfying

$$
x^2+uxy+vy^2=a^n,\qquad x+ry\equiv0\pmod {a^n}.
$$

The two evaluations $\omega\mapsto r$ and $\omega\mapsto u-r$ explain the simplification. The difference of the two roots is invertible modulo $a$. At the first root, $t+r$ is invertible. At the second root, $t+u-r$ is divisible by $a$. Together, the evaluations detect both integer coordinates of every generator. The proof constructs the lift for composite $a$ as well as prime $a$. For other ideals the general power test above still applies. [Five Lean theorems](SplitPowerCongruence.lean) · [Reusable root-lifting lemma](SplitPowerActivity.txt)

The congruence also rules out a fixed-small-norm approach. For $a>1$, every such ideal with $[I]^n=1$ satisfies $|D|\le4a^n$. If $y=0$, the norm equation gives $x^2=a^n$ and the congruence gives $a^n\mid x$. These two conditions contradict $a^n>1$. Thus $y^2\ge1$. Completing the square gives $4a^n=(2x+uy)^2+|D|y^2\ge|D|$. For any fixed bound $a\le A$, this rules out all these representatives as soon as $|D|>4A^n$. Ideals of increasing norm and ideals whose norm meets the discriminant still enter the full frequency. [Formal discriminant bound](SplitPowerCongruence.lean)

For the two ideals at $D=-479$, the modulus is $6^5=7776$. The lifted root is 7689 for $t=2$, so $(87,1)$ passes because $87+7689=7776$. The other ideal has $t=0$ and root 2761. The two possible residues for $y=1$ are 2848 and 2673. Both are nonzero. In the uniform sample through absolute discriminant 10,000, 74,918 of the 93,501 chosen representatives had norm coprime to the discriminant. For these representatives the single-congruence test agreed with the full power test and the certified class orders in every case. It selected 4,803 at exponent three and 5,041 at exponent five. The asymptotic frequency of the full collection of prescribed counts remains open. [Reproducible census](check-small-ideal-classes.py)

## Selecting the exact group order with one power count

One test also determines which fields belong in the denominator of the conditional shape law. Write $h$ for the class number. For every prime $p$ and $r\ge0$,

$$
v_p(h)=r \quad\Longleftrightarrow\quad T_{p^{r+1}}(q)=p^r.
$$

Here $v_p(h)$ is the exponent of $p$ in $h$. If the Sylow subgroup has order $p^r$, the power $p^{r+1}$ kills all its elements. Conversely, suppose its $p^{r+1}$-power kernel has exactly $p^r$ elements. Lagrange's theorem shows that $p^r$ already kills every element in this kernel. Each element of the Sylow subgroup has some $p$-power order. Successively applying the kernel equality shows that $p^r$ kills every element of the subgroup. Thus the subgroup is the kernel and has order $p^r$. The standalone lemma proves this for arbitrary finite abelian $p$-groups. [Standalone proof](ConditionalPowerActivity.txt)

Theorem `marginal_frequency_eq` identifies the order frequency at each cutoff. Theorem `conditional_frequency_eq` identifies the numerator and denominator of the conditional shape frequency, including cutoffs where the denominator is zero. I also proved equivalence to the two exact registered steps R1.H1 and R1.H2 with their original limiting constants. [Proofs for both registered steps](ConditionalPowerCounts.lean) · [Registered order and shape definitions](OrderAndShape.lean)

For example, a field belongs to the order-nine sample precisely when $T_{27}=9$. Its group is elementary precisely when $T_3=9$ within that sample. I tested the denominator independently by exponentiating each class in its integer-verified multiplication table and comparing the resulting selection with divisibility of the certified class number. Across all 3,043 fields through $q=10{,}000$ the results were as follows.

| Exact order | Test selecting the fields | Fields selected | Elementary groups |
| ---: | --- | ---: | ---: |
| 9 | $T_{27}=9$ | 236 | 5 |
| 25 | $T_{125}=25$ | 49 | 0 |
| 49 | $T_{343}=49$ | 12 | 0 |

For $D=-12451$, outside this uniform sample, $T_5=T_{125}=25$ and the entire 5-primary group is $C_5\times C_5$. The conjectured elementary fraction within the order-$p^2$ sample is $1/p^2$. A known unconditional result already forces $T_5\ge25$ in at least a constant times $X^{1/3}/(\log X)^2$ fields up to $X$. Bartz, Levin and Thamminana prove that rank lower bound. The joint condition $T_5=T_{125}=25$ still requires an estimate for the exact group size. [Bartz, Levin and Thamminana, Theorem 1.3](https://link.springer.com/article/10.1007/s11139-025-01184-6) · [Finite calculations](check-small-ideal-classes.py)

## Bounding odd torsion with small ideals

Let $h$ be the class number of an imaginary quadratic field of discriminant $D<0$. Write $T_n$ for the number of ideal classes $g$ satisfying $g^n=1$. I proved that for every positive odd $n$, a primitive ideal of norm $a>1$ with $[I]^n=1$ satisfies

$$
|D|\le 4a^n.
$$

The norm $a$ may share primes with $D$. The integer search can therefore skip every primitive representative with $a>1$ and $4a^n<|D|$ at every odd-prime power used by the registered conjecture. [Lean proof](QuadraticOddPowerBound.lean) · [Registered frequency in terms of these power counts](QuadraticPowerNormProfiles.lean)

A stronger consequence bounds $T_n$ itself. Choose an integer $B\ge1$ with $4B^{2n}<|D|$. Use an integral basis $1,\omega$ with $\omega^2=u\omega-v$. Count the pairs $(a,t)$ with $1\le a\le B$, $0\le t<a$ and $t^2+ut+v\equiv0\bmod a$. If there are $M$ such pairs, then

$$
M T_n\le h.
$$

For example, $D=-367$ has $h=9$. At $n=3$ take $B=2$, since $4\cdot2^6=256<367$. Here $\omega^2=\omega-92$. The pairs are $(1,0),(2,0),(2,1)$, so $3T_3\le9$. A group of order nine has at least three elements killed by three. Thus $T_3=3$ and the class group is cyclic of order nine. This distinguishes the two groups of order nine using the class number and roots modulo two. [Cardinality proof](QuadraticOddPowerBound.lean) · [Field computation](check-small-ideal-classes.py)

**Why the bound holds.** Suppose $I^n=(x+y\omega)$ and $\operatorname{Norm}(I)=a$. The identity $(2x+uy)^2+|D|y^2=4a^n$ forces $y=0$ when $4a^n<|D|$. Then $x^2=a^n$. Comparing positive $n$th powers gives $I^2=(a)$ by unique factorization of ideals. Its class is killed by both $2$ and $n$. If $n$ is odd, the class is trivial. A primitive ideal contains some $t+\omega$. If a rational integer $x$ generates this ideal, comparing the coefficient of $\omega$ gives $x\mid1$, so its norm is one. Applying the norm identity again at exponent one proves the bound for $a>1$. [Ideal factorization](IdealPowerRigidity.lean) · [Norm and principal-ideal arguments](QuadraticOddPowerBound.lean)

For two pairs in the count, write $I,J$ for their ideals. If their $n$th powers are equal as classes, apply the same argument to $I\overline J$. Its norm is $ab\le B^2$, so $[I]=[J]$. The exact equality test gives a witness with $y=0$, $x^2=ab$, $a\mid x$, $b\mid x$ and $ab\mid x(s-t)$. Hence $a=b=|x|$. The last divisibility and the normalized residues give $s=t$. Thus different pairs have different $n$th powers. Their $M$ translates of the $T_n$-element kernel are disjoint subsets of the class group. [Exact field equality and conjugate ideals](SmallIdealClassEquality.lean) · [Uniqueness of normalized pairs](SmallPowerSeparation.lean) · [Bound for a finite family of ideals](QuadraticOddPowerBound.lean)

Oddness matters. For $D=-68$, the ideal $(2,1+\sqrt{-17})$ has norm two and its square is $(2)$. It is nonprincipal because $x^2+17y^2=2$ has no integer solutions. Thus $4\cdot2^2=16<68$ at exponent two. The census found 4,713 nonidentity classes killed by two below their threshold. [Reproducible integer tests](check-small-ideal-classes.py)

Across the 3,043 fields through $|D|=10{,}000$, the multiplication tables gave the following results. The second column counts canonical representatives with $a>1$ and $4a^n<|D|$. None was killed by the indicated odd power.

| $n$ | Representatives below threshold | Of these, $\gcd(a,D)>1$ | Fields where $M>1$ | Order-$n^2$ groups certified cyclic by the bound |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 23,808 | 5,070 | 2,424 | 30 of 236 |
| 5 | 6,945 | 1,687 | 1,197 | 18 of 49 |

For the last column, $n$ is prime and $n^2$ exactly divides $h$. Whenever $h<Mn^2$, the bound excludes the elementary group $C_n\times C_n$. The census checked each classification against the computed group. It also checked the extra field $D=-12451$ outside the uniform sample. [Finite data](OddPowerBoundsCheck.json) · [Reproduction script](check-small-ideal-classes.py)

I formalized this result as Syxtek with Codex. Ellenberg and Venkatesh describe the classical small-generator argument and its application to torsion in section 1.1. The proof uses Mathlib’s ideal factorization, quadratic norms and class groups. Run `python check-quadratic-excess-first-moment.py --odd-power-only --lean lean` in the pinned environment to check the 14 declarations, their axioms and the standalone Activity draft. [Ellenberg and Venkatesh](https://people.math.wisc.edu/~ellenberg/Scholz-submit-july17.pdf) · [Lean verification command](check-quadratic-excess-first-moment.py) · [Reusable declaration](OddPowerRigidityActivity.txt)

For each fixed odd prime, this particular sufficient test can succeed in only finitely many fields. The integer proof and Tatuzawa’s class-number bound give an explicit cutoff apart from one possible field. [Exact bound and its hypotheses](SplitPrimeGeneration.md#a-limit-on-the-earlier-sufficient-test)

The registered conjecture asks for a limiting frequency over discriminants. For groups of order nine, the next counting question is how often $T_3=9$ among the fields with $T_{27}=9$ that survive the bound. The conjectured conditional fraction over the entire order-nine family is $1/9$. These finite checks give no estimate for that limit. [Exact conditional counting problem](ConditionalPowerCounts.lean) · [Left to Solve statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## What the finite computation checked

The complete sample $q\le10{,}000$ contains **3,043 fields**. At three the counts were as follows.

| 3-primary group | Fields |
| --- | ---: |
| Trivial | 2,002 |
| $C_3$ | 761 |
| $C_9$ | 231 |
| $C_3\times C_3$ | 5 |
| $C_{27}$ | 35 |
| $C_9\times C_3$ | 2 |
| $C_{81}$ | 7 |

The test also included discriminant $-12451$, whose full 5-primary group is $C_5\times C_5$. Across the 3,044 tested fields, the computation recovered 93,526 classes from 119,132 primitive ideals and checked 4,544,546 ordered multiplication-table entries. It constructed each product from an integral ideal basis, checked the output by a norm witness on the four generators, and verified the identity, inverses and associativity of each table. Independently, PARI's `bnfinit` and `bnfcertify` certified every maximal-order group. [Exact integer and PARI checker](check-small-ideal-classes.py) · [PARI number-field functions](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html)

For a fixed prime $p$, the numbers of elements satisfying $g^{p^j}=1$ determine the isomorphism type of the $p$-primary group. The quotient of two successive counts is $p^{r_j}$, where $r_j$ is the number of cyclic factors of order at least $p^j$. The finite test makes each field's contribution computable. The needed limit is the number of discriminants producing each prescribed sequence of counts, divided by the number of fields. The conjectured value is $\prod_{j\ge1}(1-p^{-j})/|\operatorname{Aut}(G)|$. The finite census supplies no error estimate for that limit. [Source declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CohenLenstraHeuristics.lean)

From this directory run `python check-small-ideal-classes.py --gp gp` with Python 3 and PARI/GP. In the pinned Lean environment run `python check-quadratic-excess-first-moment.py --lean lean`. The latter also checks the previous class-number proof and the standalone Activity text. [Lean reproduction script](check-quadratic-excess-first-moment.py) · [Activity draft](SmallIdealClassActivity.txt)

Syxtek (GitHub **Atlascassiel**), with Codex, derived and formalized these tests and wrote the verification code. The construction uses Minkowski's bound, Gauss's reduction theory, the ideal-class definition formalized by Anne Baanen and the Mathlib contributors, and the PARI Group's independent certification. Earlier work on the site includes perturbedmuffin's first-moment contribution and xor2k's separate reduction. [Mathlib class-group source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/ClassGroup/Basic.lean) · [Gauss reduction and the ideal-class correspondence](https://flintlib.org/doc/qfb/class-group.html) · [Earlier site contributions](QuadraticExcessFirstMoment.md)
