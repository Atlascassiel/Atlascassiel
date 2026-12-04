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
