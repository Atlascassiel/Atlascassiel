# When two prescribed primes detect the 3-Sylow

Fix two distinct rational primes $q_1,q_2$. I obtain at least $c_{q_1,q_2} X^{5/6}$ distinct imaginary quadratic fields with absolute discriminant in $(X/2,X]$ in which both primes split and one of the following occurs.

1. The two prime ideals give independent classes modulo cubes.
2. The entire 3-Sylow subgroup is nontrivial and cyclic, and the 3-primary component of each prime ideal generates it.

Both alternatives occur for $q_1=5,q_2=7$. At $D=-11651$ the class group is $C_{18}\times C_3$ and their classes modulo cubes are independent. At $D=-31$ both generate $C_3$. The lower bound counts the union of these alternatives. Proving that either has a particular limiting proportion requires further input. [Certified field census](check-prescribed-cubic.gp) · [Local cubic counting theorem](https://arxiv.org/pdf/2107.12819)

## Count different fields, including repeated cubic witnesses

More generally fix a finite set $S$ of rational primes and a nonempty subset $I\subseteq S$. Require every prime of $S$ to split in the quadratic field $K$. Write $V=\mathrm{Cl}(K)/3\mathrm{Cl}(K)$. Above each $q\in S$, pick a prime ideal with class $v_q\in V$. Changing this choice negates one coordinate and preserves the conclusions. Let $E:V^*\to\mathbf F_3^S$ evaluate the linear forms on these classes. Write $J=\operatorname{im} E$ and $h=|\ker E|$.

A cubic field of fundamental discriminant $D_K$ corresponds to a pair of opposite nonzero forms on $V$. At $q$ the cubic is totally split if the evaluation is zero and inert if it is nonzero. Let $n_0$ count companions totally split at all primes of $S$, and $n_I$ those inert on $I$ and totally split on $S\setminus I$. Let $a$ be the fraction of the $2^{|I|}$ sign vectors, supported exactly on $I$, that belong to $J$. Each vector in $J$ has $h$ preimages. Thus
$$
 2n_0=h-1,\qquad \frac{n_I}{2^{|I|-1}}=ah,\qquad
 L_D=\frac{n_I}{2^{|I|-1}}-2n_0=1-(1-a)h.
$$
For fields outside the selected split family define $L_D=0$.

If the whole coordinate subspace on $I$ lies in $J$, all the marked classes are independent modulo the span of $S\setminus I$. This equivalence follows by duality applied to the linear map sending a coordinate vector to its prime class. Otherwise a linear form vanishing on $J$ is nonzero on some coordinate in $I$. Hold all other signs fixed. At most one of the two signs in that coordinate makes the form vanish. Hence $a\le1/2$. If also $h>1$, then $h\ge3$ and $L_D\le-1/2$. If $a=0$ the score is nonpositive as well.

It follows that $L_D$ is at most the indicator of the following event. Either the marked classes are independent modulo the other classes, or the prime classes of $S$ span $V$ and some character has support exactly $I$. Spanning $V$ means that their projections generate the whole 3-Sylow, by the elementary basis theorem for finite abelian 3-groups. With $S=I$ of size two, the second alternative outside the first has rank one and both classes are nonzero. This proves the two-prime description. For a singleton $I$ the score is exactly one if its class is outside the span of the others, and $1-h$ otherwise. [Klagsbrun on split primes and class-group quotients](https://arxiv.org/abs/1701.02834) · [Four finite identities checked in Lean](PrescribedCubicSigns.lean)

## The sign of the secondary term

Let $N_I(X)$ and $N_0(X)$ be the sums of the corresponding cubic counts up to absolute discriminant $X$. In the table of Bhargava, Taniguchi and Thorne the primary inert mass at each prime is twice the totally split mass. Thus the linear terms in $N_I(X)/2^{|I|-1}-2N_0(X)$ cancel. The secondary coefficient in the negative fundamental cubic count is negative. After removing a common positive local factor, the totally split and inert secondary masses are
$$A_q=(1+s)^3/6,\qquad B_q=(1+s^3)/3,\qquad s=q^{-1/3}.$$
In particular $2A_q-B_q=s(1+s)>0$. All unaffected local factors are positive. Thus the surviving coefficient in the signed count above is **positive**. Theorem 1.3 gives a main term $b_{S,I}X^{5/6}$ with $b_{S,I}>0$ and error $O_{S,\epsilon}(X^{2/3+\epsilon})$. Subtracting at $X/2$ proves the dyadic bound. One may additionally impose fixed admissible ordinary local conditions away from $S$ with positive mass. [Theorem 1.3 and Table 1](https://arxiv.org/pdf/2107.12819)

There is a uniform singleton conclusion. With one marked prime $q$ and no other restriction, the absolute size of the secondary coefficient is bounded above and below by positive absolute multiples of $q^{-1/3}$. Indeed the common factor in Table 1 and the inverse of the unrestricted nontotally ramified local mass stay between positive absolute constants. The error is $O_\epsilon(X^{2/3+\epsilon}q^{2/3})$. For every fixed $0<\delta<1/6$, all primes $q\le X^{1/6-\delta}$ therefore detect a noncube in at least $c X^{5/6}q^{-1/3}$ different fields in the dyadic interval, for sufficiently large $X$ depending on $\delta$. For fixed primes the polynomial construction improves the exponent for existence of a specified character. [Polynomial field bound of $X^{9/10-\epsilon}$](PrescribedCubicDiscriminants.md)

## An independent finite check

Through $|D|=100000$, I enumerated cubic fields of negative fundamental discriminant and computed their local types. Separately I computed the quadratic ideal class coordinates and enumerated their linear forms modulo three. I certified each of the 8,680 quadratic class groups with $3\mid h(D)$ and at least one eligible prime list. The character-fiber and fieldwise inequalities agreed in every checked case.

| Split primes | Inert primes in the prescribed cubic character | Eligible quadratic fields | Fields with a character | Fields meeting the stronger alternatives | Sum of scores |
| --- | --- | ---: | ---: | ---: | ---: |
| 5 | 5 | 12,667 | 3,567 | 3,567 | 1,091 |
| 5 and 7 | 5 | 5,549 | 498 | 498 | 298 |
| 5 and 7 | 5 and 7 | 5,549 | 1,083 | 1,078 | 357 |
| 5, 7 and 13 | 5, 7 and 13 | 2,590 | 357 | 357 | 74.5 |

In the third row, 29 fields had independent classes and 1,049 others had both primes generating a nontrivial cyclic 3-part. Five more fields had the requested character with dependent classes that failed to generate the full 3-part. The signed sum counts them with their correct weight. The complete output also includes primes 2 and 3 and the score restricted to $50000<|D|\le100000$. [Reproduce the counts](check-prescribed-cubic.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex. Hasse supplies the correspondence, Klagsbrun explains the role of inverted primes, and Bhargava, Taniguchi and Thorne supply the uniform splitting estimates. I use the signed count and its finite-vector-space bound to count distinct quadratic fields.
