# A quadratic form that recovers the missing base-class information

For a split odd prime $p$, the extra inertia relation in the cyclotomic tower can be written down using just the quadratic discriminant. At $p=3$ its first-layer binary quadratic form always has a representative of leading coefficient **nine**. Testing whether that form is a cube distinguishes the two base groups in all 693 ambiguous split fields through $|D|=200{,}000$. Counting how often this happens over the exact order-nine population remains open. [Tower and fixed-space theorem](ShapePrecision.md) · [Exact group and form tests](check-inertia-form.gp)

## Write the relation

Let $D<-4$ be a negative fundamental discriminant, $K=\mathbf Q(\sqrt D)$, and $p$ an odd prime that splits in $K$. Put $t=D\bmod2\in\{0,1\}$, $c=(t^2-D)/4$ and $\omega=(t+\sqrt D)/2$. Then $\omega$ has trace $t$ and norm $c$. At level $n\ge1$ set $q=p^n$ and $f=pq$. The quadratic order $\mathcal O_f=\mathbf Z+f\mathcal O_K$ has discriminant $f^2D$. Its $p$-primary class group $B_n$ is the group of cyclotomic class-group coinvariants over $K$. The kernel of $B_n\to\mathrm{Cl}(K)_p$ is cyclic of order $q$. [Proof using local reciprocity](ShapePrecision.md#a-fixed-space-mean-over-all-imaginary-quadratic-fields)

One generator is the proper class of the primitive form
\[
 Q_{D,p,n}=[\,1+pt+p^2c,\ q(2+pt),\ q^2\,].
\]
Our convention for $[a,b,c']$ is $ax^2+bxy+c'y^2$. To verify the formula, take $\alpha=1+p\omega$. Its norm $a=1+pt+p^2c$ is prime to $p$. The contraction of $(\alpha)$ to $\mathcal O_f$ has index $a$ and basis $(a,q\alpha)$. Indeed $q\alpha=q+f\omega$, these two elements belong to the contraction, and their determinant in the basis $(1,f\omega)$ is $a$. Their norm form divided by $a$ gives the displayed coefficients. In particular the discriminant is $f^2 D$. [Checked polynomial identity](InertiaForm.lean) · [Class groups of quadratic orders](https://arxiv.org/abs/2212.09177)

The contracted ideal becomes principal in $\mathcal O_K$. To find its exact order downstairs, take the two images $r,s$ of $\omega$ in $\mathbf Z_p$. Their residues modulo $p$ are distinct because $p$ splits. In the local-unit quotient the ideal represents the ratio $(1+pr)/(1+ps)$ up to inversion. This ratio differs from one by an element of valuation exactly one. For odd $p$, raising such a unit to $p$ increases the valuation of its difference from one by exactly one, by the binomial theorem. Its order modulo $p^{n+1}$ is therefore $p^n$. This gives the full kernel. The same $\alpha$ works at every level.

## Read the base rank

Write $B=B_1$ and $Q=Q_{D,p,1}$. The base group is $B/\langle Q\rangle$. After reduction modulo $p$, the image of $Q$ spans a line if $Q\notin pB$ and has dimension zero otherwise. Hence the base $p$-rank is
\[
 \dim_{\mathbf F_p}(B/pB)-\mathbf1_{\{Q\notin pB\}} .
\]
When $p^2$ exactly divides the ordinary class number this rank determines the group. Rank one gives $C_{p^2}$ and rank two gives $C_p^2$. The program tests divisibility by computing the elements of order dividing $p$ inside $pB$. It checks the answer against independently certified forms of the maximal order. [Checked dimension formula](InertiaForm.lean) · [Computation](check-inertia-form.gp)

At $p=3$, interchanging the form variables with a sign and then reducing the middle coefficient gives the particularly simple choices
\[
 [9,3,(1-9D)/4]\quad(D\text{ odd}),\qquad
 [9,-6,1-9D/4]\quad(D\text{ even}).
\]
At $D=-1967$ the marked form is $[9,3,4426]$. The only cubes in the 3-primary group are the principal class and the two reduced forms $[64,\pm47,631]$. At $D=-3896$ the marked form is $[9,-6,8767]$, and $[31,2,2545]$ is an explicit cube root. Both base class numbers are 36 and both groups $B$ are $C_9\times C_3$. The respective base groups are $C_9$ and $C_3^2$. This explains how the two bases can differ even when every positive-layer coinvariant group and norm map agrees. [All-level comparison](ShapePrecision.md#a-fixed-space-mean-over-all-imaginary-quadratic-fields) · [Check the cube and the three-element list](check-inertia-form.gp)

## What the cube test counts

Let $p=3$ split and write $T=|\mathrm{Cl}(K)[3]|$. The number of cubic fields of discriminant **exactly $81D$** is $T$ when the marked form has no cube root and zero when it has one. Indeed the number of order-three characters up to inversion in the order of conductor nine is $(|B[3]|-1)/2$. The corresponding number for the maximal order is $(T-1)/2$. The intermediate order of conductor three adds no 3-primary characters, since its local kernel has order two. The difference is therefore $(|B[3]|-T)/2$, giving the claimed dichotomy by the rank formula. The correspondence between ring class groups and cubic fields is classical. [Bhargava and Varma, Proposition 35](https://arxiv.org/pdf/1401.5875)

This gives an exact counting identity without a class-group calculation upstairs. Let $C(X)$ count complex cubic fields of negative fundamental discriminant of magnitude at most $X$. Let $W(Y)$ count complex cubic fields of discriminant of magnitude at most $Y$ that are totally ramified cyclic at 3 and nowhere else totally ramified. Let $N(X)$ count the imaginary quadratic fields. For the number $F_n$ of fixed vectors on the class group modulo three at any positive cyclotomic layer,
\[
 \sum_{|D|\le X}F_n(D)=N(X)+2C(X)+2W(81X).
\]
At a split 3, a ramified cyclic cubic local extension of $\mathbf Q_3$ has conductor nine and discriminant $81$. Local reciprocity gives this from the exponent-three quotient of the principal units. Conversely a cubic field counted by $W$ has quadratic resolvent split at 3, with cubic discriminant $81$ times its fundamental discriminant. At the other primes this is the usual fundamental-discriminant criterion in the cubic correspondence. The finite census omits $-3,-4$, each of which contributes one to both sides. Its two counts are 25,009 and 21,467, giving $60{,}798+2(25{,}009+21{,}467)=153{,}750$. The fundamental-discriminant count also agrees with the independent first-inert-prime census. [Full census](check-shape-split-mean.gp) · [Independent cubic count](FirstInertPrimeExamples.txt)

In particular the all-field mean $11/4$ has a negative secondary term. Denote by $b_C,b_W$ the secondary coefficients in the signed complex cubic counts $C(Y),W(Y)$, with their own discriminant cutoff $Y$. Both coefficients are negative by the local mass formula. Bhargava, Taniguchi and Thorne apply because only the specified set of totally ramified algebras at 3 is exceptional in the second count. Combining their estimates with $N(X)=(3/\pi^2)X+O(\sqrt X)$ gives
\[
 \sum_{|D|\le X}F_n(D)
 =\tfrac{11}{4}N(X)+2\big(b_C+81^{5/6}b_W\big)X^{5/6}
   +O_\varepsilon(X^{2/3+\varepsilon}).
\]
The correction also gives the direction of bias of the weighted cube test. Put $t_0=3^{-1/3}$, $U=(1+t_0)(1+t_0^2)$ and $R=(1+t_0)^2/3$. The unnormalized secondary mass at 3 for $C$ is $U+R$. The split unramified types have combined mass $U/2$. For $W$ the three cyclic ramified algebras each have one twenty-seventh of the totally ramified mass $(1+t_0)/9$. Thus $81^{5/6}b_W/b_C=t_0^2(1+t_0)/(U+R)$. If $J$ denotes the noncube event, the unrestricted split population satisfies
\[
 \sum_{\substack{|D|\le X\\3\ \mathrm{split}}}
 T(D)\big(\mathbf1_J-\tfrac12\big)
 = |b_C|\,\frac{(1+t_0)(1-t_0^2)}{2(U+R)}X^{5/6}
   + O_\varepsilon(X^{2/3+\varepsilon}).
\]
Indeed the left side equals $W(81X)-N_{\rm split}(X)/2-C_{\rm split}(X)$, where the last count restricts $C$ to split quadratic resolvent at three. The coefficient is positive. Thus the weighted noncube share tends to one half from above. At 200,000 the observed excess in the displayed sum is $21{,}467-41{,}678/2=628$. [Bhargava, Taniguchi and Thorne, Theorem 1.3](https://arxiv.org/pdf/2107.12819) · [Taniguchi and Thorne, local secondary masses in §6.2](https://arxiv.org/pdf/1102.2914)

These counts allow arbitrary class number. The Cohen–Lenstra order-nine frequency requires the cube test and the order of $B$ jointly, in particular among the fields with $B=C_9\times C_3$. In that ambiguous part of the split sample, 104 marked forms are cubes and 589 are noncubes. The prime-three test covers 22,804 split fields through 200,000. The tests at five and seven cover the 2,535 and 2,661 split fields through 20,000 for those primes. The limiting frequency on the exact slice remains open. [Reproduce all three prime tests](check-inertia-form.gp)

Syxtek (GitHub **Atlascassiel**), with Codex. The arithmetic uses ring class field theory, the cubic field correspondence and the cited counting theorems. I worked out the marked form, matched it to the cyclotomic fixed space, and tested its divisibility at three primes. The formal file verifies the polynomial identity and both vector-space dimension steps. [Formal lemmas](InertiaForm.lean) · [Problem and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
