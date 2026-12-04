# Short pairs in the three-generator moment

The count $G_2(X)$ below now exceeds every fixed multiple of $X^{1/4}$ as $X$ grows. Each plane in the new lower bound passes every pair cutoff. [Surviving-plane theorem](MovingPlaneSieve.md)

I prove a power-saving estimate for the mean number of surjections from imaginary quadratic class groups onto $C_3^3$. Remove every ordered independent triple whose span contains a pair of distinct order-three lines with product of least ideal norms at most $X^{27/40}$. On $X<|D|\le2X$, the removed contribution to the mean is $O_\epsilon(X^{-43/30000+\epsilon})$. Here $C_3^3$ is a product of three cyclic groups of order three. The mean of the surviving triples remains open. [Short-pair estimate](PairLatticeBound.md) · [Chan and Koymans, Theorem 1.1](https://arxiv.org/pdf/2505.00611) · [Lean lemmas](ResidualPlanes.lean)

At two generators, a different cutoff gives an exact counting target with a power-saving error. It keeps a two-dimensional space only if every one of its six line pairs passes. The finite check constructs those spaces directly from ideals, including in fields where several such spaces intersect. [Shared-factor estimate](CommonFactorCollision.md) · [Reproduction](check-residual-planes.py)

## How a pair affects a triple

Let $V_D=\mathrm{Cl}(D)[3]$ be the elements killed by three in the ideal class group, written as a vector space over $\mathbb F_3$. Put $h_3(D)=|V_D|$. A line is one nonzero class up to inversion. By the structure theorem for finite abelian groups, the number of surjections onto $C_3^k$ equals the number of ordered independent $k$-tuples in $V_D$. The cardinalities agree without choosing an identification with the dual space.

Two distinct lines span a unique plane $P$. It contains nine vectors and four lines. Every vector outside $P$ extends $P$ to a unique three-dimensional space. Each such space has exactly $27-9=18$ vectors outside $P$. Thus $P$ belongs to $(h_3(D)-9)/18$ three-dimensional spaces. A three-dimensional space has $(27-1)(27-3)(27-9)=11232$ ordered bases. It follows that exactly $624(h_3(D)-9)$ ordered triples span a space containing a **specified pair**. A triple can be counted more than once when several pairs are short. Summing gives an upper bound.

Let $B(X,H)$ be the sum over fields of the number of unordered line pairs whose least ideal norms have product at most $H$. Let $E_3(X,H)$ count the triples whose span contains at least one such pair. The earlier rectangular lattice estimate gives the bound for $B$ below. Chan and Koymans prove $h_3(D)\ll |D|^{0.3194}$, using the absolute value of the squarefree radicand in their statement. The radicand has absolute value at most $|D|$. Consequently

$$
\begin{aligned}
 B(X,H)&\ll_\epsilon X^\epsilon
 \left(H^{3/2}X^{-1/3}+H^3X^{-3/2}\right),\\
 E_3(X,H)&\ll_\epsilon X^{1597/5000+\epsilon}
 \left(H^{3/2}X^{-1/3}+H^3X^{-3/2}\right).
\end{aligned}
$$

For fixed $\delta>0$, this gives $E_3(X,H)=o(X)$ whenever $H\le X^{15209/22500-\delta}$. The binding exponent solves $1597/5000+3\alpha/2-1/3=1$. At $H=X^{27/40}$ the two normalized exponents are $-43/30000$ and $-389/2500$. At the smaller scale $H=CX^{2/3}$, with fixed $C>0$, the normalized bound improves to $O_{C,\epsilon}(X^{-209/15000+\epsilon})$. There are asymptotically $3X/\pi^2$ negative fundamental discriminants in the interval, so normalization by the field count has the same rates. [Complete proof of the input for $B$](PairLatticeBound.md) · [Pointwise torsion theorem](https://arxiv.org/pdf/2505.00611)

## A precise two-generator target

In this paragraph fix the margin $\delta=1/60$. Use $a,b,r,s,t$ as in the common-factor estimate. Call an unordered pair bad if at least one of these conditions holds.

- $ab\le X^{49/60}$.
- $r^2s\ge X^{4/15}$.
- Both $rs\,t^{2/3}\ge X^{11/60}$ and $rs^2t^3\ge X^{31/60}$.

The short-pair estimate bounds the first count by $O_\epsilon(X^{19/20+\epsilon})$. The shared-norm estimate bounds the second by $O_\epsilon(X^{29/30+\epsilon})$. The two-quantity estimate bounds the third by $O_\epsilon(X^{59/60+\epsilon})$. Every bad pair belongs to one plane. Removing that plane discards at most $48=(9-1)(9-3)$ ordered bases. [Derivation of the two common-factor bounds](CommonFactorCollision.md)

Write $G_2(X)$ for the number of surviving planes summed over the fields in the interval. Then

$$
0\le \sum_D \#\operatorname{Sur}(\mathrm{Cl}(D),C_3^2)-48G_2(X)
\ll_\epsilon X^{59/60+\epsilon}.
$$

The remaining rank-two mean equals one precisely when $G_2(X)\sim X/(16\pi^2)$. For rank three the corresponding count, after the short-pair cutoff in the first paragraph, would need to be asymptotic to $X/(3744\pi^2)$. Both are open. The original statement asks for the limiting frequency of every finite abelian group at every odd prime. [Original problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Moment reduction](RankSliceMoments.md)

There is now an explicit infinite family inside this remaining count. All six pairs survive for every sufficiently large field in its sector. [Counting proof and coprimality fraction](SurvivingOcticPlanes.md)

## The finite test

For a pair of classes $x,y$, the four lines in its plane have representatives $x,y,x+y,x-y$ in additive notation. The other representatives are their negatives. The program computes $x+y$ and $x-y$ by exact ideal composition and Gauss reduction. To extend a plane by a line $z$ outside it, it takes $z$, the four old lines, and the eight lines represented by $x+z,x-z$ for the four old representatives $x$. This gives all thirteen lines of the three-dimensional space. It checks the multiplicities before counting. [Finite-space proof](ResidualPlanes.lean) · [Integer and PARI checks](check-residual-planes.py)

- In $1024<|D|\le131072$, 310 fields have two independent lines. They contain 310 planes. Sixteen planes pass every rank-two cutoff. For $D=-45131$, the least norms are $69,87,93,111$. Every pair has $r=1$, $s=3$, $t=1$, and all six pairs survive.
- In $2^{21}<|D|\le2^{24}$ the cubic Hessian count found 60 fields with at least thirteen order-three lines. Reduced forms and certified PARI class groups confirmed rank three for each field. Their 780 planes include 170 with all six pairs retained. In 29 fields a pair passed the separate shortness test $ab\le X^{27/40}$, so the corresponding three-dimensional space was removed from the triple count.
- The fields with $D=-3321607$ and $D=-3640387$ both have 3-primary group $C_9\times C_3\times C_3$. The first field has zero surviving planes and the second has four. One retained plane in the latter field has least norms $337,521,787,941$. These examples distinguish plane membership from the complete field's class-group shape. [Counts and example forms](ResidualPlaneCheck.json)

The new run certified 370 selected groups with PARI. The earlier census independently certified every one of the 39,525 fields in the smaller interval. The six Lean declarations cover the four directions in a plane, a counting inequality for discarded planes, the number of directions in the quotient by a plane, the incidence arithmetic, the summed triple bound, and the normalized leading exponent. The analytic input is the cited pointwise theorem and the earlier written lattice argument. [Complete small census](CommonFactorPairCheck.json) · [Lean source and axiom lists](ResidualPlanes.lean)

To reproduce the calculation, run `python check-residual-planes.py --gp gp` in this directory. With the pinned Lean 4.33.1 and Mathlib available, run `lean ResidualPlanes.lean`.

Syxtek (GitHub **Atlascassiel**), with Codex. The lattice method originates in the work of D. R. Heath-Brown and L. B. Pierce. The rank-three saving uses Stephanie Chan and Peter Koymans’s pointwise improvement. Earlier contributors on the registered problem include perturbedmuffin and xor2k. [Heath-Brown and Pierce](https://arxiv.org/pdf/1409.3177) · [Earlier contributions](QuadraticExcessFirstMoment.md)
