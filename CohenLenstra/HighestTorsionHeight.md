# The negative secondary term survives counting each quadratic field once

I proved a two-term count for **distinct imaginary quadratic fields** that have a sufficiently small ideal class of a given odd order. At order three, the negative term of size $X^{5/6}$ survives even if I remove every detected field that has a second order-three inverse pair with least ideal norm at most $X^{3/8}$. The first term at my chosen cutoff has size $X^{17/20}$. This identifies a family of distinct fields that carries the classical negative correction. The family has density zero, and the limiting frequency of a trivial 3-part in the full family remains open. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier leading term and collision bound](CriticalTorsionNorms.md)

## What is counted

Fix a nonzero nonnegative smooth function $\phi$ supported in a compact subset of $(1,2)$. Give the field $\mathbb Q(\sqrt{-d})$ weight $\phi(d/X)$, where $d$ is squarefree and $d\equiv2\bmod4$. Its fundamental discriminant is $-4d$. All powers of $X$ below refer to the **radicand** $d$. For a nonidentity ideal class $C$ of exact order $k$, let $a(C)$ be the smallest norm of a nonzero integral ideal in that class. Conjugation gives $a(C)=a(C^{-1})$. Define one mark to be the unordered pair $\{C,C^{-1}\}$. Its height is $h=\sqrt d/a(C)$. Let $H_k(d)$ be the largest height of these marks, or zero if the field has none.

Choose a smooth nondecreasing function $0\le\psi\le1$, zero on $[0,1]$ and equal to one for all sufficiently large arguments. Count each field with weight

$$
 S_k(X,T)=\sum_{\substack{d\equiv2\bmod4\\d\ {\rm squarefree}}}
       \phi(d/X)\,\psi\big(H_k(d)/T\big).
$$

This has a probability interpretation. Draw the field with probability proportional to $\phi(d/X)$, and draw one independent random number $U$ uniformly in $(0,1)$. Keep the field when $U<\psi(H_k(d)/T)$. Then $S_k$ divided by the total field weight is the probability of keeping it. A field with ten eligible classes still receives at most one unit of detection weight.

## The two terms

Put $\beta_k=1/2+1/k$, $\kappa_k=1/2-1/k$, and $\widetilde f(s)=\int_0^\infty f(v)v^{s-1}\,dv$. Let $T=cX^\theta$ with fixed $c>0$. For $k=3$ use $2/15<\theta<1/6$. For each odd $k\ge5$ use

$$
 \max\!\left\{\kappa_k-\frac{2}{k^2},
       \frac{k/2-\beta_k}{k+2}\right\}<\theta<\kappa_k.
$$

These intervals are nonempty. For the collision threshold, the distance to the upper endpoint is $(k-2)/(2k(k+2))$. Within these ranges,

$$
 S_k(X,T)=A\,\frac XT+B_k X^{\beta_k}+o(X^{\beta_k}),\qquad
 A=\frac{3}{\pi^3}\widetilde\phi(1)\widetilde\psi(-1),\qquad
 B_k=\frac{c_k}{2}\widetilde\phi(\beta_k)<0. \tag{1}
$$

Here $c_k$ is the explicit constant in Bob Hough's Theorem 2.4. For example,

$$
 c_3=\frac{\Gamma(1/6)\zeta(1/3)}{3\pi^{3/2}\Gamma(2/3)}
 (1-2^{1/3}+2^{2/3})
 \prod_{\ell>2\ {\rm prime}}\!
 \left(1-\frac{\ell^{-2/3}+\ell^{-1}}{\ell+1}\right).
$$

**The marked count.** Above height one, every contributing primitive ideal is the unique reduced representative in its class. A modular transformation with nonzero lower-left entry sends a point of height $h>1$ to height at most $1/h$. An integral horizontal translation is already identified in the strip. Thus Hough's sum over ideals at these heights counts each of the two inverse classes once. They have the same weight. Dividing his sum by two gives the expansion on the right of (1) for the sum over marks. For $k\ge5$ this uses Theorem 2.4 inside its range. The choice of $\theta$ also lies above $1/2-1/(k-2)$, as in his zero-frequency estimate. [Hough, definitions and Theorems 2.4 and 3.2](https://arxiv.org/pdf/1005.1458#page=7)

The printed Theorem 2.4 starts at $k=5$. For **$k=3$**, use Hough's Propositions 6.1 and 6.2 at frequency zero. They allow odd $k\ge3$ and keep the term $\psi(\infty)c_3\widetilde\phi(5/6)X^{5/6}$. Here $\psi(\infty)=1$. In his proof of Theorem 3.1 choose the square sieve cutoff $Z=T^{3/4}X^{1/8-\eta}$, with a sufficiently small fixed $\eta>0$. The sieve and nonzero dual terms have bounds $O_\epsilon(X^{7/8+\epsilon}T^{-7/4}+X^{3/4+\epsilon})$, after absorbing the choice of $\eta$. Both are below the secondary scale for $\theta>2/15$. The Mellin contour also has a power saving there because $T/X^{1/6}$ tends to zero by a fixed power. This keeps the secondary residue for a height weight equal to one near infinity. The complete cubic-field secondary term is due independently to Taniguchi and Thorne and to Bhargava, Shankar and Tsimerman. [Hough, Propositions 6.1–6.2 and zero-frequency proof](https://arxiv.org/pdf/1005.1458#page=18) · [Taniguchi and Thorne](https://arxiv.org/abs/1102.2914) · [Bhargava, Shankar and Tsimerman](https://arxiv.org/abs/1005.0672)

**Passing to distinct fields.** Write $m$ for the number of inverse pairs in one field with $h>T$. Subtracting the greatest of their weights from their sum costs at most $\max(m-1,0)\le\binom m2$. If $m=0$ the cost is zero. In every qualifying pair both norms are at most $\sqrt{2X}/T$. The signed-divisor bound for two distinct inverse pairs killed by $k$, summed over all fundamental discriminants of size comparable to $X$, gives

$$
 \#\{\text{pairs of marks with both heights above }T\}
 \ll_{k,\epsilon} X^{-1+\epsilon}
        \left(\frac{X}{T^2}\right)^{1+k/2}
 = O_{k,\epsilon}(X^{k/2+\epsilon}T^{-(k+2)}).
$$

For clarity, the bound comes from two generator equations $x^2+dy^2=a^k$ and $u^2+dz^2=b^k$ in this family. The integer $(zx-yu)(zx+yu)=z^2a^k-y^2b^k$ is nonzero for distinct inverse pairs. If it vanished, after orientation the two generators would differ by a rational factor. Ramification indices divide two, and $k$ is odd. Ideal valuations would force the rational factor to be a $k$th power and the two classes to agree up to inversion. Each choice of $a,b,y,z$ therefore has $O_{k,\epsilon}(X^\epsilon)$ factorizations and determines at most that many fields and oriented marks. There are $O((ab)^{k/2}/X)$ choices for the positive $y,z$. Summing over $ab\le L$ gives $O_{k,\epsilon}(X^{-1+\epsilon}L^{1+k/2})$. This upper bound still holds on the specified congruence family. In the range of (1) the cost is $o(X^{\beta_k})$. [Full ideal argument](CriticalTorsionNorms.md#a-bound-for-two-classes-in-the-same-field) · [Lean weight inequalities](HighestTorsionHeight.lean)

## An order-three field with its small class isolated

Take $k=3$ and $T=X^{3/20}$. A detected mark has norm $a\le\sqrt2 X^{7/20}$. Discard a field if it has a second inverse pair of order three with least norm $b\le X^{3/8}$. For large $X$ this threshold is greater than every detected norm. Two different inverse pairs at order three are linearly independent in the 3-torsion. Every excluded field supplies an ordered pair with $ab\ll X^{7/20+3/8}$. Applying the same divisor bound gives a total excluded field weight

$$
 O_\epsilon\!\left(X^{-1+(7/20+3/8)(5/2)+\epsilon}\right)
 =O_\epsilon(X^{13/16+\epsilon})
 =o(X^{5/6}).
$$

Both terms in (1) therefore survive this exclusion. The result also holds with any fixed constant times $X^{3/8}$, and with $X^t$ for $7/20<t<23/60$. It controls the norms of other classes. The field can have 3-rank greater than one through larger norms. [Verified exponent identities](HighestTorsionHeight.lean)

This gives a cancellation in an unrestricted arithmetic sum. Let $M_3(X)$ count **all** inverse pairs of order three with the same field weight $\phi(d/X)$. Let $S_3^{\rm iso}$ be the isolated field weight just proved. Hough identifies $c_3$ with the secondary coefficient for the total number of order-three elements in this congruence family. The leading mean is one such element per field, and the squarefree radicands have density $2/\pi^2$. Thus subtracting the isolated fields from the unrestricted mark count gives

$$
 M_3(X)-S_3^{\rm iso}(X,X^{3/20})
 = \frac{\widetilde\phi(1)}{\pi^2}X-A X^{17/20}+o(X^{5/6}).
$$

The $X^{5/6}$ terms cancel because the two counts have the same coefficient $c_3\widetilde\phi(5/6)/2$. Other inverse pairs in a detected field still contribute to $M_3$. [Hough, remark after Theorem 2.4](https://arxiv.org/pdf/1005.1458#page=7) · [Taniguchi and Thorne, second term and local specifications](https://arxiv.org/abs/1102.2914)

**A conditional probability.** Keep the same $d$ and random threshold $U$ when raising the height cutoff from $T$ to $vT$, for fixed $v>1$. The second detection event is contained in the first. Applying (1) twice and dividing gives

$$
 \Pr(\text{detected at }vT\mid\text{detected at }T)
 =\frac1v+\left(1-\frac1v\right)\frac{B_k}{A}
       \frac{T}{X^{\kappa_k}}
       +o\!\left(\frac{T}{X^{\kappa_k}}\right).
$$

At order three and $T=X^{3/20}$ the correction is negative and decays as $X^{-1/60}$. The field counted at most once and the common random threshold are needed for this probability interpretation. It uses smooth weights at both thresholds. [Exact finite ratio identity](HighestTorsionHeight.lean)

## Exact checks and two fields to inspect

I tested orders 3, 5, 7 and 9 in eight runs. One program enumerated reduced forms by their three integer coefficients and tested their powers by Gauss composition. A second enumeration generated torsion elements from each class group's invariant factors and generators. Their full lists agreed throughout the norm ranges tested. The runs covered 21,275 different fields and 50,646 field–order comparisons. They found 2,697 marks above the chosen heights in 2,595 field occurrences. I used rational height weights for the finite inequalities. The analytic formula uses the smooth height test specified above. [PARI/GP program](check-highest-torsion.gp) · [Complete output](HighestTorsionExamples.txt)

At $X=80{,}000$, $k=3$ and $T=4$, the two enumerations found 855 marks in 847 fields. Of those fields, 806 had exactly one inverse pair with least norm at most 137. Two examples show both ways a height cutoff can affect the count. [Exact field invariants and reduced-form coefficients](HighestTorsionExamples.txt)

| Radicand $d$ | Class group | Least norms of the four order-three inverse pairs | What the cutoff detects |
|---:|---|---|---|
| 84,454 | $C_{78}\times C_3$ | 70, 145, 209, 214 | Only norm 70 passes $h>4$. It is also the only norm at most 137, although the field has 3-rank two. |
| 94,022 | $C_{42}\times C_6$ | 47, 63, 202, 249 | Norms 47 and 63 both pass $h>4$. They contribute two marks in one field. |

For example, $16\cdot70^2<84{,}454<16\cdot145^2$ verifies the first height test using integers alone. Seven lemmas passed the Lean 4.33.1 kernel. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. [Finite Lean proofs](HighestTorsionHeight.lean)

## What remains for the conjecture

The small-ideal family has total weight of order $X^{17/20}$ at this cubic cutoff. The original statement needs limiting frequencies in a family of order $X$. At three, even the frequency of fields whose class numbers are indivisible by three is unknown. The exact missing quantity can be written as the mean excess of cubic extensions attached to the same quadratic discriminant. This calculation bounds the loss from repeated **small** classes below the secondary scale. An independent class can still have norm comparable to $\sqrt d$. Counting those repetitions across the full range is the outstanding arithmetic step. [Exact missing arithmetic estimate](QuotientResidueTests.md#what-remains-at-three)

I derived the field count, the isolation estimate, and the conditional probability as Syxtek (GitHub **Atlascassiel**), working with Codex. Hough supplies the marked analytic estimates and negative coefficient. Cohen and Lenstra proposed the full distribution. Lean and Mathlib check the finite identities. The analytic and ideal-theoretic arguments are written proofs. [Hough's paper](https://arxiv.org/abs/1005.1458) · [Cohen and Lenstra](https://doi.org/10.1007/BFb0099440)
