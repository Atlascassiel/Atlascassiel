# Read the order and 3-rank in one real quadratic order

One real quadratic order determines both the order and the rank of the 3-primary class group of an imaginary quadratic field. For a negative fundamental discriminant $D<-4$, use the order of **positive discriminant $-27D$**. Its 3-rank gives the imaginary 3-rank. A signed sum of its continued-fraction digits gives the imaginary class number exactly. Together these identify all cyclic and all elementary abelian 3-groups, including the two groups of order nine. Their frequencies across all discriminants remain open. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [What can be counted using finitely many digits](CubicSquareRootPhases.md)

## The two quantities

Write $\Delta=-27D$, $s=(D/3)$ for the quadratic residue symbol, and $B=\operatorname{Pic}(\mathcal O_\Delta)$ for the ordinary group of invertible ideal classes of the real order. Write $A$ for the 3-primary part of the imaginary class group. Then

$$
 |A[3]|=|B[3]|,\qquad
 S(\Delta)=2(4-s)h(D).
$$

Here $H[3]$ means the elements killed by three. To form $S(\Delta)$, enumerate the positive integers $a,b,m$ with $b^2+4am=\Delta$, $|a-m|<b$, and $\gcd(a,b,m)=1$. For each add

$$
 \eta(a,b,m)
 \left\lfloor\frac{b+\sqrt{\Delta}}{2a}\right\rfloor,
 \qquad
 \eta(a,b,m)=
 \begin{cases}
 \chi_3(a)&3\nmid a,\\
 \chi_3(-m)&3\mid a ,
 \end{cases}
$$

where $\chi_3(1)=1,\ \chi_3(2)=-1$ on residues modulo three. These are precisely the reduced real quadratic irrationals $(b+\sqrt{\Delta})/(2a)>1$ with conjugate in $(-1,0)$. Their primitive form is $[a,b,-m]$, up to the sign convention for its middle coefficient. Modulo three a nonzero represented unit has the sign displayed above because the discriminant vanishes modulo three. A positive represented integer coprime to the discriminant can be chosen in that residue. This evaluates the genus character for the two negative discriminants $-3,D$. [Kaneko and Mizuno, Theorems 2–3 and the definition of the genus character](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/4753061/066.pdf)

**Order.** Apply their Theorem 3 with $d_1=-3,d_2=D,f_0=3$. Its ordinary class-number factor is $24h(-3)h(D)/(6\cdot2)=2h(D)$. At three the single local factor is $((1-s)-3(3-s))/(1-3)=4-s$. This proves the second formula. At the smaller discriminant $-3D$, the same identity with $f_0=1$ gives $2h(D)$. Both evaluations include fields with $3\mid D$. The fields of discriminants $-3,-4$ have class number one. [Kaneko and Mizuno, Theorem 3, including common prime factors](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/4753061/066.pdf)

**Rank.** Let $d$ be the fundamental discriminant of the real mirror $\mathbf Q(\sqrt{-3D})$, and let $N_3(t)$ count cubic fields of discriminant exactly $t$. Ohno and Nakagawa give $N_3(D)=N_3(d)+N_3(-27D)$. The conductor of $\mathcal O_\Delta$ in its maximal order is three if $3\nmid D$, and nine otherwise. In the second case $3\nmid d$, and the class-group kernel at conductor three has order dividing $3-(d/3)$, which is two or four. Thus there are no cubic characters at that intermediate conductor beyond those at conductor one. By the ring class correspondence, $(|B[3]|-1)/2=N_3(d)+N_3(-27D)$. The imaginary maximal-order correspondence gives $(|A[3]|-1)/2=N_3(D)$. Narrow and ordinary class groups have the same odd part. This proves the first formula. [Ohno–Nakagawa, Theorem 1.1 of Cohen, Rubinstein-Salzedo and Thorne](https://thornef.github.io/ohno-nakagawa3.pdf) · [Bhargava and Varma, Proposition 35](https://arxiv.org/pdf/1401.5875)

For example, $v_3(h)=2$ and $|B[3]|=9$ specify $C_3\times C_3$. With $|B[3]|=3$ they specify $C_9$. For any $e\ge1$, the same two tests with $v_3(h)=e$ specify $C_{3^e}$ when the rank is one and $C_3^e$ when the rank is $e$. Above order 27 the order and rank can admit more than one intermediate shape. [Exact digit and rank checks](check_mirror_periods.py) · [Independent cubic counts](check-mirror-period-ranks.gp)

## Two scalar tests settle the ambiguous split fields

Suppose three splits in the imaginary field and $9\parallel h(D)$. In this case $d=-3D$, and the real mirror is ramified at three. Its maximal order has 3-rank zero, one or two. Reflection and the exact base order force $C_9$ at rank zero and $C_3^2$ at rank two. At rank one, take a fundamental unit $\epsilon$. Choose an ideal $\mathfrak a$, prime to three, generating the maximal order's subgroup killed by three, and write $\mathfrak a^3=(\alpha)$. The base is $C_3^2$ **exactly when both $\epsilon$ and $\alpha$ reduce to scalars modulo three**. In the integral basis $1,\omega_d$, “scalar” means that the coefficient of $\omega_d$ vanishes modulo three.

Indeed, the group of local units modulo scalar units, $(\mathcal O_d/3)^\times/(\mathbf Z/3)^\times$, is $C_3$. The real order of discriminant $9d=-27D$ maps onto the real maximal-order class group. Its kernel is this local group modulo the image of the global units. A nonscalar $\epsilon$ kills the kernel. For scalar $\epsilon$, the kernel is $C_3$. The cube of a lift of $[\mathfrak a]$ is the class of $\alpha$ in that kernel, up to inversion. It vanishes precisely for scalar $\alpha$. The lift then has order three and supplies a second independent 3-class together with the kernel. Otherwise every lift has order nine and the rank stays one. Replacing $\alpha$ by a unit multiple makes no difference when the unit test passes. [Kopp and Lagarias, Theorem 6.5](https://arxiv.org/abs/2212.09177)

This also identifies the earlier **imaginary** marked cube with a classical rank jump. Write $T=|A[3]|$ and $U=|\operatorname{Cl}(\mathcal O_d)[3]|$. Apply Ohno–Nakagawa to the *positive* discriminant $d$. It gives $N_3(D)+N_3(81D)=3N_3(d)+1$. Therefore the fixed-space size from the cyclotomic calculation is $T+2N_3(81D)=3U$ at every positive layer. The earlier marked form is a cube exactly when $T=3U$. At equal ranks its class has no cube root. [Earlier marked form and fixed-space calculation](InertiaForm.md) · [Reflection identity](https://thornef.github.io/ohno-nakagawa3.pdf)

Through $|D|=200{,}000$ the exact order-nine split sample has **1,438** fields of real mirror rank zero, **693** of rank one, and **5** of rank two. In the middle group the unit obstructs a second class in **470** fields. The unit is scalar but the ideal generator obstructs it in **119**. Both are scalar in **104**. Thus $104+5=109$ split fields have $C_3^2$. At $D=-3896,-13955$ the ordinary imaginary class number is 36 in both, the real mirror groups are both $C_6$, and both fundamental units are scalar. The ideal test gives opposite answers. These fields have respectively four and one cubic fields of their negative discriminant. [Certified real groups, ideal powers and independent cubic counts](check-mirror-period-ranks.gp)

## An exact cutoff for computing the full sum

Subtract one from every digit. The constant terms cancel because the involution $(a,b,m)\mapsto(m,b,a)$ reverses the genus sign. If both $a,m$ are units at three, $am\equiv-b^2\equiv-1\bmod3$. If one is divisible by three, the definition uses the opposite sign of the other. Primitivity excludes two nonunits. For $a>\sqrt{\Delta}/2$ the digit is exactly one, since the reduced number lies strictly between one and $\sqrt{\Delta}/a<2$. Consequently the **complete** sum is the sum of the signed digits minus one, with $a<\sqrt{\Delta}/2$. This cutoff recovers the needed residue exactly. Both discriminants in all 3,648 small fields passed an independent equality check. In the companion calculation the six short digits all have positive sign, so centering subtracts six. The same obstruction modulo three holds for the centered short sum. [Reproducible comparison](check_mirror_periods.py)

## The two limits still needed at order nine

Let $N$ count all imaginary fields through $X$. Let $M$ count those for which $9\parallel S(-27D)/(2(4-s))$. Let $P$ count the complex cubic fields whose fundamental discriminant passes the same test. Each selected imaginary field contributes one cubic if its 3-group is $C_9$ and four if it is $C_3^2$. The two type counts are exactly $(4M-P)/3$ and $(P-M)/3$. If $\gamma_3=\prod_{j\ge1}(1-3^{-j})$, their Cohen–Lenstra limits are equivalent to $M/N\to3\gamma_3/16$ and $P/N\to\gamma_3/4$. All three splitting cases enter these limits. At split three the test is $S(-27D)\bmod81\in\{27,54\}$.

I tried testing these residues by retaining the digits with leading coefficient $a\le A$. For every fixed $A$, the mean number of cubic fields in each positive-density residue bin of this approximation tends to one half. In the true order-nine set each field contributes at least one. The proof of cancellation for the short sum and a quantitative obstruction for growing $A$ are in the companion calculation. The next unresolved estimate is the residue of the **full** contribution from the larger coefficients under the ordinary and cubic-field counts above. [Square-root phase theorem and failures of the short test](CubicSquareRootPhases.md)

Syxtek (GitHub **Atlascassiel**) with Codex. The reflection and genus character identities are due to the cited authors. The pinned Lean kernel verified six supporting identities, including a complete finite residue count. The number-theoretic deductions are written proofs. The independent programs checked both real discriminants against definite forms and the real order ranks against cubic-field counts for all 3,648 fields with $4<|D|\le12{,}000$. The Activity includes @perturbedmuffin’s observation about the information in the first torsion mean. [Lean source](MirrorPeriods.lean) · [Problem Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
