# Reading the whole class group on the quadratic mirror

At discriminant $-1423$ the 3-class group is cyclic of order nine. At $-4027$ it is $C_3\times C_3$. On the real quadratic fields with discriminants $4269$ and $12081$, respectively, the 3-primary parts of their algebraic $K_{18}$ groups have exactly those two different structures. The scalar class numbers agree. This distinction is visible on the mirror field at every odd prime and finite precision if one retains the unramified character condition. [Special-value calculation of the orders](MirrorSpecialValues.md) · [Independent quartic class group and cubic checks](check-mirror-class-groups.gp)

## Two groups on the mirror

Let $D<-4$ be fundamental, $K=\mathbf Q(\sqrt D)$, $p$ an odd prime, $p^*=(-1)^{(p-1)/2}p$, and $F=\mathbf Q(\sqrt{p^*D})$. Exclude $D=p^*$. Write $A=\mathrm{Cl}(K)_p$ and $R=\mathbf Z/p^k$ for $k\ge1$. Put $i=\varphi(p^k)/2$. Here $A/p^k$ means $A/p^kA$.

The even algebraic $K$-group of the integers of the mirror has the finite quotient
\[
 K_{2i}(\mathcal O_F)/p^k\simeq
 \begin{cases}
 A/p^k, &p\text{ inert or ramified in }K,\\
 (A/\langle[\mathfrak p]_p\rangle)/p^k\ \oplus R,&p\text{ split in }K .
 \end{cases}
\]
Here $[\mathfrak p]_p$ is the $p$-primary component of a prime ideal class above $p$. The isomorphisms describe abelian groups. Meng Fai Lim identifies the finite quotients with twisted class groups and local terms. Jordan, Klagsbrun, Poonen, Skinner and Zaytman treated the quadratic mod-$p$ case and proved the first mean at three. I specialize the twist so the relevant extension is biquadratic at every precision. [Lim, Theorem 4.2 and Corollary 4.3](https://arxiv.org/pdf/2210.00168) · [Jordan, Klagsbrun, Poonen, Skinner and Zaytman, §§2–5 and 9](https://math.mit.edu/~poonen/papers/Kheuristic.pdf)

A second group recovers $A/p^k$ even at split primes. Put $j=3i$. Let $R(j)$ be the cyclic group $R$ with the $j$th power of the cyclotomic Galois action. In $H^1(F,R(j))$ take the classes whose restriction to inertia at **each finite place** is zero. Inertia consists of the local Galois automorphisms acting trivially on the residue field. Write $U_k(F)$ for this subgroup. Then
\[
 U_k(F)\simeq\operatorname{Hom}(A,R)\simeq A/p^k .
\]
The last isomorphism need not be canonical. If the target group $G$ has exponent strictly below $p^k$, the test $U_k(F)\simeq G$ picks out exactly $A\simeq G$. For the site's frequencies the cutoff belongs to $D$. Ordering by the mirror discriminant instead changes the weights at $p$.

## Descent and the local term

Let $T=\mathbf Q(\sqrt{p^*})$, $E=KT=FT$, and let $\sigma$ generate $\operatorname{Gal}(E/F)$. Modulo $p^k$ the $i$th power character of $(\mathbf Z/p^k)^\times$ is the quadratic character cutting out $T$. Its values are $\pm1$. The $j$th power gives the same character. Thus over $E$ both twists become trivial, and passage back to $F$ selects the minus eigenspace of $\sigma$ for the underlying untwisted group. This passage is exact since two is invertible on $p$-primary groups.

The odd part of a biquadratic class group splits into its character components. Extension and norm from an intermediate quadratic field have composites equal to two downstairs and $1+\tau$ upstairs for its involution $\tau$. They identify the invariant primary part with the primary class group of that subfield. This works for ordinary ideals and for ideals after inverting $p$. The minus eigenspace of $\sigma$ has the two components from $K$ and $T$. The second contributes zero. Indeed Minkowski places a representative of every class of $T$ at norm at most $m=\lfloor\sqrt p\rfloor$. The number of ideals in this range is at most $\sum_{b\le m}\lfloor m/b\rfloor\le m(m+1)/2<p$. In particular its class number is prime to $p$.

For the first group, the odd-primary Quillen–Lichtenbaum comparison and cohomological dimension two identify $K_{2i}(\mathcal O_F)/p^k$ with $H^2(\mathcal O_F[1/p],R(i+1))$ in étale cohomology. Over $E$ use the Kummer sequence for $\mu_{p^k}$ and take its minus part. Its class group term is $\mathrm{Cl}(\mathcal O_K[1/p])/p^k$. Inverting $p$ in $K$ kills a principal ideal if $p$ is inert and an ideal class of order at most two if $p$ ramifies. At a split prime it kills $[\mathfrak p]_p$. The remaining Brauer term consists of the local invariants above $p$ with sum zero. Its minus part is one free copy of $R$ if $p$ splits in $K$ and zero otherwise. In the split case $\sigma$ exchanges the two places above $p$ in $E$. In the nonsplit case it fixes every such place, including the case where $F$ itself splits at $p$. A free quotient splits the short exact sequence over $R$. This proves the first formula. [Lim's descent and Kummer sequence](https://arxiv.org/pdf/2210.00168) · [Quadratic Brauer action, Proposition 4.4](https://math.mit.edu/~poonen/papers/Kheuristic.pdf)

For the second group apply restriction in degree one over the quadratic extension $E/F$. On each inertia group the same restriction is injective into the cohomology of its intersection with the absolute Galois group of $E$, since the index divides two. Thus the unramified condition descends in both directions, including at primes over $p$. By class field theory, the unramified characters upstairs are $\operatorname{Hom}(\mathrm{Cl}(E),R)$. Taking the minus part gives exactly the asserted dual of $A$. Real places have no odd-primary inertia to add. This argument distinguishes the ordinary class group from the one obtained after inverting $p$.

For example, at $D=-3299$ and $k=3$ the ordinary group is $C_9\times C_3$, while $K_{18}(\mathcal O_F)/27$ is $C_{27}\times C_3$. The unramified character group on the same mirror gives $C_9\times C_3$. At $D=-11199$ and $p=5$ it gives $C_5^2$ while the even group modulo 25 is $C_{25}\times C_5$. The computation independently determined the involution and its action on certified quartic class group generators and on every prime over $p$. It compared 575 resulting group quotients with the quadratic formulas. It computes the $K$-groups via the cited comparison theorem.

There are also many mirrors whose even group contains two classes of order $m=p^k$ generating $C_m^2$. Prescribe ramification at $p$ in the earlier two-class construction. Then the first formula transfers its quotient onto $C_m^2$ to $K_{\varphi(m)}(\mathcal O_F)/m$. The structure theorem for finite abelian groups gives the stated subgroup in the full group. The mirror correspondence is injective and multiplies absolute discriminants by at most $p$. This gives at least $c_{p,k}X^{1/m}/(\log X)^{1-\eta_{p,k}}$ mirror fields of absolute discriminant at most $X$, with some $\eta_{p,k}>0$. For $p\equiv3\bmod4$ the mirrors are real. [Field-count proof and prior constructions](TwoOddClasses.md)

## Secondary term for the real fields at three

Write $N(Y)$ for the number of positive quadratic fundamental discriminants at most $Y$, omitting $1$. For any $k\ge1$ and $i=3^{k-1}$ sum $|K_{2i}(\mathcal O_F)/3|$ over their real fields. Its leading term is $(9/4)N(Y)$, the known mean. I obtain the correction
\[
 B_0\,\frac{3^{-5/6}(3A+B)+3^{5/6}R_3}{U+R_3}\,Y^{5/6}
   +O_\epsilon(Y^{2/3+\epsilon}).
\]
Here $B_0<0$ is the secondary coefficient in the ordinary imaginary-field sum of $|\mathrm{Cl}(K)[3]|-1$. Write $z=3^{-1/3}$, $A=(1+z)^3/6$, $B=(1+z)(1+z^2)/2$, $C=(1+z^3)/3$, $U=A+B+C$ and $R_3=z^3(1+z)^2$. The corresponding sum of $|U_1(F)|$ has leading term $2N(Y)$ and secondary multiplier $(3^{-5/6}U+3^{5/6}R_3)/(U+R_3)$ times $B_0$. The difference between the two sums, after subtracting $N(Y)/4$, has a **negative** leading term because the difference of the secondary multipliers is $3^{-5/6}z(1+z)/(U+R_3)>0$. [Main means and local conditions](https://math.mit.edu/~poonen/papers/Kheuristic.pdf) · [Local secondary masses, Theorem 1.3 and Table 1](https://arxiv.org/pdf/2107.12819) · [Normalization of $B_0$](ReflectionWeights.md)

To verify the calculation, the negative discriminant cutoff is $Y/3$ when $3\nmid D$ and $3Y$ when $3\mid D$. Under the real ordering the imaginary prime is split, inert or ramified in limiting fractions $1/8,1/8,3/4$. Their even-group means are $4,2,2$. For each field with a split prime, inverting three retains only unramified cubic characters trivial on that ideal class. The associated cubic fields have splitting type $(111)$, with secondary mass $A$. The free local summand multiplies their count by three. For inert primes all cubic fields of type $(21)$ count, with mass $B$. For ramified primes the partial ramification mass is $R_3$. The constant contributions from counting the quadratic fields have error $O(\sqrt Y)$ for these local specifications. Summing the three secondary terms with the two distinct cutoffs gives the formula. The strict group uses all three unramified masses. The identity $2A-C=z(1+z)$ gives the signed difference. The finitely many exceptional fields affect the formulas by $O(1)$.

At $Y=100{,}000$ there were 30,394 real fields. Their strict total was 54,816 and their even-group total was 61,546. The difference was 6,730. The calculation located 3,806 imaginary mirrors where three splits and independently checked 1,398 nontrivial prime coordinates. Every quadratic result matched the independent cubic field count at that discriminant. The secondary multipliers for the strict total, the even total and their difference were approximately 0.97926, 1.11498 and 0.13571. [Reproduce the counts](check-mirror-class-groups.gp)

Syxtek (GitHub **Atlascassiel**), with Codex. The comparison theorems and first mean are results of the authors cited above. I used their results to recover the original group at every precision, compare the local correction, and derive the secondary term. The limiting frequencies of the unramified mirror groups remain the missing field-counting estimate.
