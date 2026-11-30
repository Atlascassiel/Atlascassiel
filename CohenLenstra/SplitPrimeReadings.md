# Can small prime norms identify the Sylow type?

I obtained a test for each fixed target in the original Cohen–Lenstra conjecture. For each small rational prime $q$ that splits in an imaginary quadratic field $K$, ask whether an ideal above $q$ is a $p^j$-th power in its class group. The fraction of yes answers measures the reciprocal of the number of classes killed by $p^j$. For almost all fields the measurements distinguish a fixed target from every other group. The missing arithmetic estimate is now the frequency of simultaneous yes answers to explicit quadratic norm tests. [Finite recognition theorem](PrimePowerReadings.lean) · [Independent norm tests](check-prime-power-readings.gp)

## What the test measures

Write $A=\mathrm{Cl}(K)$ and $T_j(K)=|A[p^j]|$. Let $S_K(Y)$ count the rational primes $q\le Y$ that split in $K$. Define $Z_j(K,Y)$ to be the fraction of those primes with $[\mathfrak q]\in A^{p^j}$, taking zero if the denominator is zero. Either ideal above $q$ gives the same answer, since their classes are inverses. The finite quotient $A/A^{p^j}$ has order $T_j(K)$.

Fix an odd prime $p$, a positive level $J$, and $0<\epsilon<1$. Put $M=p^J$ and $Y=\lceil(M\log(2X))^{2+2M^2/\epsilon}\rceil$. Outside $O_{p,J,\epsilon}(X^\epsilon)$ negative fundamental discriminants up to $X$,

$$\max_{1\le j\le J}\left|Z_j(K,Y)-1/T_j(K)\right|
  \ll_{p,J,\epsilon}\exp(-c_{p,J,\epsilon}\sqrt{\log Y}).$$

To see this, use a character $\psi$ of $A/A^{p^j}$ of order $m>1$. Its unramified cyclic class field $L/K$ has absolute discriminant $|D_K|^m$ and is dihedral of order $2m$ over $\mathbf Q$. Its rotation subgroup has odd order, so $K$ is its unique quadratic subfield. Inducing $\psi$ from this subgroup gives a faithful irreducible character $\rho_\psi$ of degree two. At a split prime its trace is $\psi(\mathfrak q)+\overline{\psi(\mathfrak q)}$. At an inert prime its trace is zero. Set the value to zero at ramified primes, as in the source theorem.

Remove the exceptional Galois fields in Lemke Oliver and Smith's Theorem 1.9, with degree bound $2M$, discriminant bound $X^M$, and parameter $\epsilon/(2M)$. The number removed is $X^{\epsilon/2+o(1)}$. Mark each exceptional quadratic field and the unique quadratic subfield of each exceptional dihedral field that occurs here. Outside these marked bases every required character sum simultaneously satisfies Definition 1.8, including the quadratic sign character. Thus $S_K(Y)\sim\pi(Y)/2$ uniformly, and each sum of $\rho_\psi$ is $O((Y/\log Y)\exp(-c\sqrt{\log Y}))$. [Lemke Oliver and Smith, Definition 1.8 and Theorem 1.9](https://arxiv.org/html/2405.08383v1)

Put $B=A/A^{p^j}$. Character orthogonality gives the exact identity

$$ S_K(Y)Z_j(K,Y)
 = \frac{S_K(Y)}{|B|}
   +\frac1{|B|}\sum_{\{\psi,\bar\psi\},\ \psi\ne1}
                      \sum_{q\le Y}\rho_\psi(q). $$

There are $(|B|-1)/2$ pairs. The division by $|B|$ gives a uniform absolute error even when the group is large. This proves the estimate without counting the extensions above each field separately.

If the target $G$ has exponent $p^k$, compare $Z_j$ with $1/|G[p^j]|$ through $j=k+1$. Take $k=0$ for the trivial group. For a target coordinate $b=|G[p^j]|$, the distance from $1/b$ to any other reciprocal of a positive integer is at least $1/(b(b+1))$. Use one third of this distance as the tolerance. For large enough $X$, every field outside the exceptional set passes all tests exactly when its Sylow group is $G$. The extra level detects an exponent above $p^k$. Include level zero with value one when a split prime exists. The finite error for each fixed target is therefore $O_{p,G,\epsilon}(X^{-1+\epsilon})$ as a fraction of the fields. [Torsion-profile classification](TorsionProfiles.lean)

I also checked the transfer to the site's original Lean statement. At each cutoff the error in the target share is at most the share of fields with an inaccurate reading. If that error share tends to zero, the measured limit laws are equivalent to the exact conjecture in both directions. The analytic exceptional-set estimate above uses the published character theorem. [Lean frequency bound and exact equivalence](SplitPrimeCriterion.lean)

## A rate for the first 3-rank at primes up to $(\log X)^2$

For every fixed $t>0$ and $\eta>0$, I obtain

$$\Pr\!\left(|Z_1(K,(\log X)^2)-1/|\mathrm{Cl}(K)[3]||>t\right)
    \ll_{t,\eta} X^{-1/11+\eta}\qquad(p=3).$$

Here two counting arguments replace the general dihedral estimate. Put $Y=(\log X)^2$ and $n=\pi(Y)$. For each cubic field of negative fundamental discriminant the faithful trace at $q$ is $2I_{111}(q)-I_{3}(q)$. The first indicator means totally split in the cubic field. The second means inert. Under the fundamental-discriminant main term of Bhargava, Taniguchi and Thorne, their probabilities are $q/(6(q+1))$ and $q/(3(q+1))$. The trace has mean zero and lies in $[-1,2]$. Matching the $2k$-th moment with independent local variables as in the small-generator proof costs

$$O_\delta\!\left(3^{2k}\big[X^{-1/6}+X^{-1/3+\delta}Y^{4k/3}\big]\right).$$

Distinct specifications at the same prime give zero. Consistent repeated specifications use that prime only once in the error factor. Hoeffding's inequality bounds the independent moment by $2k!(9/(2n))^k$. With $k=\lfloor\log X/(11\log\log X)\rfloor$, the proportion relative to $X$ of cubic fields with absolute trace average exceeding any fixed positive threshold is $O_\eta(X^{-1/11+\eta})$. Each bad cubic field marks just one quadratic discriminant. [Bhargava, Taniguchi and Thorne, Theorems 1.2–1.3 and Table 1](https://arxiv.org/pdf/2107.12819) · [Moment estimate for small generators](SmallPrimeGenerators.md)

The split-prime denominator also needs a lower bound. Sum over all negative integers down to $-X$, which includes the fundamental discriminants. For each odd $q$, the indicator of a nonzero square modulo $q$ has mean $(q-1)/(2q)\ge1/3$ in a complete residue system. Different primes are independent by the Chinese remainder theorem. For a product of distinct primes $m$, the discrepancy between an interval average and the complete residue average of a product of these indicators is $O(m/X)$. Expand the centered $2k$-th moment. The total discrepancy is $O(2^{2k}Y^{2k}/X)$. Hoeffding's bound and the same $k$ leave at most $O_\eta(X^{1-1/11+\eta})$ integers with fewer than $n/5$ split primes for sufficiently large $X$. The omitted prime 2 changes the count by at most one. On the remaining fields the preceding character identity proves the stated bound by taking the cubic trace threshold smaller than $2t/5$.

## The remaining bounded moments

Choose levels $j_1,\ldots,j_s$ and draw $s$ split rational primes independently with replacement in each field. The conditional probability that every prime passes its respective power test is $\prod_i Z_{j_i}$. The effective estimate gives

$$\mathbb E_X\prod_i Z_{j_i}
   -\mathbb E_X\prod_i T_{j_i}^{-1}\ \longrightarrow\ 0.$$

The full conjecture is equivalent to these bounded joint moments tending to

$$m_{j_1,\ldots,j_s}=\sum_G \frac{\eta_\infty}{|\mathrm{Aut}(G)|}
                  \prod_i |G[p^{j_i}]|^{-1},
\qquad \eta_\infty=\prod_{r\ge1}(1-p^{-r}),$$

for every odd $p$ and every fixed list. In one direction, convergence of all group frequencies to a distribution of total mass one gives convergence of every bounded statistic. To see this, first sum on a finite collection of groups of model mass exceeding $1-\delta$, then let $\delta$ tend to zero. Hall's mass formula gives total mass one. [Fixed-order mass formula, Lemma 4.1](https://people.kth.se/~kurlberg/eprints/mssngclssgrpsn.pdf)

In the other direction, write $q=1/p$. A coordinate $1/T_j$ lies on the grid $q^t$ for integers $t\ge0$. To select $q^a$, take an even integer $b\ge2$ and the polynomial

$$L_{a,b}(z)=\prod_{\substack{0\le i\le a+b\\i\ne a}}\frac{z-q^i}{q^a-q^i}.$$

It takes the wanted values 0 and 1 on the listed grid points. On every remaining grid point it lies between zero and $q^{b(b+1)/2}/(\eta_a\eta_b)\le4q^{b(b+1)/2}$, where $\eta_a=\prod_{i=1}^a(1-q^i)$. To check the bound, pair the factors with $i<a$ with their denominators $1-q^{a-i}$. Each $i>a$ contributes an additional factor $q^{i-a}$ and a denominator $1-q^{i-a}$. The sign is positive since $b$ is even. Finally $\eta_a,\eta_b\ge1-\sum_{i\ge1}q^i\ge1/2$. Multiply the coordinate polynomials through the target's exponent plus one. Each factor is in $[0,1]$ on the grid, so the same error bound holds for the whole indicator. Every such polynomial expectation is a finite linear combination of the proposed moments. Let $b$ increase to recover the exact frequency. This also avoids any need to estimate rare fields with a very large class group.

For example, the model at $p=3$ gives $\mathbb E(1/T_1)$ between **0.702348827 and 0.702348828** and $\mathbb E(1/(T_1T_2))$ between **0.596607044 and 0.596607045**. I summed over partitions through order $p^{21}$. The total omitted group mass is at most $p^{-21}/(p-1)$ since the mass at order $p^n$ is $\eta_\infty p^{-n}/\eta_n\le p^{-n}$. The script bounds the Euler product with rational arithmetic and checks the fixed-order formula at every size used. [Exact model calculations and interpolation checks](check-bounded-readings.py)

## What is already known about these moments

At $p=3$, weight each field by $T=|\mathrm{Cl}(K)[3]|$. Davenport–Heilbronn gives $\mathbb E_X T\to2$. The empirical chance that one random split prime is a cube then tends to $1/2$ using the general dihedral cutoff with $\epsilon<1/2$. Indeed the good fields give $TZ_1=1+O(T\exp(-c\sqrt{\log Y}))$ and the total exceptional weight is $O(X^{1/2+\epsilon}\log(2X))$, using $T\le h(K)\ll\sqrt X\log(2X)$. For two random split primes, the joint weighted probability is $\mathbb E_X(1/T)/\mathbb E_X T+o(1)$. For every allowed $T=1,3,9,\ldots$, one has $1/T\ge(4-T)/3$, by $(T-1)(T-3)\ge0$. The lower limiting joint probability is at least $1/3$. Thus its covariance has lower limit at least $1/12$. Independence of the two outcomes after averaging over fields would give $1/4$. The exact unweighted reciprocal mean above remains a prediction. [Cubic counts and the 3-torsion mean](https://arxiv.org/pdf/2107.12819)

There is a precise obstruction to using the local statistics of one marked cubic field alone. In one model let the rank be zero or one with equal probabilities. In a second model let it be zero or two with probabilities $7/8,1/8$. Both have $\mathbb E(3^r)=2$. For each split prime take an independent uniform vector in $(\mathbf F_3)^r$ and let a marked cubic cover read it through a nonzero linear form up to sign. Every such form gives the same uniform residue law at each prime, jointly at every fixed finite set of primes. Weighting by the number $(3^r-1)/2$ of possible covers gives the same total and the same local splitting proportions in the two models. One can use identical split, inert and ramified base-prime probabilities in both. Yet the ordinary reciprocal means are $2/3$ and $8/9$. These examples are probability models. They show exactly which inference about ordinary field counts requires information beyond the main local terms for one marked cover.

## Checking the tests without a class number

For a split prime ideal $\mathfrak q$, its class is an $m$-th power exactly when $\mathfrak q B^m$ is principal for a representative ideal $B$ of some class. One may enumerate reduced forms of discriminant $D$, whose leading coefficients $a$ satisfy $a\le\sqrt{|D|/3}$. Use their corresponding ideals of norm $a$. Test the integral binary norm form of $\mathfrak q B^m$ divided by $q a^m$ for representation of 1. A representation proves principality by equality of ideal norms. Counting the successful $B$ gives either zero or exactly $|A[m]|$. This is an arithmetic interpretation of each yes answer. [Norm-form code and independent comparisons](check-prime-power-readings.gp)

I cross-checked 3,405 prime and power tests in all 153 fields through discriminant 500 using certified class groups. For degree three I also checked splitting in every cubic field with the same discriminant. At $D=-4027$, no split prime through 97 was a cube. Through 10,000 the count was 65 among 605 split primes, compared with the field's limiting fraction $1/9$. At $D=-3299$ there were 56 cube classes, 14 ninth-power classes and 14 twenty-seventh-power classes among 607 split primes. Their limiting fractions are $1/9,1/27,1/27$.

In the separate cubic-field census of all 30,392 discriminants through 100,000, the ordinary mean of $1/T$ was 0.746176. Decoding the rank by the nearest reciprocal power of three, with zero treated as unknown, missed 6,862 fields at $Y=13$ and 2,357 at $Y=199$. These are finite errors. The conjecture still requires the limiting joint moments over the quadratic fields. [All-field cubic census and checks](check-cubic-readings.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex. I used Lemke Oliver and Smith's averaged character estimates, Bhargava, Taniguchi and Thorne's cubic-field counts, and the Cohen–Lenstra weights. The norm tests, bounded-moment criterion and calculations identify an arithmetic counting problem that remains open.
