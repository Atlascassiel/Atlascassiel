# Testing higher 3-power quotients with cubic splitting

The predicted average number of surjections onto $C_9$ is one. I reduced that statement to a signed count involving cubic fields and individual 3-torsion ideal classes. Each pair contributes $+2$ or $-1$ according to a prime splitting test. The required estimate is that their total is $o(N(X))$, where $N(X)$ counts imaginary quadratic fields of absolute discriminant at most $X$. The same test works for $C_{27},C_{81}$ and every higher power of 3. The estimate remains open. [Lean lifting theorem](CharacterLifts.lean) · [Reproducible field and prime counts](check-cubic-lifts.gp)

## From a character lift to a splitting test

For a finite abelian group $A$, write $A[m]$ for the elements killed by $m$. A character is a homomorphism to complex roots of unity. An $n$th-root character $\chi$ lifts through the $m$th power map if and only if it is trivial on $A[m]$. In one direction, $\chi(a)=\psi(a)^m=\psi(a^m)$. Conversely, when $\chi$ kills $A[m]$, the rule $a^m\mapsto\chi(a)$ defines a character on the subgroup of $m$th powers. Extend it to $A$ using finite abelian duality. Its values are $(mn)$th roots. Each liftable character has exactly $|A[m]|$ lifts since two lifts differ by an $m$th-root character. [Finite-group proof](CharacterLifts.lean) · [Counting the lifts](ArtinCorrelation.lean)

Fix a negative fundamental discriminant $D$, put $A=\mathrm{Cl}(\mathbb Q(\sqrt D))$ and $T_j=|A[3^j]|$. Hasse's correspondence identifies the kernels of nontrivial cubic characters with cubic fields $F$ of discriminant $D$. There are $K=(T_1-1)/2$ such fields. Each has two conjugate characters with the same kernel. A nonzero base character lifts to characters of exact order $3^{j+1}$ precisely when it kills $A[3^j]$. The total number of marked surjections onto $C_{3^{j+1}}$ is $T_{j+1}-T_j$. [Belabas, Bhargava and Pomerance, Lemma 3.1 and its class-field explanation](https://math.dartmouth.edu/~carlp/PDF/BBPnew20.pdf) · [Lean cyclic quotient count](CyclicPowers.lean)

For each $F$ and each nonidentity class $a\in A[3^j]$, choose a rational prime $q$ represented by the positive definite primitive quadratic form of $a$. Exclude primes dividing $D$ or the discriminant of the defining polynomial for $F$. Every primitive form class represents infinitely many primes, so the finite exclusions cause no problem. The prime $q$ splits in the quadratic field. Its two prime ideals represent inverse classes up to the choice of the form convention. In the Galois closure of $F$ the two Frobenius elements are inverse to one another. They are either both the identity or both nontrivial 3-cycles. Thus $q$ splits completely in $F$ exactly when the cubic character kills $a$. The test is independent of the choice of $q$. For the polynomial test, complete splitting means three roots modulo $q$.

Let $E_j(D)$ be the sum of $3\,\mathbf 1_{\rm split}-1$ over the $K$ cubic fields and these nonidentity classes. For a fixed cubic field, first include the identity class. A trivial restriction has $T_j$ classes in its kernel and contributes $2T_j$. A nontrivial restriction has exactly $T_j/3$ classes in its kernel and contributes zero. Removing the identity class subtracts two for each cubic field. Consequently

$$T_{j+1}-T_j=(T_1-1)+E_j(D).$$

Davenport and Heilbronn's theorem gives mean $T_1-1$ equal to one in the limit for these fundamental discriminants. Thus for **each** $j\ge1$ the desired cyclic moment is equivalent to $\sum_{|D|\le X}E_j(D)=o(N(X))$. For the mixed target $C_{3^{j+1}}\times C_3$, multiply the identity by $T_1-3$. If $T_1=1$, both surjection counts are zero. The difference from the elementary target $C_3\times C_3$ is exactly $(T_1-3)E_j(D)$. [Davenport–Heilbronn theorem and quantitative form](https://math.dartmouth.edu/~carlp/PDF/BBPnew20.pdf) · [Mixed surjections](MixedQuotientPairs.lean)

## Exact finite comparison

I independently enumerated the cubic fields, reduced quadratic forms, and prime factorizations. I then compared the reconstructed torsion with PARI's quadratic class-group invariant factors in every one of the 30,392 fields through $100{,}000$. There were 12,142 cubic fields and 24,284 marked maps onto $C_3$. The table counts nonidentity tests only. The last column counts maps, so it includes different identifications of a quotient with the specified target. [PARI script](check-cubic-lifts.gp)

| Cyclic target | Cubic fields whose characters lift | Tests | Split tests | Signed total | Marked maps to cyclic target | Marked maps to cyclic target times $C_3$ |
|---|---:|---:|---:|---:|---:|---:|
| $C_9$ | 3,597 | 29,420 | 9,138 | −2,006 | 22,278 | 6,264 |
| $C_{27}$ | 934 | 54,830 | 15,906 | −7,112 | 17,172 | 3,240 |
| $C_{81}$ | 145 | 73,622 | 19,092 | −16,346 | 7,938 | 972 |

For $D=-3299$, there are four cubic fields and eight nonidentity 3-torsion classes. The counts of classes with trivial evaluation are $2,2,8,2$. Thus one cubic field lifts, and $E_1=3(14)-32=10$. This recovers $T_2=9+8+10=27$. For $D=-4027$, all four counts are two. Hence $E_1=3(8)-32=-8$, and $T_2=9+8-8=9$. These examples have the same $T_1$ and have different lift behavior.

At the larger cutoff $400{,}000$, the same field-by-field comparison passed on 121,592 fields. Their 51,161 cubic fields gave signed totals $-5{,}092$, $-20{,}422$ and $-53{,}290$ at the three levels. At the first level, 41,442 of 129,418 nonidentity tests split. Thus the signed total divided by the number of fields moved from $-2{,}006/30{,}392$ to $-5{,}092/121{,}592$. Two cutoffs leave the limiting value undetermined.

To repeat the larger run, change the final call in the PARI script to `cubic_lift_sample(400000,3)`. The script computes each splitting count before it reads the comparison group.

For each odd prime, I also proved a sufficient condition for the exact Lean conjecture. The signed prime-character sums recover each torsion size. For a list of powers, multiply these sizes in each field and take the mean. If these means converge to the number of subgroups of the corresponding product of cyclic groups for every finite list, the exact conjecture follows. The unknown part is this convergence for the actual quadratic fields. [Checked implication](PrimeEvaluationCriterion.lean) · [Finite character identity](ArtinCorrelation.lean)

## How the evaluations give the successive ranks

Write $r_j=\log_p(|A[p^j]|/|A[p^{j-1}]|)$. It counts the cyclic factors whose order is at least $p^j$ in the $p$-primary group. Let $L_j$ be the space of prime-order-or-trivial characters that kill $A[p^{j-1}]$. In an invariant-factor decomposition, each factor of order at least $p^j$ gives one dimension of $L_j$, and the other factors give none. Evaluation pairs $L_j$ with $A[p^j]/A[p^{j-1}]$. Both spaces have dimension $r_j$ over $\mathbb F_p$. The left kernel is precisely $L_{j+1}$. Therefore the nullity of the evaluation matrix is exactly the next rank $r_{j+1}$. This definition uses no choice of basis.

In the Cohen–Lenstra model, conditional on a positive rank history ending at $r$, the next rank has the nullity distribution of a uniformly chosen $r$-by-$r$ matrix over $\mathbb F_p$. To see the formula, put $\eta_k=\prod_{i=1}^k(1-p^{-i})$, with $\eta_0=1$. Counting matrices of rank $r-s$ gives $P(r,s)=p^{-s^2}\eta_r^2/(\eta_s^2\eta_{r-s})$. The initial rank has mass $\eta_\infty p^{-r^2}/\eta_r^2$. Multiplying the initial mass by these transitions down to zero gives $\eta_\infty/(p^{\sum_j r_j^2}\prod_j\eta_{r_j-r_{j+1}})$. The denominator is exactly the group automorphism count. Since the zero rank ends the sequence, this calculation identifies the probability of each finite group. Proving these conditional nullity frequencies for the *actual* Artin evaluations, together with the initial rank frequencies, would prove the original point probabilities. [Fulman and Kaplan, Cohen–Lenstra partition law and automorphism formula](https://arxiv.org/abs/1803.03722)

For example, at $p=3$ and $r=1$ the random matrix is one scalar, so the model assigns probability $1/3$ to another rank of one. In the $100{,}000$ sample, 3,539 of 11,286 rank-one fields had next rank one. Among those 3,539, another 924 continued to rank one at the next level. Of the 214 initial rank-two fields, the next ranks $0,1,2$ occurred 156, 58 and zero times. The model's corresponding probabilities are $48/81$, $32/81$ and $1/81$. [Frobenius-based counts](check-cubic-lifts.gp)

## What current bounds give

For the first two levels write $T=T_1$ and $U=T_2$. The cubing map from $A[9]$ to $A[3]$ has kernel $A[3]$, so $U\le T^2$. Koymans and Thorner's Theorem 1.1 for quadratic fields with $\ell=9$ and $r=10$ gives $\sum U^{10}\ll_\varepsilon X^{5+\varepsilon}$, on summing dyadic ranges. Since $U\le (U^{10})^{1/19}T^{18/19}$, Hölder's inequality and $\sum T\ll X$ imply $\sum U\ll_\varepsilon X^{23/19+\varepsilon}$. [Koymans and Thorner](https://arxiv.org/pdf/2309.07204) · [Davenport–Heilbronn estimate](https://math.dartmouth.edu/~carlp/PDF/BBPnew20.pdf)

For the mixed statistic, the nonnegative count is bounded by $TU$. Heath-Brown and Pierce's Corollary 1.4 at $k=10/9$ gives $\sum T^{10/9}\ll_\varepsilon X^{167/162+\varepsilon}$. Their squarefree-radicand cutoff covers the discriminant sample because each absolute radicand is at most its absolute fundamental discriminant. Hölder with exponents $10$ and $10/9$ gives $\sum TU\ll_\varepsilon X^{257/180+\varepsilon}$. Both exponents exceed one. These bounds leave the required linear main terms open. [Heath-Brown and Pierce](https://arxiv.org/pdf/1409.3177) · [Koymans and Thorner](https://arxiv.org/pdf/2309.07204)

An obstacle to a direct prime equidistribution argument is visible already for $C_9$. If a nonidentity 3-torsion class is represented by a split prime ideal of norm $q$, its cube is principal with generator $(u+v\sqrt D)/2$. Thus $4q^3=u^2+|D|v^2$ with $v\ne0$, because $q^3$ is not a square. It follows that $q\ge(|D|/4)^{1/3}$. Moreover its ideal class already fixes the Frobenius test in every $F$ of this discriminant. A theorem about primes without these two conditions does not establish cancellation. Bhargava and Varma's projective binary cubic orbits give another way to enumerate the 3-torsion classes at $D<-3$. A bound for the resulting joint splitting statistic would address the missing mean. [Bhargava and Varma, §2](https://arxiv.org/pdf/1401.5875)

Syxtek (GitHub **Atlascassiel**), working with Codex.
