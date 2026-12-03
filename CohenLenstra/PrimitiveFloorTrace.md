# One short character sum for the odd part of the class number

One quadratic character sum gives the entire odd part of each imaginary quadratic class number. It uses only the first third of a period. When three divides the discriminant, the sum uses a real quadratic character of one-third the conductor. Thus the same integer tests every odd prime power at its original precision, including powers of three. This replaces the field-dependent precision correction in the earlier half-period formula. The frequency of each value remains open. [Class-number reduction](QuadraticExcessReduction.md) · [Checked Lean identities](PrimitiveFloorTrace.lean) · [Reproduction script](check-primitive-floor.gp)

## One sum for every odd prime

If $D=-3$, set $Q(D)=1$. For each other negative fundamental discriminant put
$$
A=\begin{cases}D,&3\nmid D,\\-D/3,&3\mid D,\end{cases}
\qquad
Q(D)=\sum_{n=1}^{\lfloor |A|/3\rfloor}\left(\frac A n\right).
$$
The numerator $A$ is always a fundamental discriminant prime to three. In the ramified case this follows by removing the prime discriminant $-3$. The exact ratio of the class number $h(D)$ to $Q(D)$ belongs to $\{1/2,1,2\}$. Consequently $Q(D)>0$, and stripping the factors of two from $Q(D)$ gives precisely the odd part of $h(D)$. This is stronger than a test for divisibility by three. For example, $D=-59$ has half-period sum 9, first-third sum 3, and class number 3. For $D=-51$, the first third of the real character of discriminant 17 sums to 1 and the class number is 2.

**Proof when three is unramified.** The quadratic character modulo $q=|D|$ is odd. Pair $a$ with $q-a$. Their contributions in the middle third cancel, and the sum in the last third is the negative of the sum in the first third. Since $3\nmid q$, there are no boundary terms. The floor sum below gives $T_3=2Q(D)$, hence $(3-\chi_D(3))h=wQ(D)$. Here $\chi_D(3)=1$ or $-1$. Checking $D=-4$ gives the claimed ratios also for that exceptional unit group.

**Proof when three ramifies.** Write $D=-3M$ with $M>1$ a positive fundamental discriminant prime to three. Let $\chi=\chi_M$, an even primitive character, and take $1\le b<M$ with $3b\equiv1\bmod M$. The floor identity below gives $T_M=Mh$. Splitting $a=3m+r$ by its residue modulo three in the defining sum for $T_M$ gives
$$
T_M=\chi(3)(S_{2b}-S_b),\qquad
S_s=\sum_{m=0}^{M-1}m\chi(m+s).
$$
Indeed $\chi_{-3}(3m+1)=1$ and $\chi_{-3}(3m+2)=-1$. Shifting the index and using the zero sum of the nonprincipal $\chi$ gives $S_{s+1}-S_s=M\chi(s)$. Thus $h=\chi(3)\sum_{s=b}^{2b-1}\chi(s)$. If $M=3k+1$ then $b=2k+1$ and the interval wraps around zero. Evenness gives interval sum $2\sum_{1\le n\le k}\chi(n)$ and $\chi(3)=1$. If $M=3k+2$ then $b=k+1$. The complementary interval has sum $2\sum_{1\le n\le k}\chi(n)$ and $\chi(3)=-1$. Both cases give $h=2Q(D)$. These are short character-sum formulas in the tradition of Dirichlet and Lerch. [Dirichlet’s first moment](https://arxiv.org/pdf/2510.04387#page=9) · [Lerch class number formulas for short character sums](https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7007-11512_2007_Article_BF02591117.pdf)

For the conjecture's ordering, the character sum therefore comes from a negative discriminant prime to three through $X$ or a positive discriminant prime to three through $X/3$. These parts have limiting weights $3/4$ and $1/4$. The exceptional field has zero limiting weight. Counting the prime-power valuations of these explicit sums in the two families would give the class-number part of the conjecture. The group structure at a fixed order is a further requirement.

## A primitive-character identity at every multiplier

Put $q=|D|$, let $\chi_D(a)=(D/a)$ be the Kronecker character, let $h$ be the class number, and let $w$ count the roots of unity in the field. Here $w=2$ except at $D=-3,-4$, where $w=6,4$ respectively. For a positive integer $t$ form
$$
T_t(D)=-\sum_{a=0}^{q-1}\left\lfloor\frac{ta}{q}\right\rfloor\chi_D(a).
$$
Then
$$
wT_t(D)=2\bigl(t-\chi_D(t)\bigr)h.
$$
This holds also when $t$ and $q$ have a common factor. For $t=2$ it gives the familiar half-period sum, by oddness of the character.

Here is the finite identity behind the formula. If $\chi$ is any primitive Dirichlet character modulo $q$ and $f$ is any complex function on the residues, then
$$
\sum_a \chi(a) f(ta)=\chi^{-1}(t)\sum_a\chi(a)f(a).
$$
Expand $f$ in the finite Fourier basis. For each basis function the statement is the scaling formula for a primitive Gauss sum, including its vanishing at a nonunit. Linearity gives the result. In particular the quadratic character equals its inverse. Take $f(a)$ to be the least nonnegative representative. Subtract the residue of $ta$ from $ta$ and divide by $q$ to obtain the floor. The remaining first moment is Dirichlet’s class number formula, $\sum_a a\chi_D(a)=-2qh/w$. The two Fourier and floor identities were checked in Lean for **all primitive complex characters**. The specialization uses the classical first-moment formula. [Mathlib's primitive Fourier theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/ZMod.html#DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum) · [Dirichlet’s finite class number formula, Theorem 4.1](https://arxiv.org/pdf/2510.04387#page=9)

## Choosing a multiplier

For $p\ge5$, take $t=2$. The factor $2-\chi_D(2)$ belongs to $\{1,2,3\}$, and $w$ is a unit modulo $p$. For $p=3$ and $3\nmid q$, take $t=3$. Then $3-\chi_D(3)$ is a unit modulo three. If $3\mid q$ and $q\ne3$, take $t=q/3$. This integer is larger than one and prime to three, since an odd prime has exponent one in a fundamental discriminant. It divides $q$, so $\chi_D(t)=0$. Its floor weight simplifies to $\lfloor a/3\rfloor$. The two ternary formulas use just $\lfloor 3a/q\rfloor$ or $\lfloor a/3\rfloor$, and require no factorization of $q$. Any other divisor of $q$ larger than one and coprime to three would also work. The exceptional field $D=-3$ has $h=1$ and $T_2=1$. These choices give
$$
p^j\mid h\quad\Longleftrightarrow\quad p^j\mid T_t(D)
$$
at every $j\ge0$. All floor weights are ordinary integers, so the sum can be accumulated directly modulo $p^j$. The theorem concerns retained precision. The size of a discriminant-dependent multiplier can affect the cost of evaluating a sum.

For example, $D=-51$ gives $h=2$ and $T_2=T_3=6$. The first two multipliers both give a false indication of divisibility by three. The next prime gives $T_5=8$. The ramified prime 17 also works, with $T_{17}=34$.

## The obstruction to a fixed finite list

Let $S$ be any finite list of positive integer multipliers. Prescribe $3\mid D$ and, for every prime $\ell\ne3$ dividing a member of $S$, prescribe $\chi_D(\ell)=\chi_{-3}(\ell)$. Multiplicativity gives $\chi_D(t)=\chi_{-3}(t)\equiv t\bmod3$ for each $t\in S$. Thus every coefficient $t-\chi_D(t)$ is divisible by three. Each specified local condition has positive density, and these densities multiply. Apart from the exceptional unit group at $D=-3$, every $T_t$ is then divisible by three.

In any such finite local family the mean size of the subgroup killed by three is two. A nontrivial subgroup killed by three has at least three elements. Hence at least half the family in lower density has $3\nmid h$. Every one of those fields is a false positive for the rule that tests whether all the fixed sums are zero modulo three. This is an obstruction for these tests. [Bhargava and Varma, Corollary 4](https://www.math.toronto.edu/~ila/BV.pdf#page=3)

For an explicit approximation, take the primes $3,2,5,7,11,13,\ldots$ in this order. Let $B_k$ be the fields for which all first $k$ coefficients are divisible by three. For $k\ge1$ its exact limiting fraction among all negative fundamental discriminants is
$$
\delta_k=\frac14\prod_{\substack{\ell\ \mathrm{in\ the\ first}\ k\\\ell\ne3}}\frac{\ell}{2(\ell+1)}.
$$
The local probability of ramification at 3 is $1/4$. For each other odd prime, squarefree residue counts give mass $1/(\ell+1)$ to ramification and split the rest evenly between the two signs. At two the required sign is $-1$, equivalently $D\equiv5\bmod8$, of density $1/3$. Counting squarefree integers in residue classes and applying the Chinese remainder theorem gives independence at any fixed finite set of primes. For the first two multipliers the obstruction has density $1/12$ and the false positives have lower density at least $1/24$.

Use the first multiplier with unit coefficient when one exists. Give fields in $B_k$ weight zero. For any event defined by the 3-adic valuation of $h$, the omitted fraction through $X$ is at most $\#B_k(X)/N(X)$, up to the single exceptional field if handled separately. This holds uniformly in the selected event. For the primitive average in R1.H1.R2, an individual field contributes $0,2,$ or $3$. Its omitted contribution in the limit superior is at most $3\delta_k$, uniformly in the precision. Since $\delta_k\le 2^{-(k-1)}/4$, this error tends to zero. Thus one can approximate the desired average with finite lists and explicit error. Computing the limiting class-number frequencies within the surviving local families remains open.

The first multiplier that works also preserves a known class-group statistic. Let $L(D)$ be that prime and give $D=-3$ any fixed label. For every bounded function $g$ of the label,
$$
\lim_{X\to\infty}\frac1{N(X)}\sum_{|D|\le X}g(L(D))\bigl(|\mathrm{Cl}(D)[3]|-2\bigr)=0.
$$
For each of the first $k$ possible labels, the fields form a finite union of families with specified local conditions. Bhargava–Varma gives mean two on each. On the remaining family $B_k$, the absolute error has limit superior at most $4\|g\|_\infty\delta_k$, since the mean of $|\mathrm{Cl}[3]|+2$ there is four. Sending $k$ to infinity proves the formula. In particular, selecting **any set of first working primes**, even an infinite set, leaves mean three-torsion size two whenever the selected set of fields has positive density. The same selection leaves mean $(|\mathrm{Cl}[3]|-1)/2=1/2$ for the count of cyclic quotients of order three, counted by their distinct kernels. This gives a known moment for the adaptive test. The exact group frequencies require more information. [Finite local mean used in the proof](https://www.math.toronto.edu/~ila/BV.pdf#page=3)

## Checks

Lean 4.33.1 checked eleven supporting theorems across two files. The first file gives dilation, the floor sum, and the change in a shifted first moment. The second checks both real-character intervals, the odd-character first third, the residue decomposition at three, and the two combined implications from the class number first moment. It also proves transfer at every odd prime power. The arithmetic inputs still needed for an end-to-end Lean formalization are the classical first moment for the field’s class group and the identification of its Kronecker character with these primitive-character data. [Finite Fourier identities](PrimitiveFloorTrace.lean) · [First-third proofs and exact hypotheses](FirstThirdSymmetry.lean) · [Prepared Activity note](PrimitiveFloorTraceActivity.txt)

To reproduce the Lean check, copy the two source files to an empty directory. With the pinned Mathlib in the Lean search path, compile the first file with `lean -o PrimitiveFloorTrace.olean PrimitiveFloorTrace.lean`. Add the current directory to the Lean search path and compile `lean FirstThirdSymmetry.lean`. Run `gp -q check-primitive-floor.gp` for the three arithmetic censuses.

The first-third sum reproduced the complete odd part of the certified class number for all **6,079** fields through $|D|=20,000$. The ratio $Q/h$ was 1 for 2,283 fields, 2 for 2,276 fields, and $1/2$ for all 1,520 ramified fields other than $D=-3$. The exceptional field used $Q=1$.

The PARI/GP script independently certified the class numbers of all **1,217** fields through $|D|=4,000$. It tested the character identity at coprime and noncoprime multipliers and the prime-by-prime divisibility test. The larger census counted local signs only. It covers all **303,968** negative fundamental discriminants through one million, including $D=-3$ in the coefficient-failure counts.

| Last prime in the list | Fields with every coefficient divisible by 3 | Exact limiting fraction |
|---|---:|---:|
| 3 | 75,983 | $1/4$ |
| 2 | 25,313 | $1/12$ |
| 5 | 10,516 | $5/144$ |
| 7 | 4,566 | $35/2304$ |
| 11 | 2,035 | $385/55296$ |
| 13 | 896 | $715/221184$ |

Syxtek (Atlascassiel) prepared the formal identities, the adaptive test, the local obstruction and the computations. The proof uses Dirichlet’s class number formula, the primitive Gauss-sum theorem as implemented in Mathlib and Bhargava–Varma's local mean theorem. Earlier site contributions by perturbedmuffin and xor2k are identified in the parent write-up. [Parent proof and attribution](QuadraticExcessReduction.md)
