# Reading an entire Sylow group from first inert primes

A single rational prime can record both the presence of a cyclic factor and its length. For every odd prime $p$, I obtain the complete $p$-Sylow type of an imaginary quadratic class group from the first inert primes in certain dihedral fields. At $p=3$, keeping only rational primes through 97 gives an asymptotic upper bound of **4.025 misclassified quadratic fields per 100,000**, simultaneously for all group types. Deciding how often each type of lift occurs at the retained primes is an open arithmetic problem. [Exact Cohen–Lenstra target](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier character lifting criterion](CubicSplitting.md)

## One field by hand

Take $D=-3{,}321{,}607$. There are thirteen cubic fields of this discriminant. Inert means that the rational prime stays prime and has residue degree equal to the field degree. Each cubic field contributes its smallest inert prime. A cubic character *lifts to degree nine* if it is the reduction modulo three of an unramified cyclic character of order nine over the quadratic field.

| First inert prime | Cubic fields with this first prime | Of these, lift to degree nine | Largest lift exponent |
|---:|---:|---:|---:|
| 2 | 9 | 0 | 1 |
| 13 | 3 | 1 | 2 |
| 19 | 1 | 0 | 1 |

Read the last column. The three cyclic factors have orders $3,9,3$. The independently certified class group is $C_{63}\times C_3\times C_3$. Its 3-primary part has exactly those factors. Knowing only that there are thirteen cubic fields would give the rank three, leaving the factor of order nine undetermined. [Cubic polynomials and class-group checks](check-first-inert-primes.gp) · [Independent lift tests and all six examples](FirstInertLiftExamples.txt)

## Why the primes recover the group

Write $A=\mathrm{Cl}(K)$, $K=\mathbf Q(\sqrt D)$, $D<0$ fundamental. Put $V=A/pA$. At each rational prime $q$ split in $K$, choose the class $v_q\in V$ of either prime above it. Reversing that choice negates $v_q$, which preserves its span and all zero tests. Set $v_q=0$ at the other primes. Inert primes of $K$ give principal ideals and ramified primes have class of order dividing two. The $v_q$ span $V$. Reduced binary forms give a representative of norm at most $\lfloor\sqrt{|D|/3}\rfloor$ in every ideal class, so the primes up to this bound already suffice. [Small-prime class groups and reduction bound](SmallPrimeGenerators.md)

For $a\ge1$, let $U_a$ be the image of $\mathrm{Hom}(A,\mathbf Z/p^a)\to V^*$ under reduction modulo $p$. A cyclic factor of order $p^e$ supplies one free coordinate of $U_a$ exactly when $e\ge a$. Consequently $U_{a+1}\subseteq U_a$ and $r_a=\dim U_a$ is the number of factors of length at least $a$. A nonzero form in $U_a$ has a surjective lift. Equivalently, it annihilates $A[p^{a-1}]$. This last criterion permits a direct test on cubic characters. [Character lifting and exact fiber counts](CubicSplitting.md)

Unramified class field theory associates a surjective lift to a cyclic extension $L/K$ of degree $p^a$. Conjugation inverts ideal classes, so $L/\mathbf Q$ is dihedral. Take the degree-$p^a$ field fixed by a reflection. All reflection fields from this same extension are isomorphic. At a prime split in $K$, Frobenius acts on $p^a$ letters as translation by the value of the lifted character. This is one cycle exactly when its reduction modulo $p$ is nonzero. A reflection cannot be such a cycle. At a prime ramified in $K$, inertia acts nontrivially on these letters, so it cannot be inert either. Thus the first inert prime of the degree-$p^a$ field is the first $q$ where its underlying degree-$p$ character is nonzero. For $p=3,a=1$, Hasse's correspondence gives precisely the cubic fields of discriminant $D$. [Hasse's correspondence in Klagsbrun, Proposition 2.1](https://arxiv.org/pdf/1701.02834)

Let $P_a(D)$ be the set of distinct first inert primes of the lines in $U_a$. Process primes in increasing order. After a prefix let $s$ be the dimension of the span of the evaluation maps on $U_a$. Its annihilator has dimension $r_a-s$ and contains $(p^{r_a-s}-1)/(p-1)$ lines. Each increase in $s$ contributes one new prime. At the $i$th increase, precisely $p^{r_a-i}$ lines first become nonzero. In a basis beginning with the detected direction, normalize that coordinate to one. The remaining $r_a-i$ coordinates can be chosen freely. Once every prime has been processed the annihilator is zero. Hence

$$|P_a(D)|=r_a,\qquad P_{a+1}(D)\subseteq P_a(D).$$

Assign to each $q\in P_1(D)$ the largest $a$ with $q\in P_a(D)$. The multiset of these exponents is exactly the multiset of lengths of the cyclic factors. The argument counts distinct prime labels at each level. If one counts actual degree-$p^a$ fields instead, each liftable line contributes $|\mathrm{Hom}(A,C_{p^{a-1}})|/p^{a-1}$ fields. This follows by counting lifts of a fixed nonzero form and dividing out the automorphisms inducing the identity modulo $p$. [Lean count for normalized coordinates](FirstInertPrimes.lean)

## A cutoff with a known error for every type at three

Keep labels $q\le y$ at every level. A field is misclassified exactly when $P_1(D)$ contains a discarded prime. Nesting proves this simultaneously for every lift level. For a target of exponent $3^e$ the levels $1,\dots,e+1$ suffice, including the check that level $e+1$ is empty. The trivial target uses only level one. This is a bound on the **size of the search primes**. Testing whether a cubic character lifts still requires arithmetic in that quadratic field.

Let $N(X)$ count negative fundamental discriminants through $X$, and let $M_X(>y)$ count their cubic fields whose first inert prime exceeds $y$. Each missed quadratic field contributes at least one such cubic. Bhargava, Taniguchi and Thorne's local cubic count, or Klagsbrun's quotient theorem with the primes through $y$ inverted, gives

$$\lim_{X\to\infty}\frac{M_X(>y)}{N(X)}
   =\frac12 S(y),\qquad S(y)=\prod_{q\le y}\left(1-\frac{q}{3(q+1)}\right).$$

In the product $q$ runs over rational primes. The factor $1/2$ is the limiting number of cubic fields per quadratic discriminant, as follows from Davenport–Heilbronn. The conditional inert proportion $q/(3(q+1))$ is the cubic inert mass divided by the mass of all nontotally ramified types. The comparison applies to arbitrary sets of group types since the same fields contain all possible errors. For any one rank threshold $k\ge1$, count fields in which multiplicity $3^{k-1}$ occurs at some $q\le y$ in the degree-three list. It occurs once in every field of rank at least $k$. If this label is still missing, at least $(3^k-1)/2$ cubic characters up to inversion remain undetected. The limiting upper bound on the missed quadratic-field fraction is therefore $S(y)/(3^k-1)$. [Local mass table, Theorem 1.3](https://arxiv.org/pdf/2107.12819) · [Klagsbrun on inverted primes](https://arxiv.org/abs/1701.02834)

| Largest search prime | Upper bound on fraction misclassified at any level | Upper bound on missed rank at least two |
|---:|---:|---:|
| 19 | 0.03349825 | 0.00837457 |
| 31 | 0.01046202 | 0.00261551 |
| 47 | 0.00216509 | 0.00054128 |
| 97 | 0.00004025 | 0.00001007 |

Entries round upwards and bound a limit superior. For any group $G$, let $f_{G,y}(X)$ be its measured frequency using the cutoff. The site's limit for $G$ at three is equivalent to $\lim_{y\to\infty}\limsup_{X\to\infty}|f_{G,y}(X)-w(G)|=0$, where $w(G)$ is the site's weight. In particular the error from large *search primes* is already controlled. The unresolved input is how often the distinct cubic records of a **common discriminant** give each combination of lift heights at the retained primes.

## A pair count that isolates the first two groups of equal order

For fixed $D$, write $n=(p^r-1)/(p-1)$ for the number of degree-$p$ fields, and $m(q)$ for the multiplicity of first prime $q$. Then

$$\sum_q {m(q)\choose2}=\frac{p-1}{p+1}{n\choose2}.$$

Indeed the nonzero multiplicities are $1,p,\ldots,p^{r-1}$. Sum $p^i(p^i-1)$ and apply the finite geometric-series identity. The same argument on the surviving character space after any prefix shows that summing through $y$ gives $(p-1)/(p+1)$ times the difference between the initial number of pairs and the number of pairs still surviving. At three, **exactly half of all same-discriminant pairs** have the same first inert prime. [Kernel-checked ordered-pair identity](FirstInertPrimes.lean)

On the slice $9\parallel h(D)$, a cyclic group $C_9$ contributes no pair. The group $C_3^2$ contributes three equal-first-prime pairs among its four fields. Thus the total equal-prime pair count on this slice is exactly three times the number of elementary groups. When the first label exceeds $y$, all four cubics on that discriminant survive. The limiting upper bound on the missed elementary count divided by *all* quadratic fields is $S(y)/8$. Cohen–Lenstra predicts an elementary fraction of $1/9$ *within the slice*, equivalently one equal-first-prime pair per three slice fields on average. The slice frequency and that conditional pair average remain open. [Earlier test using ideal powers and the predicted conditional share](ValuationTwoPrimeOrders.md)

## Why counting one cubic at a time leaves this gap

I tested whether the complete leading splitting law for single cubics, together with the frequency of the order-nine slice, could force its cyclic share. Two probability models give different answers. In both, assign the slice probability $1/16$. In the first model give every slice field $C_9$, put probability $7/16$ on $C_3$ outside the slice, and give the rest trivial 3-part. In the second model give every slice field $C_3^2$, put probability $4/16$ on $C_3$ outside the slice, and again give the rest trivial 3-part. Both models have an expected $8/16$ cubic records per field.

At each prime $q$, independently assign ramification with probability $1/(q+1)$ and split or inert quadratic behavior with probability $q/(2(q+1))$ each. At a split prime choose the evaluation vector uniformly in the quotient modulo three. Every nonzero character sees a uniform value in $\mathbf F_3$. Each cubic record therefore has the same leading splitting law, including the joint law at every fixed finite list of primes, in both models. The two models agree on the entire first-inert-prime law and on the slice size. On that slice their elementary fractions are zero and one. This identifies the information the single-cubic count loses. A direct arithmetic test uses **two cubics of the same discriminant** or tests their liftability.

In the actual window, 101 elementary fields have first prime 2, giving 303 equal-prime pairs already at that prime. The primes through 31 capture all 350 elementary fields on the slice in this window. Proving the asymptotic pair count on the slice, with its actual discriminant condition, would distinguish the two groups. [Full finite counts](FirstInertPrimeExamples.txt)

## Counting the first-prime pairs at two with one cubic at a time

The missing correlation can be supplied by an ideal test on the same discriminant. Suppose $p^2\parallel h(D)$ and a degree-$p$ character field has first inert prime $q$. Write $P_q$ for either quadratic prime ideal above $q$. Its class has nonzero image modulo $p$, because the character detects it. If the Sylow group is cyclic, that image forces its $p$-part to have order $p^2$. If it is elementary, the $p$-part has order $p$. Consequently
$$P_q^{\,h(D)/p}\ \text{is principal}\quad\Longleftrightarrow\quad A_p\simeq C_p^2.$$
This holds for **every** character record on the slice. Each elementary quadratic field contributes $p+1$ principal records. Each cyclic quadratic field contributes one nonprincipal record. One ideal test per cubic thus suffices, even when earlier primes did not generate the Sylow group. [Earlier subgroup power criterion](ValuationTwoPrimeOrders.md)

At $p=3,q=2$ an elementary field detected at 2 contributes three cubic records and three equal-first-prime pairs. Thus the pair count at 2 is exactly the count of single cubic records inert at 2 with $9\parallel h(D)$ and principal $P_2^{h(D)/3}$. In this situation $D\equiv1\bmod8$. In the basis $1,(1+\sqrt D)/2$, the principality condition is
$$u^2+|D|v^2=4\,2^{h(D)/3},\qquad u,v\ \text{odd}.$$
Indeed the norm of $(u+v\sqrt D)/2$ is the left side divided by four. For even norm, an element divisible by exactly one prime over 2 has odd $v$ and hence odd $u$. If $v$ is even, its reduction modulo 2 is scalar, and even norm forces both prime ideals to divide the element. Conjugating exchanges the two possible orientations. The exponent still depends on the discriminant.

At $D=-6583=-29\cdot227$, the three monic cubics below all have polynomial discriminant $-6583$, so they generate maximal orders. Each reduces to an irreducible cubic at 2. The root counts at 7 and 17 distinguish all three fields.

| Defining polynomial | Roots mod 7 | Roots mod 17 |
|---|---:|---:|
| $x^3+x^2+12x+1$ | 0 | 0 |
| $x^3+2x^2+3x+17$ | 0 | 3 |
| $x^3+6x^2+x+7$ | 3 | 0 |

The class number is 36 by reduced forms. The principal generator is $(99+\sqrt{-6583})/2$, since $99^2+6583=4\cdot2^{12}$. For comparison, the field $D=-199$ has class number nine and its cubic has first inert prime 2. The corresponding equation is $u^2+199v^2=32$, which has no solution with $v$ odd. These give the two different outcomes in the one-record count.

The pair formulation has a simple local description in binary cubic forms. In the Delone–Faddeev parametrization, an integral form $a x^3+b x^2y+cxy^2+d y^3$ is irreducible modulo two exactly when $a,d,b+c$ are all odd. Evaluate it at the three points of the projective line over the field of two elements. Count pairs of distinct equivalence classes satisfying this parity condition, with the same negative fundamental discriminant. The two distinct cubic fields already force nine to divide the quadratic class number. Excluding class numbers divisible by 27 selects the desired slice. Estimating this common-discriminant count, or equivalently estimating the single-record count with the principal norm equation, is the remaining arithmetic step at 2. [Bhargava, Shankar and Tsimerman, cubic parametrization and splitting](https://arxiv.org/pdf/1005.0672)

I reran the entire $9\parallel h$ window through 200,000 with prime-ideal decomposition in the maximal cubic orders. Of 6,695 cubic records, exactly 1,400 had principal powers and 5,295 had nonprincipal powers. This gives $1400/4=350$ elementary quadratic fields. At the first prime 2 there were 303 principal records, matching exactly the independently computed pair count, and 1,255 nonprincipal records. [Independent PARI/GP check](check-first-inert-powers.gp) · [Exact output](FirstInertPowerExamples.txt)

## Reproducible checks and attribution

Through $|D|\le200000$ I enumerated 25,009 cubic fields and 23,515 quadratic fields with nontrivial 3-torsion. There were 498 rank-two fields. The first-prime multiplicities agreed with independent quadratic ideal calculations on every discriminant. At the prime 2, for example, 6,147 cubic fields had their first inert prime there. This was the first independent generator in 5,835 quadratic fields and the last in 5,679. The slice $9\parallel h$ contained 5,295 cyclic and 350 elementary groups, yielding 1,050 equal-prime pairs. The largest first inert prime in the complete window was 79, at $D=-111763$. [PARI/GP census](check-first-inert-primes.gp) · [All prime rows and exact sums](FirstInertPrimeExamples.txt)

For the six lift examples I enumerated the reduced forms of each discriminant. I found a represented split prime in each nontrivial 3-power order class. Factoring a cubic at these primes determines the first torsion level on which its character is nontrivial, and hence the largest lift exponent. I compared the resulting multisets against independently certified PARI class groups. This includes $C_9,C_{27},C_9\times C_3,C_3^2$ and $C_9\times C_3^2$. For $D=-3299$, three cubic fields have first prime 3, but only one of those three lifts to degree nine. [Lift test](check-first-inert-heights.gp) · [All six outputs](FirstInertLiftExamples.txt)

Syxtek (GitHub **Atlascassiel**) with Codex. Cohen and Lenstra supply the conjectural weights. The arithmetic uses Gauss reduction, unramified class field theory, Hasse, Davenport and Heilbronn, Klagsbrun, and Bhargava, Taniguchi and Thorne. PARI/GP supplies field enumeration, prime decomposition and quadratic class group certificates. Six supporting finite identities and implications passed the pinned Lean 4.33.1 kernel. The mathematical arguments about number fields and limits are given in prose. [First-prime distribution, mean and second moment](FirstInertPrimeMoments.md) · [Checked Lean source](FirstInertPrimes.lean) · [Earlier work by this project on small prime lists](CommonSplitGenerators.md)
