# One sextic class number identifies three quadratic 3-Sylow groups

The exact quadratic groups $C_3$, $C_9$ and $C_{27}$ can each be counted with a single test on a different family of fields. Enumerate the complex cubic fields $F$ of negative **fundamental** discriminant through $X$. For each one, form its Galois closure $L$, the smallest Galois field containing it, and count the factors of three in the class number $h(L)$. Exponents zero, one and two count exactly the quadratic fields with the three respective groups. Each qualifying quadratic field contributes one cubic field. The first ambiguous exponent is three. [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier recovery using a cubic class group and its normal closure](CubicClassDescent.md)

## Why the test works

Let $K$ be the imaginary quadratic field of the same fundamental discriminant as $F$. Write $r$ for its 3-rank, the number of independent factors in its 3-Sylow group. Let $v,a,s$ be the exponents of three in $h(K),h(F),h(L)$, respectively. The extension $L/K$ is unramified of degree three. Hasse's correspondence gives $(3^r-1)/2$ cubics over each such $K$. Gerth's Theorem 3.4 gives cubic 3-rank $r-1$. Consequently $1\le r\le v$, $r-1\le a$, and $r=1$ exactly when $a=0$. [Hasse's correspondence in Bhargava and Varma](https://arxiv.org/abs/1401.5875) · [Gerth's rank theorem](https://doi.org/10.4064/aa-30-4-307-322)

The Scholz class-number relation in this unramified imaginary family gives

$$3h(L)=h(K)h(F)^2,\qquad s+1=v+2a. \tag{1}$$

To see the unit factor, use the class-number and unit-index identities in the proof of Mayer's Proposition 4.4, before the specialization to a quadratic group of type $(3,3)$. The proof of his Proposition 4.2 gives relative unit index one for an unramified extension. The unit norm index is also one because the quadratic units are $\pm1$ and each is its own cubic norm. The quadratic discriminants $-3,-4$ have class number one and give no cubics here. The resulting factor in the class-number formula is $1/3$. [Mayer, §§4.2 and 4.4, with the formulas of Scholz, Moser and Schmithals](https://arxiv.org/pdf/1403.3899)

Equation (1) gives $s+1\ge r+2(r-1)$, hence $3(r-1)\le s$. If $s\le2$, then $r=1$, $a=0$ and $v=s+1$. A finite abelian 3-group of rank one is cyclic. Conversely, if the quadratic group is cyclic of order $3^{s+1}$, its unique cubic gives exactly that sextic exponent. At $s=3$, the possibilities are $r=1,v=4$ or $r=2,v=2,a=1$. The corresponding quadratic groups are $C_{81}$ and $C_3\times C_3$. [Four finite deductions checked in Lean](SexticClassOrders.lean)

The split group of order nine has a second exact test. Count the cubics with $a>0$ and $s=2a+1$. Equation (1) gives $v=2$, and Gerth gives $r\ge2$, so the quadratic group must be $C_3\times C_3$. Each such quadratic field contributes four cubics. Dividing the resulting cubic count by four recovers the ordinary field count at every cutoff.

## What the conjecture now asks

Write $\gamma_3=\prod_{i\ge1}(1-3^{-i})$. The cubic count divided by the ordinary quadratic count tends to $1/2$ by Davenport and Heilbronn. The Cohen–Lenstra weight of $C_{3^k}$ is $\gamma_3/(2\cdot3^{k-1})$. Thus the three cyclic cases of the exact conjecture are equivalent, one by one, to limiting proportions $\gamma_3$, $\gamma_3/3$ and $\gamma_3/9$ for the sextic exponents zero, one and two in the cubic sample. The split group of order nine has 48 automorphisms. Its conjectural quadratic frequency is equivalent to a cubic frequency of $\gamma_3/6$ for $a>0,\ s=2a+1$. These limiting estimates remain open. [Cubic counting theorem](https://arxiv.org/pdf/2107.12819) · [Original group weights](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

The same inputs make the earlier tail comparison computable from the two ordinary class numbers. In its marked cubic count, the condition $v\le k$ becomes $1+s\le k+2a$. This gives an alternative to computing the quadratic class number for each marked record. [Cumulative inequality and its remaining arithmetic estimate](ValuationCubicTails.md)

## Field checks and the first ambiguity

PARI certified all 508 cubic class numbers and their 508 sextic class numbers for negative fundamental discriminants through 5,000. I compared the tests with a separate enumeration of the 1,524 quadratic fields. Both counts gave 385 groups $C_3$, 95 groups $C_9$, 15 groups $C_{27}$ and two groups $C_3\times C_3$. The last count used eight qualifying cubics divided by four. The full integer class-number relation (1) held at every cubic. [Reproduce the census](check-sextic-class-orders.gp)

| Quadratic discriminant | Cubic polynomial | $h(F)$ | $h(L)$ | Quadratic 3-Sylow group |
|---:|---|---:|---:|---|
| $-31$ | $x^3+x+1$ | 1 | 1 | $C_3$ |
| $-527$ | $x^3+5x+1$ | 1 | 6 | $C_9$ |
| $-1399$ | $x^3+7x+1$ | 2 | 36 | $C_{27}$ |
| $-3671$ | $x^3-x^2-2x-11$ | 1 | 27 | $C_{81}$ |
| $-4027$ | $x^3+10x+1$ | 6 | 108 | $C_3\times C_3$ |

The last two sextic class numbers each contain exactly three factors of three. Their quadratic groups have different orders and different ranks. This proves that the first three tests cannot be extended to a fourth using this exponent alone. Gerth also used the discriminant $-4027$ in his paper. [Gerth's examples](https://bibliotekanauki.pl/articles/1393414.pdf)

Syxtek (GitHub **Atlascassiel**), working with Codex. The class-number and rank formulas are established results of the authors credited above.
