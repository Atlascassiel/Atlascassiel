# Complete class groups for 9,172 fields above discriminant $10^{24}$

I determined the **entire ideal class group** in every field of the selected sextic family with $10^{24}<|D|\le2\cdot10^{24}$. Exactly **4,464 of 9,172** have 3-primary group $C_3\times C_3$. The other 4,708 have a larger 3-primary group. The verification uses explicit quadratic forms, genus characters and an independent integer upper bound for each class number. It is unconditional. This family already has two independent cubic characters, so the fraction $4464/9172$ applies to this finite family. The limiting frequencies in the original Cohen–Lenstra question remain open. [Complete table with generators and bounds](SexticFullGroups.tsv) · [Exact site problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## What the full sums say

Use the squarefree values $d=s^6-56s^3v^3+676v^6$ and set $D=-3d$. Here $s,v$ are positive and odd, $1\le s/v\le12/5$, $3\nmid s$, $3\parallel v$, $v>3$, $5\mid s+v$ and $5\nmid v$. In this window there are no duplicate discriminants. Write $S=8h(D)$ for the complete signed digit sum of the real quadratic order of discriminant $-27D$, where $h(D)$ is the imaginary quadratic class number. The two independent order-three characters force $9\mid h(D)$. This makes the last column below an exact group test. [Family and cubic characters](FirstPrimeTwoPairs.md) · [Complete real-order identity](MirrorPeriods.md)

| $S\bmod27$ | Distinct fields | 3-primary group |
|---:|---:|---|
| 0 | 4,708 | Order divisible by 27 |
| 9 | 2,269 | $C_3\times C_3$ |
| 18 | 2,195 | $C_3\times C_3$ |

The 3-ranks are two in 7,599 fields, three in 1,543 and four in 30. The 29 different group types include one $C_{531441}\times C_3$ at $D=-1032421340016783831696879$. Hasse's correspondence gives $(3^r-1)/2$ cubic fields of each discriminant of 3-rank $r$. The window therefore accounts for 51,655 cubic fields. Exactly 17,856 lie over the elementary order-nine group. These elementary fields contribute 13,392 unordered pairs of cubics with common first inert prime 2. [Cubic counts and first-prime labels](SexticCharacterDigits.md)

Let $H$ be the earlier signed sum of 25 marked terms, and let $R=S-H$. Their exact residues agree modulo 27 in **348** fields. Centering each marked digit first gives 317 agreements. Every one of the 27 values of $H\bmod27$ occurs with **each** of the three possible complete residues. For example, the following fields all give $H\equiv4\bmod27$.

| $(s,v)$ | Absolute discriminant | Class number | $S\bmod27$ |
|---|---:|---:|---:|
| $(7967,3543)$ | 1000163679281623349389191 | 633609826848 | 0 |
| $(3917,2913)$ | 1000378720526309416533711 | 541873522080 | 9 |
| $(6779,3291)$ | 1002202372817591146971519 | 986695726896 | 18 |

Set $T=\lfloor H/9\rfloor\bmod3$ and $V=(R+(H\bmod9))/9\bmod3$, taking the least nonnegative remainder. The second quotient is integral because $9\mid S$. The true digit is $T+V\bmod3$. These are the actual joint counts.

| $T$ | $V=0$ | $V=1$ | $V=2$ |
|---:|---:|---:|---:|
| 0 | 1,560 | 795 | 745 |
| 1 | 763 | 699 | 1,595 |
| 2 | 751 | 1,553 | 711 |

The real part of the average of $\exp(2\pi i S/27)$ in this window is exactly $619/2293$. The elementary share is two thirds of one minus that real part. Uniformity of $T$ in the limit is already proved. To obtain the limiting share in this family one needs its joint distribution with $V$, or just this one real Fourier average. [Proof for the 25 marked terms](SexticPeriodTerms.md)

## How a field is certified

PARI's `quadclassunit` proposes positive definite forms and invariant factors. For proposed factors $n_i$ and classes $g_i$, verify $g_i^{n_i}=1$ by exact form composition. For each prime $p\mid\prod n_i$, take the elements $g_i^{n_i/p}$ with $p\mid n_i$. Test one vector on every projective line to verify their linear independence over $\mathbf F_p$. A nontrivial kernel of the proposed presentation would contain an element of prime order. Thus the forms generate a subgroup $J$ with exactly the asserted type and order $m=\prod n_i$. All integer factorizations in the verifier use PARI's proved-prime setting. [Quadratic forms in PARI](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Quadratic_number_fields_and_binary_quadratic_forms.html) · [Subgroup verification](sextic_full_groups.gp)

Next check how $J$ maps into the quotient by the squares of the class group. If $t$ distinct odd primes divide the odd fundamental discriminant $D$, Gauss's genus theorem gives a quotient of dimension $t-1$ over $\mathbf F_2$. For its character at $p\mid D$, evaluate $(a/p)$ on a primitive form $[a,b,c]$ if $p\nmid a$, and $(c/p)$ otherwise. The coefficients reduce to a unit times a square modulo $p$. This gives the same symbol as a represented unit, with quadratic reciprocity converting the prime-discriminant character to this expression. The verifier checks that the columns of the forms span dimension $t-1$. Thus every class is a square times an element of $J$. Squaring is surjective on the finite quotient $\mathrm{Cl}(D)/J$, so its order is odd. An even-order quotient would have a nonidentity element of order two, making squaring noninjective. [Cox, Theorem 6.1 on genera](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=133) · [Supporting Lean statements](SexticFullGroups.lean)

Finally compute an upper bound $U$ for $h(D)$ from the discriminant alone. Every class has a reduced form with leading coefficient at most $\lfloor\sqrt{|D|/3}\rfloor$. Count possible primitive ideal norms up to that bound. The implementation uses the exact splitting at rational primes through **10,000**, treats larger primes as split, and rounds logarithms down to sixteenths of a bit. Each choice preserves an upper bound. All 9,172 fields satisfied $m\le U<3m$. Since the index is odd, it is one. Across the window $U/m$ ranged from about 2.4294 to 2.7917. The genus check is what excludes index two in every row. [Proof of the bound and its broader range](PrimeIdealBoundLaw.md) · [Exact integer implementation](rounded_ideal_bound.cpp)

For the middle field of the worked example, the two verified factors have orders $45156126840$ and $12$. The primes in its discriminant are $3,28201,11824388266684507837$. In that order the rows of the genus matrix are $(1,0),(0,1),(1,1)$, with 1 encoding a negative symbol. They give rank two. The computed bound is $1446512057538<3\cdot541873522080$. The forms in the table therefore generate the whole group, and both of its 3-primary factors have order three.

## The two marked prime classes

Both 2 and 5 split in these imaginary fields. Choose a prime ideal above each. Their two class images are independent under the two constructed cubic characters. For a class $g$, write $o_3(g)$ for the power of three dividing its order. When both marked orders are three, their 3-primary parts generate a direct summand $C_3^2$. Indeed the two cubic characters restrict to an isomorphism from that subgroup onto $C_3^2$, which gives a retraction. If the full 3-rank is two, the complementary summand must vanish. Conversely an elementary order-nine group gives both orders three. [Independence of the evaluations at 2 and 5](SexticCharacterDigits.md#every-cubic-character-in-the-census)

In 3,761 of the 4,708 larger groups, at least one marked order exceeds three. In 947 larger groups both marked orders are exactly three. The latter require an additional independent class. The verifier computes both orders using exact powers of the split prime forms. These two cases identify distinct arithmetic counts that a proof of the limiting elementary share must control.

## Reproducing the result

With Python 3.10 or later, PARI/GP and a C++17 compiler supporting 128-bit integers, run `python3 -I -B check_sextic_full_groups.py` in this directory. The verifier enumerates every squarefree parameter pair, checks the fixed forms in the table, tests every group and genus relation, recomputes every upper bound, checks both marked prime orders, and reconstructs the full joint counts. Two implementations of the coefficient calculation are compared on small fields and on the two ends of the large window. The default verification uses the published forms directly. To repeat discovery, read `sextic_full_groups.gp` in GP, enable `default(factor_proven,1)` and run `full_discover(10^24)`. The Python verifier can turn its output into a fresh table using `--build-from` and `--output`. Different valid generators can certify the same group. [Verifier](check_sextic_full_groups.py) · [All field certificates](SexticFullGroups.tsv)

Syxtek (GitHub **Atlascassiel**) with Codex. Gauss's reduction and genus theory, Hasse's cubic correspondence, the previously credited explicit cubic construction, and Dusart's prime-counting estimate supply the mathematical inputs. The problem Activity includes @perturbedmuffin's observation about the gap left by the first 3-torsion mean. The count above measures the complete group on a specific family. Extending it to the limiting distribution in all imaginary quadratic fields and at every odd prime remains the goal. [Current proof and submission tracker](Resume.md) · [Problem Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
