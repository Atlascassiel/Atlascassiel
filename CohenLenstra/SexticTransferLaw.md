# Four marked cubics and a class number divisible by 27

Let $N(X)$ count distinct negative fundamental discriminants $D$ with $X<|D|\le2X$ having both of the following properties.

* Four different cubic fields of discriminant $D$ have first inert primes $2,2,2,5$. A prime is inert when its residue degree in the cubic field is three.
* The imaginary quadratic field $K=\mathbf Q(\sqrt D)$ has class number divisible by 27.

Then $N(X)/X^{1/3}\longrightarrow\infty$. The same growth holds if the second condition is replaced by “the 3-primary class group has a direct factor of order three.” Each field counted has 3-rank at least two. The two counts can overlap. These are lower bounds for distinct discriminants. The exact group frequencies in the original Cohen–Lenstra question remain open. [Original question](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier four-cubic lower bound](FirstPrimeTwoPairs.md)

## A class of order three that both characters can read

Fix $n=101+3190j$ for an integer $j\ge0$ and put $m=3n+10$. Choose positive $s,v$ with $1\le s/(nv)\le12/5$, $v\equiv3\bmod30$, $s\equiv1\bmod6$ and $s\equiv-nv\bmod5$. Keep squarefree values

$$d=s^6-2(m^3+n^3)s^3v^3+(m^3-n^3)^2v^6,\qquad D=-3d.$$

The two cubics have the shape $T^3-3u_i T-h_i$, with $(u_1,u_2)=(snv,smv)$ and $(h_1,h_2)=(s^3+(n^3-m^3)v^3,s^3+(m^3-n^3)v^3)$. Both have field discriminant $D$. Both are inert at two, and only the first is inert at five. Their unramified cubic characters $\chi_1,\chi_2$ on the class group are independent. The four lines they span give the four stated first primes. [Field discriminants, local factorizations and Hasse correspondence](FirstPrimeTwoPairs.md#the-four-first-inert-primes)

Write $C=m+n$, $B=m^2+mn+n^2$, and put

$$a=s^2+Csv+Bv^2,\qquad b=s^3+2Cs^2v+2Bsv^2+CBv^3.$$

The identity $4a^3-3b^2=d$ gives the primitive positive form $R=[3a,3b,a^2]$ of discriminant $D$. Its class has order three for all sufficiently large parameters in this sector. Indeed squarefreeness gives $\gcd(a,b)=1$, and $3\nmid a$. The ideal $I=(3a,(-3b+\sqrt D)/2)$ has $I^3=(3(3b-\sqrt D)/2)$. At primes dividing $a$ only one conjugate factor divides $(3b-\sqrt D)/2$, with valuation three times its valuation in $I$. At three the two sides have valuation three. Moreover $3a$ is not a square and a nonrational algebraic integer has norm at least $3d/4$. In the sector, $a=O((nv)^2)$ and $d\gg(nv)^6$, so $I$ eventually has no generator of norm $3a$. [Proof of the ideal identity in the fixed-slope case](GaussianMirror.md#the-class-and-the-real-cubic) · [Lean polynomial identities](SexticTransferLaw.lean)

## Turning the two readings into residue conditions

Introduce the imaginary quadratic field $k=\mathbf Q(\lambda)$, where $\lambda^2-C\lambda+B=0$, and $\gamma=s+\lambda v$, so $N_{k/\mathbf Q}(\gamma)=a$. At $s=-\lambda,v=1$, the two constant parameters $h_i$ become $2nB-mn\lambda$ and $2mB-mn\lambda$. The value of $b$ there is $mn\lambda$. Each specialized cubic has discriminant $(9mn\lambda)^2$. Thus each defines a cyclic cubic character $\rho_i$ over $k$, allowing the zero character for a split algebra initially. Orient it by the discriminant square root $9mn\lambda$. The two prime computations below also establish that each character is nonzero.

For an odd rational prime $q\mid a$, let $\mathfrak q$ divide $(\gamma)$ over $q$. Then $v$ is a unit at $q$, since $\gcd(s,v)=1$. The residue of $s/v$ equals $-\lambda$. The identity for $d$ and squarefreeness imply $q\nmid b$ and $q\ne3$. Hence $mn\lambda$ is a unit at $\mathfrak q$ and the specialized cubics are unramified there. Dividing the roots of the original cubics by $v$ identifies their reductions with the specialized cubics and divides their oriented discriminant roots by $v^3$. The root selected by $R$ becomes $9b/v^3=9mn\lambda$ in the residue field. If $\mathfrak q$ has residue degree $f$, its Frobenius is the $f$-th power of the rational residue Frobenius. Summing its signed reading over the prime powers dividing $(\gamma)$ therefore counts the reading at $q$ with multiplicity $v_q(a)=\sum_{\mathfrak q\mid q} f\,v_{\mathfrak q}(\gamma)$. This argument also covers primes dividing the index of the order $\mathbf Z[\lambda]$. [Signed trace formula for the two orientations](TraceFormClasses.md)

There is one factor of 2 in $a$, since for odd $m,n,s,v$ we have $a\equiv2+(m+1)(n+1)\equiv2\bmod4$. Two ramifies in $k$. Inertia of degree two would make the valuation of the norm even. Splitting would make both primes divide $\gamma$, as both roots of the quadratic reduce to one. Hence the contribution of $(\gamma)$ at two is the value of $\rho_i$ at one fixed prime, with multiplicity one. The original cubic reading of $R$ at two is also fixed. Both cubic polynomials reduce to $T^3+T+1$. The trace of $T^2T^2$ is zero in this residue algebra. The plus orientation has trace $(-3h_i-9b)/2$, an even integer because $h_i\equiv s+(n-m)v$ and $b\equiv3s+Cv\bmod4$. The quadratic prime above three has class of order at most two, so its cubic reading is zero. Thus for a fixed slope there is a fixed vector $c$ with

$$ (\chi_1(R),\chi_2(R))=c+\bigl(\rho_1((\gamma)),\rho_2((\gamma))\bigr)\quad\text{in }\mathbf F_3^2.$$

Here $\rho_i((\gamma))$ means the Artin symbol of the principal ideal. Its conductor is supported at primes dividing $3mn\lambda$, from the displayed polynomial discriminant. The local argument shows that $\gamma$ is a unit at every conductor prime. Artin reciprocity implies that the pair of values depends only on $\gamma$ modulo a fixed ideal of $k$. Choose a positive rational integer $M$ divisible by 30 such that $M\mathcal O_k$ lies in both conductor ideals. Include each prime square dividing the support of $M$ by raising its exponent to at least two. The choices below allow $M$ coprime to 11 and 29. [Milne, global class field theory and ray class groups](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

## Two primes generate all nine pairs

For $q=11,29$, the polynomial for $\lambda$ has two distinct roots modulo $q$. The table gives the signed Frobenius at each prime of $k$ above $q$. Its last column sums the two rows over that rational prime in $\mathbf F_3^2$. All slopes in the progression give the same table because $3190=10\cdot11\cdot29$.

| $q$ | root $\lambda\bmod q$ | first reading | second reading | reading on $(q)$ |
|---:|---:|---:|---:|:---|
| 11 | 1 | 1 | 0 | |
| 11 | 6 | 0 | 0 | $(1,0)$ |
| 29 | 14 | 1 | 0 | |
| 29 | 23 | −1 | 1 | $(0,1)$ |

The table can be checked with polynomials of degree at most two. At the listed root $l$ use $k_0=n$ or $m$, $u=-k_0 l$, $h=2k_0B-mnl$ and $P=T^3-3uT-h$. Work in $\mathbf F_q[T]/(P)$. If $T^q=T$, the reading is zero. Otherwise compute $2\operatorname{Tr}(T^2T^q)$. Its value is $-3h-9mnl$ for $+1$ and $-3h+9mnl$ for $-1$. The two possibilities are distinct. For instance at $n=101,q=11,l=1$ the first polynomial is $T^3+6T+8$ modulo 11, and the second splits. [Exact finite-field calculation](sextic_transfer.gp)

Multiply each admissible residue pair $(s,v)\bmod M$ by $11^4$ or by $29^4$. Both scalars are one modulo 30 and are units modulo $M$. The two permutations preserve all base congruences, and $d$ is homogeneous of degree six, so they preserve the exclusion of prime squares at primes dividing $M$. Their actions on the readings add $(1,0)$ and $(0,1)$ because $4\equiv1\bmod3$. All nine reading pairs therefore have the same number of admissible residue classes.

Each admissible residue class has the same asymptotic squarefree parameter density. The real region is the same for each class, the squarefree conditions at primes dividing $M$ are decided by the class, and at every other prime the Chinese remainder theorem gives the same local density. Truncating the prime-square sieve and then using the squarefree binary-form theorem on an enclosing box controls its tail for each fixed $M$. This proves a share of $1/9$ of the squarefree **parameter pairs for each fixed slope** for each reading. [Squarefree values of binary forms, Xiao](https://arxiv.org/abs/1505.05587) · [Localized sieve on this sector](FirstPrimeTwoPairs.md#counting-distinct-discriminants)

## From parameter pairs to distinct fields

The map $(\chi_1,\chi_2)$ on the class group is onto $\mathbf F_3^2$. On the zero reading pair its kernel contains $R$ of order three. The kernel has index nine, proving $27\mid h(K)$. On any nonzero reading pair one of the characters restricts to an isomorphism on $\langle R\rangle$. Its inverse gives a retraction onto that cyclic subgroup, so a direct factor of order three splits off.

Write $(x,y)=(\chi_1(R),\chi_2(R))\ne(0,0)$. Choose the prime above two if $x\ne y$, or the prime above five if $x=y$. The character $y\chi_1-x\chi_2$ kills $R$ and is nonzero on the selected prime. At two the readings on either chosen prime agree and are nonzero, since the two cubic polynomials coincide modulo two and their constant parameters agree modulo four. At five the first reading is nonzero and the second is zero. If the 3-part of the selected prime-class order is $w$, its 3-primary component therefore generates, with $R$, a subgroup $C_3\times C_w$. Its index is $J=h_3/(3w)$, where $h_3$ is the 3-part of the class number. Index one gives the whole group $C_3\times C_w$. Index three gives $C_3^2\times C_w$. This follows by reducing the two independent generators modulo three, then comparing orders. In the limit the selection uses two on six ninths of the parameter pairs and five on two ninths. [Group argument and index formula](GaussianMirror.md#one-small-prime-recovers-7976-groups)

For each fixed slope the full parameter count in this window is asymptotic to $c_{m,n}X^{1/3}$. The previously proved bound is $c_{m,n}\gg 1/[n(\log\log(100n))^A]$ with fixed $A$. Its sum still diverges on $n=101+3190j$. The zero reading supplies one ninth of each constant, and the nonzero readings supply eight ninths. For a fixed finite list of slopes, the number of repeated representations off the lines of the surfaces $F_{m,n}=F_{m',n'}$ is $o(X^{1/3})$. Distinct slopes have no line of nonzero common value. On each individual slope, at most $6\cdot6!$ automorphisms identify a given pair with another. These bounds also apply to any subset selected by the readings. Divide the sum of the selected constants by $6\cdot6!$ to bound the limit inferior for distinct fields. Taking successively larger fixed finite lists proves both growth statements. The argument claims no uniform rate in the slope cutoff or limiting proportion among all quadratic fields. [Sector constants, inequivalent slopes and bounded multiplicity](FirstPrimeTwoPairs.md#increasing-the-fixed-slope-lower-bound) · [Stewart and Xiao, equation (2.5)](https://arxiv.org/abs/1605.03427)

## A check with actual ideal classes

At the first slope $(m,n)=(313,101)$ there are 124 admissible squarefree pairs with $v=3$ or $33$. All nine readings occur. Seven have zero reading. For $(s,v)=(3937,33)$ the fundamental discriminant is $-2996534270241778022869071$. Raise the prime classes above two and five to $43316246144$, obtaining $P,Q$. Both are killed by 27 and $R$ is killed by three. Direct reduction gives 27 distinct forms among $R^iP^jQ^k$, $0\le i,j,k\le2$. This certifies a 3-subgroup of order at least 27 independently of the returned class-number estimate. Four Lean lemmas check the polynomial identities and the bijection of translated fibers. The analytic and class-field arguments above are written proofs. [PARI check](sextic_transfer.gp) · [Lean file](SexticTransferLaw.lean)

I also certified the complete ideal class groups of all 124 fields. Exactly 64 have 3-primary group $C_3^2$. The example above has class number $1169538645888$ and 3-primary group $C_9\times C_3$. Of the 117 fields on nonzero branches, $J=1$ in 103 and $J=3$ in 13, so one prime order and the class number identify 116 groups. The exception has $D=-2167718819672556027429231$, readings $(2,2)$, selected prime five, $w=3$, index nine and group $C_9\times C_3^2$. For every field the verifier proves the order of the subgroup generated by explicit forms, checks that it spans the genera and computes a separate upper bound below three times that order. Its odd index must therefore be one. Run `python3 -I -B check_sextic_transfer.py` with PARI and a C++17 compiler. [Full population verifier](check_sextic_transfer.py) · [Proof of the certificate](SexticFullGroups.md#how-a-field-is-certified)

Syxtek, using the GitHub account Atlascassiel, worked with Codex on the transfer calculation and the two marked lower bounds. The construction builds on Craig and Hasse. The counting argument uses the squarefree-value and surface bounds credited above. The next exact group count must still distinguish rank two and class-number valuation two on the nonzero branches. [One-prime test for the exact group at the original slope](GaussianMirror.md#one-small-prime-recovers-7976-groups) · [Problem Activity and contributors](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
