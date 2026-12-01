# What finitely many real quadratic digits can detect

Choose imaginary quadratic fields by absolute fundamental discriminant. In any positive-density group selected by finitely many of the real-order digits described below, **reduced modulo a fixed integer**, the mean size of the imaginary 3-torsion still tends to two. In particular at least half the selected fields have trivial 3-primary class group in the lower-limit sense. At most one eighth can have two independent order-three classes in the upper-limit sense. This applies even when the selected digits give exactly the residues required for a class group of order nine by the full formula. [Full order and rank test](MirrorPeriods.md)

## Equidistribution with a cubic field attached

Let $m(D)$ count cubic fields of negative fundamental discriminant $D$. For every fixed $\lambda\ne0$, and finitely many prescribed local congruences on the discriminant,

$$
 \sum_{\substack{X<|D|\le 2X\\D\ \mathrm{in\ the\ prescribed\ classes}}}
 m(D)\exp(2\pi i\lambda\sqrt{|D|})=o(X).
$$

Here is a proof of cancellation. Use the ordinary integral binary cubic $aU^3+bU^2V+cUV^2+eV^3$. Its negative discriminant as a function of $e$ is $Q=Ae^2+Be+C$, where

$$
 A=27a^2,\quad B=4b^3-18abc,\quad C=4ac^3-b^2c^2 .
$$

On $Q>0$, the third derivative of $\sqrt Q$ is $3(B^2-4AC)(2Ae+B)/(8Q^{5/2})$, and $B^2-4AC=16(b^2-3ac)^3$. Away from the two zero hypersurfaces this derivative has a fixed sign and size comparable to $t^{-1}$ on a sufficiently small fixed box scaled by $t=X^{1/4}$. This follows from homogeneity of degree two of the square root. A fixed arithmetic progression of the fourth coefficient changes the constants. The third derivative test bounds its exponential sum by $O(t^{5/6})$. There are $O(t^3)$ choices for the other coefficients. Each such box therefore gives $o(t^4)=o(X)$. The constants in this argument may depend on the box, the congruences and $\lambda$. [Polynomial factor in Lean](MirrorPeriods.lean) · [Third derivative test, Robert and Sargos](https://perso.univ-st-etienne.fr/rool6510/robert-2003-acta.pdf)

To pass from boxes to fields, use the complex root $z=x+iy$ with $y>0$, the real root $r$, and $a>0$. In the interior of $0<x<1/2,\ |z|>1$, each orbit has at most one representative. Indeed the extended modular group sends a unique interior point of the upper half-plane into this half of the usual modular fundamental region, and the remaining sign is fixed by $a>0$. Put $H=(r-x)^2+y^2$. The absolute discriminant is $4a^4y^2H^2$. The absolute Jacobian from the four root coordinates to the four coefficients is $4a^3 yH$. At cutoff one, integrating first in $a$, then in $r$, leaves $\pi\,dx\,dy/(4y^2)$. The half fundamental region has hyperbolic area $\pi/6$. Thus the volume per unit of discriminant is $\pi^2/24$, also valid for the normalized interval $(1,2]$. [Jacobian numerator in Lean](MirrorPeriods.lean) · [Davenport–Shintani normalization, Theorem 5](https://arxiv.org/pdf/1005.0672)

For a finite congruence condition of local density $\mu$, compact boxes in this domain have ordinary lattice density $\mu$. Reducible cubics in a coefficient box of side $O(t)$ contribute $O(t^3)$. To see this, a primitive linear factor of height $n$ has $O(n)$ choices and its complementary quadratic has height $O(t/n)$. Multiplication of nonzero real polynomials of bounded degree has a positive minimum height when both factors have height one, by compactness. Summation over $n\ll t$ gives the bound. Exhaust the interior by compact boxes avoiding the two derivative zero sets. They have measure zero. Theorem 26 of Bhargava, Shankar and Tsimerman gives total irreducible orbit count $(\pi^2/24)\mu X+o(X)$. The missing mass, including the boundaries and cusp, can therefore be made an arbitrarily small fraction of $X$. Finally impose fundamentality first through a fixed prime bound $Y$, then at all primes. The difference between the two unweighted counts bounds the absolute error in the oscillating sum. Their leading constants converge as $Y\to\infty$, by the fundamental-discriminant sieve. Every fundamental cubic order is maximal. This proves the assertion for cubic fields. [Finite congruences, Theorem 26, and fundamental sieve, §§8–9](https://arxiv.org/pdf/1005.0672)

For ordinary quadratic fields the same cancellation follows by the squarefree sieve. For fixed congruences, $\lfloor c\sqrt{|D|}\rfloor\bmod L$ is uniform for fixed positive $c$ and positive integer $L$. Indeed the intervals where this floor equals $j$ have lengths $(2j+1)/c^2$. On each interval, counting a fixed progression costs $O(1)$ beyond its length divided by the modulus. First sieve squares up to a fixed bound, then remove the tail. The same interval proof applies to fractional subintervals and gives uniform distribution of $c\sqrt{|D|}$ modulo $L$. For the cubic count use the exponential estimate for all nonzero Fourier frequencies and Weyl’s criterion.

For each admissible fixed discriminant progression, the ratio of cubic to quadratic counts tends to one half. One can first refine the progression to fix all local quadratic algebras at the primes of its modulus. The local Davenport–Heilbronn mean for 3-torsion is two. Within each local squareclass the cubic discriminant measure is uniform on the relevant residue orbit, by the determinant-square action of $\mathrm{GL}_2(\mathbf Z_p)$ on binary cubics. The ordinary quadratic density has the same invariance. Summing the refined progressions gives the original one. This is the same finite local calculation previously used for rational Fourier frequencies. Combining it with the square-root estimate proves that the ratio is still one half after fixing $\lfloor\sqrt{27|D|}\rfloor\bmod L$. By Hasse, $|A[3]|=1+2m(D)$. [Local progression argument and references](CubicFourierEnergy.md#why-centering-cancels-the-main-term-near-small-rationals) · [Bhargava and Varma, Corollary 4](https://arxiv.org/pdf/1401.5875)

## Apply the count to the digits

Fix a positive coefficient bound $A_0$ and residue modulus $q$. For each $a\le A_0$ and $s=\lfloor\sqrt{\Delta}\rfloor$ sufficiently large, the possible $b$'s in a reduced triple lie in $(\sqrt{\Delta}-2a,\sqrt{\Delta})$. For each root $b_0\bmod 2a$ of $b^2\equiv\Delta\bmod4a$ this gives one candidate. Primitivity is invariant under replacing $b$ by $b+2a$, and the genus character also stays fixed. When $3\mid a$, then $3\mid b$ and the increment to $(b^2-\Delta)/(4a)$ is divisible by three. Thus the allowed roots and their signs depend on $\Delta$ modulo a fixed integer, for example the least common multiple of $12a^2$ over these $a$. The digit associated to a permissible residue $0\le b_0<2a$ is

$$
 \left\lfloor\frac{s-b_0}{2a}\right\rfloor+
 \left\lfloor\frac{s+b_0}{2a}\right\rfloor .
$$

Every predicate on these signed digits **modulo $q$** is consequently a finite union of joint conditions on $D$ modulo a fixed integer and $s\bmod L$, with $L=2q\operatorname{lcm}(1,\ldots,A_0)$. The preceding theorem applies to every such union of positive density. The upper bound $1/8$ follows because a 3-rank of at least two contributes at least eight nonidentity elements while the mean number of nonidentity elements is one. The lower bound $1/2$ for trivial groups follows by using two in place of eight. The assertions concern finite residues, or any fixed-period function of these digit readings.

## A growing cutoff that gives the wrong residue

Take $D=-n$ with $n$ squarefree and $n\equiv23\bmod24$. Then three splits in the imaginary field and two stays prime in its real mirror. Require $(3n/p)=-1$ for each prime $5\le p\le A_0$. For fixed $A_0\ge27$ this family has density

$$
 c_{A_0}=\frac18\prod_{5\le p\le A_0,\ p\ {\rm prime}}\frac{p}{2(p+1)}
$$

among imaginary fields. In this family the only possible leading coefficients up to $A_0$ are $1,9,27$. Any other prime divisor except three would give a quadratic residue for $\Delta=27n$ at an inert prime. At two use $\Delta\equiv5\bmod8$. At three, $\Delta$ has valuation three. Coefficient three gives an imprimitive form. Coefficient nine needs $3\parallel b$, and coefficient 27 needs $9\mid b$. No fourth power of three is possible because a square cannot have valuation three modulo 81. All six allowed roots have positive genus character. In the order $(a,b_0)$ they are

$$
 (1,1),\ (9,3),\ (9,15),\ (27,9),\ (27,27),\ (27,45).
$$

Call their digit sum $S_0(s)$. Shifting $s$ by 54 adds 72 to the sum. Its residues modulo nine at 54 consecutive starting positions occur six times each. Since $v_3(72)=2$, shifts by 54 fill every lift of those residues equally modulo $3^k$, for every fixed $k\ge1$. Thus the short sum is uniform modulo every fixed power of three, both over the fields in this family and with weight $m(D)$. The true sum is $6h(D)$ and always vanishes modulo three. Its omitted tail is therefore uniform modulo three in the field sample. Centering each of these six digits by subtracting one shifts their sum by six and preserves these uniform residue laws. At fixed cutoff, the apparently order-nine residues 27 and 54 modulo 81 have combined share $2/81$. At least half the fields they select have class number prime to three. This gives at least $c_{A_0}/81$ of all fields as false positives in the lower-limit sense. [Kernel check of the period and residue table](MirrorPeriods.lean) · [Independent enumeration of the six roots](check_mirror_periods.py)

The unweighted failure persists for $A_0=(1/2-\eta)\log X$ on $X<n\le2X$, with $0<\eta<1/2$ fixed. Put $M=24\prod_{5\le p\le A_0}p$, taking primes in the product, and let $a_M\le M$ be the number of permissible residues. Sieve square divisors $r^2$ with $r\le R$ and $(r,M)=1$. In each square-root interval and for each permissible residue, the Chinese remainder theorem gives the count up to an additive error of one. Summing over $O(\sqrt X)$ intervals yields error $O(a_M R\sqrt X)$. The omitted square divisors cost $O(X/R)$. For a fixed period $L$, the total lengths in each square-root residue class differ from $X/L$ by $O_L(\sqrt X)$. By the prime number theorem $M\le X^{1/2-\eta/2}$ eventually. Taking $R=X^{\eta/4}$ gives a power saving relative to the count $c_{A_0}(3/\pi^2)X=X^{1-o(1)}$. Thus a fraction $2/3+o(1)$ of this family, itself $X^{1-o(1)}$ fields, gives a wrong short residue modulo three. This growing-cutoff conclusion uses the unweighted count. The cubic-weighted phase theorem above has fixed local conditions.

At cutoff 27, $D=-41{,}399$ gives truncated residue 27 modulo 81. Its class number is 241 and its 3-primary group is trivial. In the prescribed family through two million, 7 fields pass the short order-nine test and 6 of them have class number prime to three. These are finite checks. To count the true order-nine groups one needs the complete sum modulo 81 at split three and the corresponding complete sums in the other two splitting cases, under both measures. [Reproducible values](check_mirror_periods.py) · [Exact two target limits](MirrorPeriods.md#the-two-limits-still-needed-at-order-nine)

Syxtek (GitHub **Atlascassiel**) with Codex. The proof uses the cubic counts of Davenport, Heilbronn, Bhargava, Shankar and Tsimerman, the local means of Bhargava and Varma, the classical third derivative test, and the genus-character formula of Zagier, Kaneko and Mizuno. The oscillating-sum and sieve arguments are written proofs. [Formal algebra and finite counts](MirrorPeriods.lean) · [Problem Activity and contributors](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
