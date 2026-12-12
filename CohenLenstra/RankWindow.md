# Detecting independent 3-classes in a smaller search

I next [bounded the omitted thresholds and the contribution from fields with many classes killed by three](RankTail.md). This leaves a shorter sum over distinct discriminants to estimate.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For the trivial 3-Sylow question I can shrink the search to $O(X(\log X)^6)$ cubic roots for an entire interval of discriminants.** Test one reduced basis vector per root. Sum a score based on the number of successes at each discriminant. I get total absolute error $O(X/\log X)$ in the excess of 3-torsion over rank one. This includes the error from any high-rank fields on which the score fails. The proof needs no second-moment bound.

The [earlier test](PairRank.md) uses a box with $O(X^{5/2})$ quadruples to obtain a uniform rank conclusion for every sufficiently large field. Here we allow exceptions, and bound their total contribution. We count candidate roots. There is no corresponding time bound here for factoring the moduli or finding their roots. The purpose is to study the distribution of simultaneous witnesses for independent classes. Individual classes can also be studied directly by [norm equations](CriticalTorsionNorms.md).

[The integer count](#the-integer-count) · [Proof of the error bound](#the-classes-that-can-cause-errors) · [Number of candidate roots](#how-many-roots-are-tested) · [Worked example](#examples-and-checks) · [Lean](RankWindow.lean) · [Exact tests](check-rank-window.py) · [Results](RankWindowCheck.json)

This is a written argument for independent review. I use the coordinates of Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17), the [integer reconstruction](UnitLines.md), and [the missing ideal class](PairRank.md#a-stronger-bound-from-the-missing-class). The limiting frequency below is open.

## The integer count

Let $\mathcal D_X$ consist of the negative fundamental discriminants $D=-d$ with $X\le d<2X$. For the error estimate take
$$
 \log X\le R\le X^{1/12},\qquad V=3R^{3/2}X^{1/4},
$$
with $X$ sufficiently large. For example take $R=\lceil\log X\rceil$. The actual test is finite at other positive widths as well.

1. Enumerate $Q=(v,a,b,c)\in\mathbb Z^4$ with $v>0$, $abc\ne0$, $\gcd(v,abc)=1$ and maximum absolute entry at most $V$. Put $m=abc-v^3$, $M=|m|$. Skip $M<2$.
2. For each $l\bmod M$ satisfying $al^3=b\bmod M$, put $k=v/(al)\bmod M$. With $0\le l,k<M$, reduce the basis $(1,l,k),(0,M,0),(0,0,M)$ by the Lenstra–Lenstra–Lovász algorithm (LLL) with parameter $3/4$. Take just the first vector $n=(x,y,z)$. Require
$$
 \|n\|_\infty\le3 R^2\sqrt X,\qquad
 \boxed{\ x^2+y^2+z^2>7 M R\ }.
 \tag{1}
$$
The second inequality excludes three repetitions of the same class.

3. Write $q=(a,b,c)$, and use cyclic indices in the indexed formula. Compute
$$
\begin{aligned}
 Y_i&=(q_i n_jn_k-vn_i^2)/m,\qquad h=xyz,\\
 S&=bcx^3+acy^3+abz^3,\qquad U=c(xy)^3+b(xz)^3+a(yz)^3,\\
 D&=((S-3v^2h)^2-4m(U-3vh^2))/m^4.
\end{aligned}
$$
For $D=-d\in\mathcal D_X$ require $R\sqrt d/2\le Y_i<R\sqrt d$ for all $i$. Add one to $N_D$ for that root, with no factor for signs. All other roots give zero. Start with all counts zero.

4. Put $P_j=(3^j-1)(3^j-3)$ and define
$$
 W_D=\sum_{j\ge1}2\cdot3^j\ \mathbf1_{\{N_D>2R^3P_j\}} .
 \tag{2}
$$
Stop at the first failed comparison. The first three thresholds on $N_D$ are $0,96R^3,1248R^3$. Crossing them in turn gives scores $6,24,78$.

### Result and open limit

Let $T_D=|\mathrm{Cl}(D)[3]|=3^{r_D}$. The 3-rank $r_D$ is the dimension of the subgroup killed by three over $\mathbb F_3$. I obtain
$$
 \boxed{\displaystyle
 \sum_{D\in\mathcal D_X}\big|W_D-\max(T_D-3,0)\big|\ll X/R.}
 \tag{3}
$$
The implied constant is absolute. The estimate holds for any choices among valid reduced bases. Every positive score certifies rank at least two when $R\ge1$ and $\sqrt d>4R$, without an asymptotic cutoff. A zero score can miss such a field. Equation (3) bounds the cost even of those misses. The absolute values also allow restriction to any subset of the fields, with the same additive error.

Since $T_D+2\mathbf1_{\{r_D=0\}}=3+\max(T_D-3,0)$, the [exact finite identity](ThreeTorsionLimit.lean) and (3) give
$$
 2\#\{D\in\mathcal D_X:r_D=0\}
 =3|\mathcal D_X|-\sum_{D\in\mathcal D_X}T_D+\sum_{D\in\mathcal D_X}W_D+O(X/R).
$$
By [Davenport–Heilbronn, stated in Theorem 1(a) here](https://arxiv.org/pdf/1401.5875#page=1), the mean of $T_D$ tends to two. The window contains $3X/\pi^2+o(X)$ fields. Thus for any one allowed choice of $R(X)$, the [exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) at $p=3$ with trivial target is equivalent to
$$
 \boxed{\displaystyle
 \frac{1}{X}\sum_{D\in\mathcal D_X} W_D
 \ \longrightarrow\ \frac{3}{\pi^2}
   \left(2\prod_{i\ge1}(1-3^{-i})-1\right).}
 \tag{4}
$$
The corresponding target per field is $0.120252\ldots$. This uses the [conversion between windows and cumulative counts](UnitLines.md#the-comparison) only for the bounded trivial-group indicator. A count of all successes without grouping equal discriminants cannot evaluate (4). The missing step is to estimate how many distinct discriminants cross each threshold.

## The classes that can cause errors

Write $a(C)$ for the least norm of a nonzero integral ideal in a class $C$. Fix an absolute constant $H$ to be chosen sufficiently large. Call a nonidentity class killed by three **short** if $a(C)<H\sqrt d/R$. Count the class and its inverse separately. Write $K_D$ for this number of short classes. First I show
$$
 \sum_{D\in\mathcal D_X} K_D\ll H X/R.
 \tag{5}
$$

A least-norm ideal is primitive, meaning it has no rational integer divisor greater than one. Its cube has a generator $(w+q\sqrt D)/2$ with $q>0$, since a rational cube generator would make the original class equal to its inverse. Then
$$
 w^2+dq^2=4a^3,\qquad a=a(C).
$$
Given $a,q,w$ we recover $D$ and at most one ideal by unique factorization of ideals. Take $A\le a<2A$ with $A\ll H\sqrt X/R$. Then $q\ll A^{3/2}/\sqrt X$. The allowed $w$ lie in at most two intervals of length $O(q^2 X/A^{3/2})$ adjacent to $\pm2a^{3/2}$. Indeed $2a^{3/2}-|w|=dq^2/(2a^{3/2}+|w|)$.

For each odd prime $p^e\parallel q$ with $p\nmid a$, there are $1+(\frac ap)$ roots of $w^2=4a^3\bmod p^{2e}$ by the simple-root lift. If $p\mid a$ and $p\mid q$, the [primitive ideal condition](RankTwoReconstruction.md#reconstruct-the-primitive-ideals) forces ramification and $p\parallel a$. Then $p^2\mid w$ because $p^3$ divides $w^2$. Also $e=1$ since otherwise $w^2$ would have valuation three. Thus the same upper bound holds, with one allowed residue. At 2 there are at most eight residues modulo $2^{2e}$. For odd $a$, dividing by four gives an odd square congruence modulo $2^{2e-2}$ with at most four roots and two lifts for $w/2$ (the case $e=1$ is immediate). For even $a$ and even $q$ we have $2\parallel a$, so $2e\ge6$ is impossible since $4a^3$ has valuation five. For $e=1,2$ the bound follows directly.

Consequently the number of admissible residue classes modulo $q^2$ is at most
$$
 8\prod_{\substack{p\mid q\\p>2}}\left(1+\left(\frac ap\right)\right).
$$
The product has mean one over a period equal to the odd radical of $q$, by the Chinese remainder theorem. The period is at most $q\ll A$ for large $X$. Thus for each $q$ summing this bound over $a$ costs $O(A)$. Each residue supplies $O(1+X/A^{3/2})=O(X/A^{3/2})$ integers in the two intervals. Summing over $q$ gives $O(A\sqrt X)$ classes. Summing the dyadic blocks proves (5).

## Why a positive score forces independence

The [generation](UnitLines.md#why-the-residue-generates) and [reconstruction](UnitLines.md#why-the-ideal-tests-follow) proofs apply for $M\ge2$. Every successful vector is primitive, generates its residue line and gives ideals $I_1,I_2,I_3$ of norms $Y_i$. Their classes $C_i$ are killed by three with product one. None is principal, since $1<Y_i<d/4$ when $R\ge1$ and $\sqrt d>4R$. Either all three classes agree, or the first two are independent.

Use the [complex linear combination](OneVector.md#why-one-vector-suffices) $A(e)=\sum e_iL_i$ for real $e$, with $|L_i|^2=Y_jY_k$ and $L_j\overline L_k=\gamma_i$. Here $\gamma_i=\beta\overline{\alpha_i}/Y_i$, where $\alpha_i$ generates $I_i^3$ and $\beta$ generates $I_1I_2I_3$. The coefficient of $\sqrt D/2$ in $\gamma_i$ is $n_i$. The kernel of $A$ is the real line through $n$, and the three signed minors of its two-row real matrix are $-n_i\sqrt d/2$.

Put $J_i=I_j\overline I_k$. All have class $C_4=C_2/C_3$. In fact we have the lattice equality
$$
 A(\mathbb Z^3)/L_1=J_1^{-1}
 \tag{6}
$$
in the complex embedding. For inclusion, $L_i/L_1$ generates $J_i/J_1$ by [the ideal calculation](PairRank.md#a-stronger-bound-from-the-missing-class). For equality, the image is a lattice by this inclusion and has rank two. The areas of the parallelograms of every two generating columns are the absolute minors. Their greatest common factor is the image covolume. Indeed in a basis of the image the three columns generate $\mathbb Z^2$, so their integer minors have gcd one by expressing the basis vectors as integer combinations. As $\gcd(n_1,n_2,n_3)=1$, the covolume before division is $\sqrt d/2$. After division it is $\sqrt d/(2Y_2Y_3)$, exactly the covolume of $J_1^{-1}$.

It follows that the smallest positive value of $|A(e)|^2$ on integer $e$ is $a(C_4)$. Multiplication of $J_1$ by $A(e)/L_1$ gives every integral ideal of that class, of norm $|A(e)|^2$.

Suppose now that all three classes agree. Then $C_4$ is trivial and there exists $e\in\mathbb Z^3$ with $|A(e)|=1$. Let $\Pi$ be orthogonal projection onto $n^\perp$ and $N=\|n\|_2^2$. The product of the two positive singular values of $A$ is $\sqrt{dN}/2$ by the sum of squared minors. The larger singular value is at most $\sqrt{\sum_i|L_i|^2}\le\sqrt3 R\sqrt d$. Therefore
$$
 N\|\Pi e\|_2^2\le12R^2 .
$$

The LLL basis starts with $n$. Its three squared Gram–Schmidt lengths are $N,a_2,a_3$ with $N\le2a_2$ and $a_2\le2a_3$. Every nonzero projected lattice vector has squared length at least $N/4$. To see this take the last nonzero basis coefficient after the first. The component along that orthogonal direction has length at least the corresponding Gram–Schmidt length. Apply this to $M\Pi e\ne0$ because $M e$ belongs to the lattice. Thus
$$
 N\le4M^2\|\Pi e\|_2^2,\qquad N^2\le48M^2R^2.
$$
This contradicts (1). In particular the cut is a certificate of independence even when the size estimates below are ineffective.

## Counting witnesses from one triple of classes

Fix an ordered independent pair $C_1,C_2$. Set $C_3=(C_1C_2)^{-1}$ and $C_4=C_2/C_3$. All four are nonidentity classes on distinct lines. For each of the first three classes choose a primitive ideal $I_i$ in the norm interval. Take compatible generators with positive $v$, giving four sign choices of the $\alpha_i$. Use the [forward formulas](OneVector.md#how-the-count-records-ideal-classes), including
$$
 n_i=(v w_i-u q_i)/(2Y_i),\qquad
 \alpha_i=(w_i+q_i\sqrt D)/2,\qquad \beta=(u+v\sqrt D)/2.
$$
The norm bounds imply the size bounds on $Q$ and $n$. Impose
$$
 \gcd(v,abc)=1,\qquad \gcd(n_1,n_2,n_3)=1.
 \tag{7}
$$
For $M\ge2$ the congruences then give a unique root $l$ and the specified lattice equals $\mathbb Z n+M\mathbb Z^3$.

For this ordered class triple let $b_C$ be half the number of signed generator choices, summed over its ideal choices, that actually enter the test and are recovered up to sign. Each successful root reconstructs both sign choices of its vector, with the same $Q,l$. The signed data determine the root. Consequently $N_D=\sum_C b_C$, with one summand per ordered independent pair. Half weights allow the two signs to lie in different class triples.

The estimates needed below are
$$
 \begin{aligned}
 0\le b_C&\le1024 R^3 &&\text{always},\\
 \tfrac3{10}R^3\le b_C&\le\tfrac95 R^3
 &&\text{if none of }C_1,C_2,C_3,C_4\text{ is short}.
 \end{aligned}
 \tag{8}
$$

### Primitive rays at the smaller scale

For one class use [the inverse ideal rescaled to covolume one](OneVector.md#counting-representatives-in-one-class). Primitive rays modulo sign in $R\le|z|^2<2R$ correspond to its primitive ideals in our interval. Their angular separation modulo $\pi$ is at least $1/(2R)$ by the determinant bound. Thus there are at most $1+2\pi R<8R$ choices. Including four generator signs and dividing by two gives the first bound in (8).

Write $\lambda$ for the shortest nonzero length of the area-one lattice and $t=\lambda\sqrt R$. If the class is not short then $t\ge\sqrt{2H}$. For any squarefree $s$ fix one projective input direction at each prime dividing $s$, as in [the local description](UnitLines.md#what-the-residue-rule-sees). In any angular interval of length $l$ modulo $\pi$ the number of primitive rays with these directions is
$$
 \frac{3R}{\pi}\frac{l}{\pi}\prod_{p\mid s}\frac1{p+1}
       +O\left(R\frac{\log(2+t)}t\right).
 \tag{9}
$$
Independently it is $O(1+R/s)$ by angular separation, since the determinant of two such rays is divisible by $s$.

The key to (9) is the logarithm of $2+t$. Here is the detail. Use a reduced basis starting with a shortest vector, so the parallel rows are spaced by $1/\lambda$. Omit the central row. Its only primitive ray has length $\lambda\ll1$ and lies outside our annulus for large $R$. In Möbius inversion an element divisible by $k$ off that central row requires $k\le\sqrt2 t$. After division the sublattice of direction constraints allowing zero has index $s/(s,k)$. At linear scale $\sqrt R/k$, its count differs from area divided by index by $O(1+\sqrt R/(k\lambda))$ by [the uniform cell and row estimate](UnitLines.md#counting-the-representatives). Deleting the central row costs at most the same. The total error is $O(t+(R/t)\log(2+t))$ and the area tail costs $O(R/t)$. Since $\lambda\ll1$ we have $t\ll R/t$. The main density factor is $\zeta(2)^{-1}\prod_{p\mid s}(p+1)^{-1}$ as before. This proves (9).

### Enforcing the two gcd conditions

For any prescribed small constant $\epsilon>0$ we can make the count of triples satisfying (7), divided by $R^3$, differ by at most $\epsilon$ from
$$
 (3/\pi)^3\prod_p \left(1-\frac{b_p(C)}{(p+1)^3}\right).
 \tag{10}
$$
Here $b_p(C)$ is the exact number of failing direction triples for these classes in [equation (7) of the previous count](PairRank.md#exact-local-exclusions). In particular $b_p(C)<12p$. Constants are chosen in order, first a fixed prime cutoff $P$, then $H$, then a lower bound on $X$.

At primes through $P$ use the Chinese remainder theorem and (9) three times. For fixed $P$ the number of possible direction choices is bounded. The relative scale of the total error is $O_P(\log(2+\sqrt H)/\sqrt H)$. For $P<p\le R$ the second bound after (9) gives loss $O(R^3/p^2)$ per prime, hence $O(R^3/P)$ in total. The product tail costs $O(1/P)$.

For $p>R$ use the [large-prime argument](UnitLines.md#remove-the-remaining-exceptions), keeping the new dependence on $X$. A single direction contains $O(1)$ ideals. Any fixed nonzero integer bounded by a fixed power of $X$ has $O(\log X/\log R)$ such prime divisors.

* With at least two nonunits, fix the first such ideal. The prime divides its norm. The second nonunit has at most two directions. One nonunit alone cannot fail.
* For three units and $p\mid v,q_i$, fix the first relevant ideal and use its nonzero $q_i$ to list the primes. Fix a second ideal. The scalar condition for $\beta$ forces the last direction.
* For three units and $p\mid n_1,n_2,n_3$, fix the first two ideals. The prime divides $(q_1 w_2-q_2 w_1)/2$. This integer cannot vanish because the classes are distinct. Vanishing would make the ratio of the cube generators rational and force equality of the primitive ideals, by comparison of prime ideal exponents. The direction of $\beta$ must equal that of $\alpha_1$, so the last direction is forced.

These integers have polynomial size in $X$. The total loss is $O(R^2\log X/\log R)=o(R^3)$ throughout the stated range. This proves the approximation (10). The argument works with the compatible generators before discarding zero coordinates, since the projective exclusions include scalar zero.

### Ensuring recovery from the first vector

For the lower bound discard small determinants and small $\|n\|_2$ in advance. With the [rotated angles](OneVector.md#removing-small-determinants-without-a-weight) $\theta_i$ of the three ideal elements, put $S_0=\theta_1+\theta_2+\theta_3$ and $P_0=Y_1Y_2Y_3$. Then
$$
 M=\frac{8P_0^{3/2}}{d^{3/2}}
 \left|\prod_i\sin(3\theta_i)-\sin^3 S_0\right|,\qquad
 |n_1|=2\sqrt{P_0Y_1/d}\,|\sin(S_0-3\theta_1)|.
$$
Require both absolute trigonometric factors to exceed a small fixed $\delta>0$, and omit $v=0$ and all $n_i=0$. For fixed other angles the discarded first angles lie in a bounded number of intervals of total length $O(\delta^{1/3})$ by [the sublevel estimate](OneVector.md#removing-small-determinants-without-a-weight). The sine condition alone costs $O(\delta)$ and the zeros give boundedly many points. By (9) and the $8R$ bound, the discarded mass divided by $R^3$ is arbitrarily small for small enough $\delta$ and then large enough $H$.

We now have
$$
 M\asymp_\delta R^{9/2}d^{3/4},\qquad
 \|n\|_2^2\gg_\delta R^4 d.
$$
Thus $M\ge2$ and the long-vector cut (1) holds for large $X$, since $R^{3/2}/d^{1/4}\le X^{-1/8}$. Let $b$ be the first LLL vector. By [the squared length estimate](PairRank.md#when-the-first-vector-suffices), $\|b\|_2\le2\|n\|_2$. If $b$ is not $\pm n$ it is not parallel to $n$, because both are primitive in the lattice. Write $b=j n+M e$. By (6) we obtain
$$
 |A(b)|\ge M\sqrt{a(C_4)}
  \gg_\delta \sqrt H\,R^4 d,\qquad
 |A(b)|\le\sqrt3 R\sqrt d\,\|b\|_2\ll R^3 d.
$$
Since $R$ tends to infinity, the two bounds on $|A(b)|$ are incompatible. Thus the first vector recovers every retained input. This is where the fourth class permits the smaller box.

Including the factor $4/2$ from the generators and signs, (10) has leading coefficient $(54/\pi^3)\prod_p(1-b_p(C)/(p+1)^3)$. The [rational product bounds](PairRank.md#from-local-bounds-to-the-global-count) place this between $0.343381$ and $0.753666$, uniformly. All the normalized losses above can be made less than $0.04$ combined. For the upper bound even omitting (7) gives $54/\pi^3+o_H(1)$ by (9), where the error tends to zero as $H$ grows. This proves (8).

## Charging the errors to short classes

Write $T=T_D=3^r$ and $K=K_D$. There are $P_r=(T-1)(T-3)$ ordered independent pairs, with zero pairs in ranks zero and one. In either of those ranks $N_D=W_D=0$. In higher rank each of the four classes is uniformly distributed among the $T-1$ nonzero elements as the ordered independent pair varies. Indeed invertible linear maps on the group killed by three act transitively on nonzero vectors and commute with all four labels.

Suppose first $100000K\le T-1$. At most $4K P_r/(T-1)\le P_r/25000$ pairs involve a short class. Using (8) separately on the two parts gives
$$
 P_r/4\le N_D/R^3\le 2P_r.
$$
For $j\ge1$ we have $P_{j+1}-9P_j=24(3^j-1)>0$. Thus the comparisons in (2) hold exactly for $1\le j<r$, including the step from zero to $P_2=48$. The score is $\max(T-3,0)$.

For every field, even with no restriction on $K$, (8) gives $N_D/R^3\le1024P_r\le2P_{r+3}$. Hence $0\le W_D\le27T$. On the exceptional fields $100000K>T-1$ we have $T\le200000K$ whenever $T>1$. Consequently
$$
 |W_D-\max(T-3,0)|\le5400000K_D.
$$
The numerical constant is deliberately loose. Sum over fields and apply (5) with the fixed absolute choice of $H$. This proves (3). Counting only the exceptional discriminants without their $K_D$ would not justify the weighted estimate.

## How many roots are tested

For the entire box of side $O(V)$, I obtain $O(V^4)$ pairs $(Q,l)$ before the lattice test. This is $O(XR^6)$. The following elementary sieve controls the mean multiplicity of cubic roots. It uses $|m|\le2V^3\le V^4$ for $V\ge2$. Throughout this count restrict to $m\ne0$ when bounding the number of its prime factors.

For $p\ne3$ let $E_p$ be the event $p\mid m,\ p\nmid v$. On this event $a,b,c$ are units. Let $\rho_p$ be the number of roots of $al^3=b\bmod p$. It is at most three and simple roots lift uniquely to every power. At 3 charge a factor of at most three for the whole prime power. Indeed the ratio of any two roots is a cube root of unity, and for $t\equiv1\bmod3$ the factor $t^2+t+1$ has 3-adic valuation one. Thus for exponent $e\ge2$ every such ratio is $1\bmod3^{e-1}$. At exponent one there is only one root of unity.

On the full space of quadruples modulo $p$, both $\mathbf1_{E_p}$ and $\mathbf1_{E_p}\rho_p$ have mean
$$
 g(p)=(p-1)^3/p^4.
$$
Indeed choose $v,a,b$ freely among the units and force $c$. For fixed $a$, summing the number of roots over unit $b$ gives $p-1$. This equality of means prevents the extra factor one would get by charging three for every small prime. Extend $g$ multiplicatively on squarefree integers prime to 3. In this section all prime sets omit 3.

### A finite sieve bound

Fix squarefree $s\le V^{1/4}$ with $3\nmid s$ and $1\le y\le V^{1/64}$. Impose $E_p$ with weight $\rho_p$ at all $p\mid s$ and forbid $E_p$ at all $p\le y$ outside $s$. The total weight in the box is
$$
 \ll V^4 g(s)\prod_{\substack{p\le y\\p\nmid s}}(1-g(p)).
 \tag{11}
$$
For an upper bound we may now use the full integer box $[-V,V]^4$ in these periodic conditions.

Split the forbidden primes into blocks $y^{1/2^{j+1}}<p\le y^{1/2^j}$ for $j\ge0$. Let $n_j$ count the events that occur in a block. Majorize the indicator of no event in it by
$$
 B_j=\sum_{k=0}^{2(j+1)}(-1)^k\binom{n_j}{k}.
$$
At $n_j=0$ this is one. Otherwise it is $\binom{n_j-1}{2(j+1)}\ge0$ by Pascal's rule. Multiply these nonnegative upper bounds. Each expanded term uses a squarefree product $l$ of forbidden primes, once, with
$$
 l\le y^{\sum_{j\ge0}2(j+1)/2^j}=y^8.
$$
Its unsigned periodic weight has mean $g(s)g(l)$ by the Chinese remainder theorem. Averaging over the box instead of complete periods costs $O((sl/V)g(s)g(l))$, by counting each residue class in each of four coordinates and using nonnegativity. Since $l g(l)\le1$, the total error after normalizing by box size is $O(g(s)s y^8/V)$. This is absorbed in (11), since the product there is at least $1/\lfloor y\rfloor$ by comparison with all integers from 2 through $\lfloor y\rfloor$.

For the main terms treat primes as independent events of probabilities $g(p)$, exactly the complete-period calculation. In each block the sum of their probabilities is bounded by an absolute constant $C$. Indeed $\sum_{p\le u}(\log p)/p\le2\log u$ follows by comparing $\sum_{p\le u}\lfloor u/p\rfloor\log p$ with $\log(\lfloor u\rfloor!)$. Therefore $\sum_{\sqrt u<p\le u}1/p\le4$. The block avoidance probability is bounded below by $e^{-2C}$. With $k=2j+2$, the excess of the expected majorant over that probability is at most $C^{k+1}/(k+1)!$, since $\binom{n_j-1}{k}\le\binom{n_j}{k+1}$ for $n_j\ge1$. The relative errors are summable in $j$, so the product of the expected majorants is at most a constant times the full avoidance probability. This proves (11).

### Large multiplicities

Set $y_j=V^{1/(64\cdot2^j)}$. For a permitted $Q$ every prime dividing $M$, except 3, satisfies $E_p$.

If the product $s$ of such primes through $y_0$ is at most $V^{1/4}$, there are at most 256 remaining distinct primes larger than $y_0$. Charge a constant for their roots. Apply (11) with $y=y_0$. Summing $g(s)\prod_{p\le y_0,p\nmid s}(1-g(p))$ over all subsets of those primes gives one. This case contributes $O(V^4)$.

Otherwise multiply the distinct prime factors through $y_0$ in increasing order until the product would first exceed $V^{1/4}$. Call the crossing prime $p_*$ and let $s$ be the product just before it. Choose $j$ so that $y_{j+1}<p_*\le y_j$. Then
$$
 V^{15/64}<s\le V^{1/4},\qquad p\mid s\ \Longrightarrow\ p\le y_j .
$$
There are at most $512\cdot 2^j$ distinct prime factors from $p_*$ onward. Charge at most $3^{512\cdot2^j}$ for their roots. Apply (11) to $s$ with $y=y_{j+1}$. No sum over the value of $p_*$ is necessary, since every such quadruple is covered at its $s,j$.

Let $Y=y_j$ and $\theta=64/\log Y$. In the sum of the resulting upper bounds insert the majorant $s^\theta V^{-15\theta/64}$ for the condition $s>V^{15/64}$. The first factor gives the product
$$
 \prod_{p\le\sqrt Y}(1+g(p)(p^\theta-1))
 \prod_{\sqrt Y<p\le Y}(1+g(p)p^\theta)
 \ll 1.
$$
Indeed $p^\theta\le e^{64}$ and $p^\theta-1\le e^{64}\theta\log p$. The two prime sums just bounded apply. These constants are absolute but large. The second factor is $\exp(-960\cdot2^j)$, which beats $3^{512\cdot2^j}$. Summing over $j$ proves the asserted $O(V^4)$ bound. All periodic counts here were for upper bounds. We have not replaced the successes of the discriminant and lattice tests by independent events.

## Examples and checks

Run `python -I -B check-rank-window.py` in this directory with the adjacent scripts. The [report](RankWindowCheck.json) uses exact integer arithmetic. These finite samples deliberately include widths below the theorem's range.

**One success.** At $X=2048$, $R=2$ take
$$
 Q=(4,-13,-19,33),\quad M=8087,\quad l=3401,\quad k=7158.
$$
The first vector is $(-157,-215,287)$. Its squared length is $153243>7MR=113218$. It gives $Y=(87,83,97)$ and $D=-3299$. This field has eight successful roots, so the score is 6.

**One miss.** At $X=8192$, $D=-11651$ has rank two. At $R=2$ there are no successful roots. At $R=3$ there are 32 and the score becomes 6. In particular this test cannot assign rank zero from a zero score. Rank one also always gives zero.

| $X$ | $R$ | Fields | Rank two | Detected rank two | True excess | Score |
|---:|---:|---:|---:|---:|---:|---:|
| 2,048 | 2 | 620 | 3 | 3 | 18 | 18 |
| 4,096 | 2 | 1,244 | 2 | 2 | 12 | 12 |
| 8,192 | 2 | 2,490 | 7 | 6 | 42 | 36 |
| 16,384 | 2 | 4,984 | 40 | 32 | 240 | 192 |
| Total | | 9,338 | 52 | 43 | 312 | 258 |

For the four full intervals the program enumerates the classes, then all primitive ideals in the annulus, all ordered triples and all compatible generator signs. Reconstruction means that every successful root appears this way. The program checks the two opposite vectors for each recovered root and counts it once. No permutation symmetry is assumed of the LLL algorithm. There were no higher ranks in these windows. At $D=-3321607,-3640387$ and $R=2$ the counts were 2,936 and 3,216 respectively. Each gave 24, the rank-three score.

A second search starts from the integers alone. At $X=2048,R=2$ it takes $v=4$, $1\le|a|,|b|\le20$, $1\le |c|\le40$, subject to the coprimality and modulus conditions. It tests every residue for all 15,932 quadruples. Among 32,031,548 residues, 18,444 were cubic roots. All four successes agreed exactly with the list from ideals in that box. The two searches share the integer LLL implementation and the calculation of $D$. The program also checks the local norm bounds, the equal local means in the sieve and the score thresholds.

[Twelve Lean results](RankWindow.lean) check the threshold logic, bounds on the mixture of good and exceptional triples, the field and total error deductions from their hypotheses, and the last numerical step in excluding equal classes. They use Lean 4.33.1 at formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The ideal geometry, counts of representatives, arithmetic sieves and limit argument are written proofs. Even an evaluation of (4) would only settle the trivial target at 3, leaving the remaining groups and odd primes to study.
