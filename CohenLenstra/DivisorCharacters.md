# A divisor sum with a missing constant term

I next [bounded the effect of changing the factorization and obtained a comparison using only distant translates](ShiftedCounts.md#the-reconstruction).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For odd determinant and three odd frequencies, only characters of full conductor at 2 can contribute.** A character is a multiplicative function on the invertible residue classes. Here full conductor at 2 means that even the last binary digit of a residue can change the character. In particular the constant character drops out. This cancellation applies to the coefficients in a divisor sum. The divisors themselves can be very unevenly distributed.

I also get a formula for **all** parity cases. Six fixed integers determine one integer to factor. A product over its prime factors generates the divisors with the correct line multiplicities. A [bound for exact zeros](#a-fixed-exclusion-for-exact-zeros) permits a fixed number of exceptions in the real weight as the discriminant grows.

[Lean](DivisorCharacters.lean) checks eight finite or algebraic results. The estimates below are written arguments for review. I use [the smooth count](HesseFrequencies.md#a-smooth-version-of-the-plane-count) based on [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The weighted average, the proposed second moment 6 at 3 and the [full odd-prime conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) all remain open.

## The divisor and the two recovered integers

Use the notation of [the frequency formula (7)](HesseFrequencies.md#frequency-formula-including-the-markings). Put $X=B^4$, $N=B^2$, $q=(v,a,b,c)$ and $w=(x,y,z)$. Write
$$
M=ab,\quad m=Mc-v^3=sr,\quad G=a x^3+b y^3+c z^3-3vxyz=jr .
$$
Here $v>0$, $abc\ne0$, $s$ is a signed product of powers of primes up to $H$ with exponents at most $H$, and $r>0$ is squarefree with all primes above $H\ge5$. Require $(r,v)=1$. It follows from $m=sr$ that $(r,abc)=1$.

Fix $s$ and $(v,a,b,x,y,z)$. Set
$$
F=M(a x^3+b y^3-3vxyz)+v^3z^3.
$$
This letter denotes the integer to factor, separate from the discriminant polynomial in the marking test. We have
$$
\boxed{r(Mj-sz^3)=F,\qquad
c=\frac{sr+v^3}{M},\qquad
j=\frac{F/r+sz^3}{M}.}
\tag{1}
$$

Suppose $F\ne0$. Take **positive squarefree divisors** $r$ of $|F|$ using only primes $p>H$ with $p\nmid vM$. Test integrality of $c$. Integrality of $j$ is then automatic even when $s$ and $M$ share a factor. Indeed $MG=r(F/r+sz^3)$, and $(M,r)=1$ implies $r\mid G$. This proves the converse as well. The signs of $s,M,F$ are retained. See [divisor_identity and reconstruct](DivisorCharacters.lean).

Here is why the nonzero condition is legitimate in the application. Use $0<\|w\|_\infty\le B^{1+1/1000}$ and keep just the primary cut $\operatorname{rad}(|ab|)>B^{15/8}$ among the three pair cuts. The radical is the product of distinct primes. Apply this before Poisson summation using [the sparse-set bound](HeckeDirections.md#why-the-actual-count-still-works) and [the pair estimate](HesseFrequencies.md#a-smooth-version-of-the-plane-count). After dropping $j=0$ as justified below, $F=0$ would give $Mj=sz^3\ne0$. Then $\operatorname{rad}(|ab|)\mid sz$, impossible for large $B$ at fixed $H$. With no cuts the example $q=(1,1,1,92)$, $w=(91,91,91)$ has $F=0$ and $G=91^4$. Factoring zero would lose this case.

## A local product independent of the recovered coefficient

For any permitted prime $p\mid F$ use residues modulo $p$ and set
$$
A=a x^2-vyz,\qquad D=b y^2-vxz.
$$
Define
$$
\lambda(p)=
\begin{cases}
1 & (A,D)\ne(0,0),\\
\#\{l\bmod p:a l^3=b\} & w=0\bmod p,\\
2 & (A,D)=(0,0),\ w\ne0\bmod p,\ p\equiv1\bmod3,\\
0 & \text{otherwise}.
\end{cases}
\tag{2}
$$
Take products on squarefree integers, with value one at 1. For each divisor retained in (1) this gives the exact number of line patterns perpendicular to $w$.

Indeed $G=0\bmod p$ and $A=D=0$ imply $z(cz^2-vxy)=0$ by [last_component](DivisorCharacters.lean). If $z=0$, the units $a,b$ force $x=y=0$. Thus the two tests detect precisely the vanishing of all three gradient components. Apply [the line calculation](QuarticPolar.md#exact-multiplicity-using-one-binary-norm). The second and third rows of (2) handle the origin and the other crossings. None of these tests needs $c,j$ or any other prime of the divisor.

## The character expansion

Use $K=4K_o$ for $s$ odd and the original $K=2^{4H+4}K_o$ for $s$ even, with $K_o=\prod_{2<p\le H}p^{4H+4}$ over primes. For odd determinant the [period-four test](DyadicMarks.md#the-odd-determinant-table) justifies taking the shorter period **before** applying Poisson. Both the frequency argument and the transform use this choice.

Let $L_0=|M|K$ and let $U$ be the multiplicative group of units modulo $L_0$. For $t\in U$ define $J(t)=0$ if $M\nmid st+v^3$. Otherwise let $c_t=(st+v^3)/M$ and set
$$
J(t)=\mathcal P_{(v,a,b,c_t),t}(w).
$$
This is the small-prime Fourier factor of [formula (7)](HesseFrequencies.md#frequency-formula-including-the-markings). Only residues matter here. Changing a representative of $t$ changes $c_t$ by a multiple of $K$, and the valuations of $st$ at the small primes are fixed. The inverse of $t$ in the transform can also be removed by [scalar invariance](DyadicMarks.md#the-frequency-identity).

Define $\widehat J(\chi)=|U|^{-1}\sum_{t\in U} J(t)\overline{\chi(t)}$ for each character of $U$. Orthogonality gives $J(t)=\sum_\chi\widehat J(\chi)\chi(t)$. Moreover
$$
\sum_\chi|\widehat J(\chi)|\le\#\operatorname{supp} J\le K\gcd(s,M).
\tag{3}
$$
Indeed the transform of a zero-one mark has absolute value at most one. There are at most $\gcd(s,M)$ solutions for $t$ modulo $|M|$, each with at most $K$ lifts. This bound stays fixed as the coefficients grow at fixed $H$.

Let $\mathcal S$ be the set of allowed primes dividing $F$ from (1). Write $d\mid\mathcal S$ for a product over any subset, including the empty subset. For real $\tau$ the identity
$$
\sum_{d\mid\mathcal S}\lambda(d)\chi(d)d^{i\tau}
=\prod_{p\in\mathcal S}(1+\lambda(p)\chi(p)p^{i\tau})
\tag{4}
$$
is [weighted_expansion](DivisorCharacters.lean) with the real phase included in the character factor. This is a finite product. It does not yet select the size of the divisor.

## The missing constant term

Take $s$ odd and $x,y,z$ odd. Put $\gamma=1+L_0/2\bmod L_0$, a unit of order two. Then
$$
\boxed{J(\gamma t)=-J(t),\qquad
\widehat J(\chi)=0\ \text{unless}\ \chi(\gamma)=-1.}
\tag{5}
$$
If all the weights are zero there is nothing to prove. Otherwise exactly one of $a,b,c_t$ is odd by [the sign rule](QuarticPolar.md#the-parity-sign-with-the-quotient-retained), so $M$ is even. For integral $c_t$ the sign rule may be used even **before** requiring $t\mid F$. Its local expression is
$$
16 P_2^\vee(w)=-(-1)^{G/2}.
$$
In fact $G$ is even, and the proof by residues modulo four uses the quotient only to replace $G$ by $j$ when $G=jr$ with $r$ odd.

To multiply by $\gamma$, take the representative $t'=t(1+2MK_o)$. The condition $M\mid st+v^3$ is unchanged. The coefficient becomes $c_{t'}=c_t+2sK_ot$ by [top_digit](DivisorCharacters.lean). This preserves the odd part of the mark and every coefficient parity. It adds $2sK_otz^3\equiv2\bmod4$ to $G$ by [cubic_shift](DivisorCharacters.lean). Thus the sign reverses on the support and the zeros stay zero. Pairing under the permutation proves (5), as in [lower_vanish](DivisorCharacters.lean). Since $\gamma^2=1$, its character values can only be $1$ and $-1$.

The reduction from units modulo $L_0$ to units modulo $L_0/2$ has kernel $\{1,\gamma\}$. Consequently every remaining character needs the full power $2^{2+\nu_2(M)}$ in its conductor. Here the conductor means the smallest divisor of $L_0$ through which the character factors. This conclusion concerns only the power of 2. The odd part can drop.

**An exact comparison.** Fix $(v,a,b,x,y,z)=(3,-3,-2,-3,1,1)$ and $s=-3$. Then $M=6$ and $F=663=3\cdot13\cdot17$. Both rows below pass the divisibility and line tests.

| $r$ | $c$ | $j$ | $\lambda(r)$ | $16P_2^\vee(w)$ |
|---:|---:|---:|---:|---:|
| 13 | −2 | 8 | 1 | −1 |
| 17 | −4 | 6 | 1 | +1 |

At the power of two in $L_0$ these divisors differ by the last digit. Their odd residues, sizes and real weights need not agree. With $(v,a,b,x,y,z)=(1,-4,-4,-3,-1,1)$ and $s=-1$, we have $F=1649=17\cdot97$. For $0<|c|\le8$ the divisor $r=17$ has $c=-1,j=6$ and sign $+1$. The other divisor $r=97$ has $c=-6,j=1$ and local weight zero. Even unweighted pairing within one group can fail.

## A fixed exclusion for exact zeros

Here is a bound that keeps the number of exceptional real arguments in the divisor sum bounded independently of $B$. For fixed $L,u,\delta,H,\psi$ let $Y$ be a sufficiently large constant with $Y>L$. In the original primary count use the exclusion
$$
G_q(w_0)\ne0\qquad(0<\|w_0\|_\infty\le Y)
\tag{6}
$$
in place of the growing exclusion $2B^{7/16}$. At fixed $Y$ the cost in [the plane comparison](HeckeDirections.md#why-the-actual-count-still-works) is covered by the same errors. Indeed (6) excludes the repeated classes with a zero of norm at most $L$. The excluded primary set is smaller than before for large $B$. The genuine large-norm planes have bounded counts by packing, and the earlier bounds for the other contributions still apply. The primary continuous mean is unchanged in the limit by the same sparse-set estimate.

**Claim.** After (6), the total of the absolute values of the normalized terms with $0<\|w\|_\infty\le B^{1+1/1000}$ and $G_q(w)=0$ is at most
$$
O_{L,u,\delta,H,\psi}(1/Y)+o(1).
\tag{7}
$$
The constant in the first term does not depend on $Y$. We may therefore let $Y$ tend to infinity after $B$ and before the other cutoffs.

Write $w=h w_0$ with $h>0$ and $w_0$ primitive, meaning that its entries have greatest common divisor one. Take dyadic ranges $T\le\|w_0\|_\infty<2T$. For $\|w_0\|_\infty>2B^{7/16}$ the [earlier estimate](HesseFrequencies.md#an-estimate-for-exact-zeros) applies. In its proof the only use of regularity is the lower bound on this particular primitive height, and the zero-coordinate exclusion there uses the same bound. It gives a power saving including the factor $B^{o(1)}$ for multiplicity.

For smaller heights, at any $p\mid r$ the primitive zero is on exactly one perpendicular plane. To see this, use the [crossing criterion](HesseFrequencies.md#recognize-a-crossing-from-the-three-shifted-integers) with $j=0$. A crossing would force all entries of $w_0$ to be zero modulo $p$, contrary to primitivity. The nonzero gradient then determines the unique line. At primes dividing $h$ all allowed lines count. Thus the multiplier on the ray is exactly
$$
\prod_{p\mid(h,r)} |A_p|
=\sum_{k\mid(h,r)}\prod_{p\mid k}(|A_p|-1),
$$
where $A_p$ is the set of allowed lines before testing perpendicularity. Each $|A_p|$ is between one and three on these rays. By smooth decay, the absolute weights before this multiplier and the normalization $B^{-4}$ are $\ll(1+hT/B)^{-2}$. Summing over positive multiples of each $k$ by integral comparison bounds the contribution per primitive zero and primary tuple by
$$
\ll \frac{B}{T}\sum_{k\mid r}\frac{2^{\omega(k)}}k
\tag{8}
$$
before normalization. Here $\omega$ counts distinct prime factors.

For $B^{1/12}<T\ll B^{7/16}$ the divisor sum in (8) is $B^{o(1)}$. At a fixed primitive zero the primary coefficients lie in a rank-three lattice with primitive normal $(-3xyz,x^3,y^3,z^3)$ in the coordinates of $w_0$. If the solutions in the box span dimension three, there are $O(B^3/T^3)$ of them by [the covolume argument](HesseFrequencies.md#the-lattice-sections). In dimension at most two use $O(B^2)$ by projection onto independent coordinates. There are $O(T^3)$ directions per size range. Thus this part costs at most
$$
B^{o(1)}(B^4/T+B^3T^2)
$$
per range, saving a power even after summing the ranges.

For $T\le B^{1/12}$ a uniform average is needed. For each primitive direction and squarefree $k\le B^{1/2}$ the number of primary tuples with $G_q(w_0)=0$ and $k\mid m$ is
$$
\ll 3^{\omega(k)}\frac{B^3}{k T^3}.
\tag{9}
$$
Indeed for each $p\mid k$ choose a nonzero coordinate of $w_0\bmod p$, say $x$. Solve for $a$ using $G_q(w_0)=0$. At fixed $b,c$, the condition $m=0\bmod p$ is cubic in $v$ with leading coefficient $-1$, by [restricted_determinant](DivisorCharacters.lean). This gives at most $3p^2$ residue tuples. The Chinese remainder theorem gives at most $3^{\omega(k)} k^2$ classes.

Within one class write $q=q_0+kq_1$. The equation for $q_1$ has the same primitive normal and a fixed right side. Eliminate a coefficient whose coordinate has maximum absolute value. Its modulus is the cube of that absolute value, comparable with $T^3$. Primitivity makes the congruence in the other three coordinates surjective. Cover their intervals by complete residue boxes, using $B/k\gg T^3$. The count is $O((B/k)^3/T^3)$ in the class. This gives (9), including $k=1$.

Combine (9) and (8). The sum of $6^{\omega(k)}/k^2$ over squarefree $k$ is finite by the product $\prod_p(1+6/p^2)$. For $k>B^{1/2}$ the part of the divisor sum in (8) is at most $B^{-1/2}3^{\omega(r)}=B^{-1/2+o(1)}$ per tuple, so use (9) at $k=1$. Including the $O(T^3)$ directions, the cost per range is $O(B^4/T)$. Sum from $T>Y/2$ and divide by $B^4$ to prove (7).

## What remains to estimate

Keep $s,v,a,b,w$ in the indicated boxes with $0<\|w\|_\infty\le B^{1+1/1000}$, $F\ne0$ and the one pair cut above. For real $t>0$ put $c_t=(st+v^3)/M$ and $q_t=(v,a,b,c_t)$. Form the weight
$$
W(t)=\frac{N^3}{t^2}\widehat f_{q_t/B}\left(\frac{Nw}{Kt}\right).
$$
Set it to zero outside the primary real bounds, at $c_t=0$, where (6) fails or where $G_{q_t}(w)=0$. The integral residue test belongs to $J$. The resulting sum for the error is
$$
\boxed{\displaystyle
B^{-4}\!\!\sum_{s,v,a,b,x,y,z}\ \sum_{\chi}\widehat J(\chi)
\sum_{d\mid\mathcal S}\lambda(d)\chi(d)W(d).}
\tag{10}
$$
To verify it, expand $J$ in characters, use (1)–(2) and restore the real cutoffs. The empty subset causes no contribution for large $B$. The argument uses the earlier Poisson formula with the new primary cuts, the rapidly decaying tail and (7). We do not assume that each parity sector is unchanged under the new cuts. The comparison with the second moment is for the full sum. In [the criterion (12)](HesseFrequencies.md#the-remaining-signed-count) insert $\limsup_{Y\to\infty}$ immediately outside $\limsup_{B\to\infty}$ and use (10) as the error.

For fixed $L,u,\delta,H,\psi,Y$ the weight $W$ is bounded with uniformly bounded total variation, meaning the sum of its absolute changes along any increasing sequence is bounded. In fact $t\asymp B^3$ on the support. As $t$ increases there, $c_t/B$ is affine and traverses a bounded interval. The real smooth tests and their first parameter derivatives have uniform Fourier decay on these compact sets away from $m=0$. The frequency derivative is harmless since $|\xi|\|\nabla\widehat f(\xi)\|$ is bounded and $\log t$ traverses a bounded interval in length. The boxes have boundedly many endpoints. Each forbidden short vector and the condition $G_{q_t}(w)=0$ give an affine equality in $t$, so they remove the whole interval, at most one point each, or nothing. There are $O(1+Y^3)$ such equalities.

The missing estimate is cancellation in (10), with the product (4) restricted by this weight. In particular a bound for the **complete** product would need to survive the restriction to central divisors $d\asymp B^3$. The constant character in (5) vanishes before this restriction is applied to the character sums. There is no claim that the other characters cancel. The other parity cases in (10) can also have constant terms.

## Reproduce the checks

[Lean file](DivisorCharacters.lean) · [Exact program](check-divisor-characters.py) · [Output](DivisorCharactersCheck.json) · [Unposted Activity draft](DivisorCharactersActivity.txt)

Run **python -I -B check-divisor-characters.py**. The two searches run in opposite orders. One visits $c$ first and lists the permitted lines directly. The other factors $F$ and recovers $c,j$ after computing the prime weights. The box uses $1\le v\le4$, $1\le|a|,|b|\le4$, $1\le|c|\le8$, $\|w\|_\infty\le3$, $H=5$, $r>1$ and $|s|\in\{1,2,3,4,5,6,9,10,12,15,18,20,25\}$. It includes $j=0$, skips $F=0$ and does not impose the asymptotic cuts, the odd local mark or the smooth weights.

* All 40,600 tuples agree, with 42,112 patterns after counting multiplicity. There are 616 tuples with no lines and 2,128 with more than one.
* For odd $m$ and all three frequencies odd, keep nonzero signs and at least one line. At fixed $s,v,a,b,w$ there were 1,888 groups with one divisor and 16 groups with both signs. Counting lines gives 728 positive and 1,288 negative. This finite imbalance does not predict a limiting sign.
* A separate test used 1,241,088 unit residues with the period-four mark. It checked the sign reversal directly from the discriminant, including 28,928 nonzero cases. It also checked the action of the last digit on the characters of the power of two.
* For 4,992 primitive zeros, the program compared the divisor expansion on the ray against 49,920 direct line counts. It checked the three-root bound in 46,325 cases at $p=2,3,5,7,11,13$ after normalizing the first coordinate to one. These tests cover arithmetic steps. They cannot verify the analytic estimates.
