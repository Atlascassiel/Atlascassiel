# It suffices to compare one prescribed line at one prime

I next [estimated averages retaining a quadratic equation at each of four primes](ConicDirections.md#the-count-and-the-claim), with the actual slopes inside the progressions used for averaging.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For the second moment at 3, one can leave every direction unchanged except at a single prime $p\equiv2\bmod3$.** The prime can be required to be at most $B^{1/100}$, or any smaller fixed positive power of $B$. The allowed line there is unique and explicit. The new question is how much its count differs, on average, from the mean over all $p^2+p+1$ lines at that prime.

I get two versions. In [the first](#one-prime-per-tuple) choose the smallest eligible prime of each tuple. In [the second](#one-sum-over-primes) sum over eligible primes with a common normalization. In each summand change just one line. I also get a [second moment bound over directions](#the-second-moment-over-all-lines) for the local discrepancy. This bound over the full set of lines does not evaluate the discrepancy at the prescribed one. That correlation, the class group second moment 6 and the [full odd-prime law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) are open here.

These are written arguments awaiting independent review, using the earlier work based on [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). [Nine Lean results](OneDirection.lean) include existence and uniqueness of the two slopes. [Exact tests](#reproduce-the-checks) compare every individual line count with an independent finite Fourier sum.

## The local experiment

Use [the smooth sum (5)](HesseFrequencies.md#a-smooth-version-of-the-plane-count), including its primary cuts and the origins modulo the direction primes. Write $B=X^{1/4}$, $N=B^2$ and $q=(v,a,b,c)$ with
$$
m=abc-v^3,\qquad s=m/r,\qquad r\asymp B^3.
$$
Keep $L,u,\delta,H,\psi$ fixed in the inner limit. The nonzero integer $s$ is bounded, $r$ is squarefree and coprime to $6sv$, and all primes of $r$ exceed $H$. At each prime of $r$ choose one allowed line $(1,l,k)$ with $al^3=b$, $ak^3=c$, $alk=v$. Sum over all patterns of choices, of which there are $\rho(q)$. Omit $\rho=0$. The nonnegative weight
$$
F_q(n)=f_{q/B}(n/N)P_q(n)
$$
uses the original smooth function and mark of fixed period $K$ coprime to $r$. It vanishes at the origin of $\mathbb Z^3$. Write
$$
M_q=\frac{N^3}{r^2}\overline P_q\int_{\mathbb R^3} f_{q/B}(t)\,dt
$$
for the continuous mean **per pattern**, with $\overline P_q$ the average mark. It is bounded at fixed cutoffs.

Fix $0<\beta<\gamma\le1/100$ and use primes
$$
\mathcal I=\{p:\ B^\beta<p\le B^\gamma,\ p\equiv2\bmod3\}.
$$
For $p\mid r$ in this set every coefficient is a unit modulo $p$. Put $e=(2p-1)/3$. The only allowed line at $p$ is spanned by
$$
L_p^*=(1,(b/a)^e,(c/a)^e)\quad\text{in }\mathbb F_p^3 .
\tag{1}
$$
In fact $3e=2p-1$, so the $e$-th power inverts cubing. The product condition follows on cubing by $abc=v^3$ modulo $p$ and injectivity. See [unique_slopes](OneDirection.lean), using [Fermat's theorem in mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/FieldTheory/Finite/Basic.html#ZMod.pow_card_sub_one_eq_one).

Set $d=r/p$. For a given pattern at $d$, let $\Lambda_d$ be the integer vectors reducing into all its lines. This lattice has index $d^2$. Let $\mathscr L_p$ be all projective lines through the origin in $\mathbb F_p^3$, meaning the one-dimensional subspaces, and $J=p^2+p+1$. Define
$$
\begin{aligned}
A(U)&=\sum_{n\in\Lambda_d} F_q(n)\,\mathbf 1_{n\bmod p\in U}
&& (U\in\mathscr L_p),\\
T&=\sum_{n\in\Lambda_d} F_q(n),\qquad C=T/p^2,\qquad
Z=\sum_{n\in p\Lambda_d} F_q(n),\\
\overline A&=J^{-1}\sum_{U\in\mathscr L_p} A(U)=(T+(J-1)Z)/J .
\end{aligned}
\tag{2}
$$
Membership in the prescribed line means $n_2=l n_1,\ n_3=k n_1\bmod p$. The term $Z$ enters because the zero residue belongs to all lines and $p\nmid d$. Every nonzero residue belongs to exactly one. In particular $C$ and $\overline A$ can differ.

Only use the actual pattern at $d$. Define the discrepancy
$$
D(q,p)=\sum_{\text{patterns at }d}\big(A(L_p^*)-\overline A\big).
\tag{3}
$$
For example, in the [finite test](OneDirectionCheck.json) with $q=(1,1,7,8)$, $m=55$, keep the line $(1,3,2)$ at 5. At 11 use (1) to obtain $(1,6,2)$. For the test weight of radius 7, the actual count is 336, $C=912/11$, and the all-line mean is $528/7$. In this small example the discrepancy is positive. It is important to retain the sign and sum over the primary tuples.

## How often an eligible prime occurs

Let
$$
n_q=\#\{p\mid r:p\in\mathcal I\},\qquad
M=\sum_{p\in\mathcal I}1/p=\tfrac12\log(\gamma/\beta)+o(1).
$$
The last equality follows from [the progression formula (1) in Languasco and Zaccagnini](https://arxiv.org/html/0906.2132#S1) at modulus 3. We take $B\to\infty$ first, then $\beta\downarrow0$ at fixed $\gamma$. Here $M$ is the reciprocal prime sum, distinct from $M_q$.

I claim the following estimates on **weighted** primary mass, with constants independent of $\beta$:
$$
\begin{aligned}
B^{-4}\sum_q\rho(q)y^{n_q}&\ll \exp((y-1)M) &&(e^{-1}\le y\le e),\\
B^{-4}\sum_{q:\,n_q=0}\rho(q)&\ll \exp(-M),\\
B^{-4}\sum_q\rho(q)|n_q/M-1|&\ll M^{-1/2} &&(M\ge1).
\end{aligned}
\tag{4}
$$
In this section $e$ in an exponential bound denotes the base of the natural logarithm.

Use the [upper bound with fixed directions (8)](HeckeDirections.md#an-upper-bound-with-fixed-directions) with $\alpha=1/2$. Write $a_0$ for the longest initial product of primes of $r$ in increasing order that is at most $B^\alpha$. Let $p_*$ be the next prime, $j=\lfloor\log B/\log p_*\rfloor$, and
$$
Y=\min(B^{(1-\alpha)/10}, B^{1/(j+1)}),\qquad
z=B^{1/\max(1,j)}.
$$
The primes of $a_0$ are at most $z$ and $a_0>B^{\alpha-1/j}$ for $j\ge1$. The primes outside $a_0$ number at most $4(j+1)$ for large $B$. After summing the initial line choices, (8) and [the product calculation](HeckeDirections.md#summing-the-products) bound the normalized mass for this $j$ with weight $y^{n_q}$ by
$$
\ll \frac{(3\max(1,y))^{4(j+1)}}{\log Y}
 \sum_{a_0}\frac1{\varphi(a_0)}\prod_{p\mid a_0} y_p,
\qquad
y_p=\begin{cases}y&p\in\mathcal I,\\1&\text{otherwise}.\end{cases}
$$
This also holds for $y=0$ with $0^0=1$. For $j\ge1$ put $\theta=A/\log z$ with $A$ a large fixed constant. As $a_0^\theta\ge\exp(A(\alpha j-1))$, the sum is at most
$$
e^{-A(\alpha j-1)}
\prod_{p\le z}\left(1+\frac{y_p p^\theta}{p-1}\right)
\ll_A e^{-A(\alpha j-1)}\log z\,
 \exp\left((y-1)\sum_{\substack{p\in\mathcal I\\p\le z}}\frac1p\right).
$$
For $j=0$ use $\theta=0$ and omit the front exponential. For the product estimate use $p^\theta-1\ll_A \log p/\log z$ and $\sum_{p\le z}(\log p)/p\ll\log z$, then compare with the unweighted product in [the same calculation (9)](HeckeDirections.md#summing-the-products). The bounds on $y_p$ are absolute. The missing reciprocal sum for $p>z$ is $O(j+1)$, by the log-weighted bound up to $B$ divided by $\log z$. Also $\log z/\log Y=O(1)$. Choose $A$ large enough to absorb both the resulting $\exp(O(j+1))$ and the displayed multiplicity. Summing $j$ proves the first two estimates, the second using $y=0$.

For the third use $t=1/\sqrt M$ and $y=\exp(\pm t)$. The weighted means of both $\exp(\pm t(n_q-M))$ are bounded since $M(\exp(\pm t)-1\mp t)=O(1)$. Their sum bounds $t|n_q-M|$. This proves (4).

## Removing one prime leaves a lattice with no very short frequency

For a pattern on $d=r/p$ let $\Gamma_d=d\Lambda_d^*$. It consists of the integer vectors perpendicular to the prescribed lines at every prime of $d$. Its index in $\mathbb Z^3$ is $d$. Use the maximum norm. Fix any $0<\chi\le1/100$. Call a primary tuple good if for every eligible $p\mid r$ and every pattern at $d$,
$$
\lambda_1(\Gamma_d)>B p^{-1/2-\chi}
\tag{5}
$$
where $\lambda_1$ is the smallest norm of a nonzero lattice vector. The count of exceptions, even with line multiplicity, is $\ll B^{4-c}$ for some $c=c(\beta,\chi)>0$.

To prove this, a violating $w=(x,y,z)$ satisfies
$$
d\mid G(w)=a x^3+b y^3+c z^3-3vxyz
$$
by [factorization on the perpendicular planes](HesseFrequencies.md#count-perpendicular-lines-without-searching-for-roots). Exact zeros cost $O(B^{4-1/25})$ before divisor losses by [the regular zero estimate](HesseFrequencies.md#an-estimate-for-exact-zeros). Otherwise put $j=G(w)/d$, $t=m/d=sp$. Use [the auxiliary count (2)](CubicDescent.md#the-auxiliary-count) for $jm=tG(w)$.

For uniformity cover $[\beta,\gamma]$ by finitely many intervals $[b_0,b_0+h]$ starting at $b_0\ge\beta$ with $0<h\le\beta\chi/2$. In one such interval for $\log_B p$ use
$$
U=B^{1-(1/2+\chi)b_0},\qquad \nu=(1/2-\chi)b_0+h .
$$
Then $0<\nu\le1/100$, $\|w\|\le U$, and
$$
|t|\ll B^{b_0+h}=B^{1+\nu}/U,\qquad
|j|\ll B U^3 B^{b_0+h-3}=U^2 B^{\nu-1}.
$$
Thus the bound is $B^{2+2\nu+o(1)}U^2=B^{4-4\chi b_0+2h+o(1)}$, saving at least $3\beta\chi$ before $o(1)$. The extra pattern and divisor counts are $B^{o(1)}$. This proves (5) outside the stated exception.

For a good tuple and each eligible prime,
$$
C=M_q+O_A(B^{-A})
\tag{6}
$$
for each fixed $A>0$. Use [Poisson summation with period $K$](HesseFrequencies.md#frequency-formula-including-the-markings) on $\Lambda_d$ and divide by $p^2$. The prefactor is $N^3/(p^2d^2)=N^3/r^2$. The zero frequency gives $M_q$. Every nonzero frequency has transform argument of norm at least a constant times
$$
(N/d)\lambda_1(\Gamma_d)\gg p^{1/2-\chi}\ge B^{\beta(1/2-\chi)}.
$$
The constant can depend on $K$. Uniform rapid decay makes the whole tail smaller than any fixed negative power. For example, first bound half the decay by the displayed lower bound and sum the remaining decay over the full integer lattice at a polynomial scale.

## One prime per tuple

Keep only good primary tuples. For each with $n_q>0$ let $p(q)$ be the smallest eligible prime divisor of $r$. One could also make any other choice depending on the tuple. Define
$$
E_1(B,\beta)=\frac1{B^4}\sum_{\substack{q\ {\rm good}\\n_q>0}}D(q,p(q)).
\tag{7}
$$
The parameters $\gamma,\chi,L,u,\delta,H,\psi$ are implicit. I obtain the following equivalence using the earlier written comparisons. The predicted second moment 6 at 3 holds if and only if, for every test $\psi$ in [the smooth count](HesseFrequencies.md#a-smooth-version-of-the-plane-count),
$$
\boxed{\displaystyle
\limsup_{L\to\infty}\limsup_{u\downarrow0}
\limsup_{\delta\downarrow0}\limsup_{H\to\infty}
\limsup_{\beta\downarrow0}\limsup_{B\to\infty}
 |E_1(B,\beta)|=0 .}
\tag{8}
$$
Here $\gamma$ and $\chi$ can each be any one fixed number in the ranges stated above. In particular $\beta$ is fixed and positive in the innermost limit.

First justify replacing $\overline A$ by $C$ in (3) after summing. By (2) and [mean_correction](OneDirection.lean),
$$
|\overline A-C|\le Z+O(C/p).
$$
The $C/p$ term is negligible by (6), $p>B^\beta$ and (4) with $y=1$. For $Z$, every point counted lies also on the unique actual line at $p$. In the [integer formulas](RankTwoReconstruction.md#the-integer-test) the discriminant numerator has degree six in $n$ and the denominator is $m^4$. Since $p\mid n$ coordinatewise and $p\parallel m$, the integer discriminant is divisible by $p^2$. See [content](OneDirection.lean) after writing $m=p d'$ with $p\nmid d'$. The discriminant is nonzero on the support. Thus the conductor in $D=f^2D_0$ is at least $p$ since $p$ is odd and $D_0$ fundamental. The [fixed-conductor bound (4)](ConductorRays.md#counting-the-extra-tuples-at-a-fixed-conductor) summed over [conductors above $B^\beta$](ConductorRays.md#sum-over-conductors) costs $O_L(B^{4-\beta/2})$. This uses the original fixed small-prime tests and restricts the conductor sum, without changing those tests. It includes the actual line multiplicities. This proves the replacement.

For each $q$ let $S_q$ denote its full contribution to the smooth sum, before normalization. By uniqueness the sum of $A(L_p^*)$ over patterns at $d$ equals $S_q$ for any eligible $p$. The sum of $C$ equals $\rho(q)M_q$ up to negligible error by (6). Thus (7) compares $S_q$ and $\rho M_q$ on the retained tuples.

Here is the control needed for the omissions. On good or bad tuples alike one has
$$
0\le S_q\le C_0(L,u,\delta,H)\rho(q)+R_q,\qquad R_q\ge0,
\tag{9}
$$
where $\limsup B^{-4}\sum_q R_q$ tends to zero in the outer limits of (8). Indeed separate the genuine planes with all four least norms at least $uN$. For each contributing pattern the [dual minimum bound and compactness](CompactLattices.md#a-lower-bound-that-uses-the-omitted-class) give a bounded number of vectors in the support. Regularity excludes repeated classes for large $B$. Charge the other genuine planes by the radial mass at most 192 per plane and the [small least norm bound](CompactLattices.md#a-tail-estimate-from-the-dyadic-boxes). The nonfundamental contributions have the earlier conductor bound $O_L(B^4H^{-1/2})$. These are the same estimates used in [the comparison of actual counts](HeckeDirections.md#why-the-actual-count-still-works), with origins allowed as in [the smooth version](HesseFrequencies.md#a-smooth-version-of-the-plane-count).

The missing tuples have normalized $\rho$-mass $\ll e^{-M}+o(1)$ by (4) and (5). This vanishes when $B$ and then $1/\beta$ grow. Apply (9) to the omitted $S_q$ and boundedness to $M_q$. We conclude that $E_1$ differs from $B^{-4}\sum_q(S_q-\rho M_q)$ by an error tending to zero in the stated limits. Finally [equations (6)–(8) and the smooth-test argument](HesseFrequencies.md#the-remaining-signed-count) identify the latter test with the desired second moment. This proves both directions of (8).

## One sum over primes

There is also a common normalization, useful for averaging in $p$. For $M\ge1$ put
$$
E_2(B,\beta)=\frac1{M B^4}
\sum_{p\in\mathcal I}\ \sum_{\substack{q\ {\rm good},\,p\mid r\\ n_q\le 2M}}D(q,p).
\tag{10}
$$
The condition on multiplicity in a summand is $1+\#\{l\in\mathcal I:l\mid d\}\le2M$, a test on the complementary divisor. The same equivalence (8) holds with $E_2$.

Indeed in (10) each tuple has total weight $w_q=(n_q/M)\mathbf 1_{n_q\le 2M}\in[0,2]$ before $B^{-4}$. Thus the same conductor bound applies with at most a factor of two. Equations (5)–(6) apply to every prime used. The elementary bound
$$
|w_q-1|\le |n_q/M-1|
$$
and (4) give total normalized $\rho$-weighted error $O(M^{-1/2})$. Also $|w_q-1|\le1$, so the error from $R_q$ in (9) is at most its original bound. This proves the assertion. The restriction $n_q\le 2M$ avoids needing a weighted upper bound on rare small-norm planes.

## The second moment over all lines

For every good tuple, eligible prime and fixed pattern on $d$, I get
$$
\frac1J\sum_{U\in\mathscr L_p}|A(U)-\overline A|^2
\le\frac1J\sum_{U\in\mathscr L_p}|A(U)-C|^2
\ll p^{8\chi}\log(2p) .
\tag{11}
$$
Thus the exponent can be taken arbitrarily small by first choosing $\chi$. The good set depends on that choice. The first inequality is the least-squares property of the mean.

### A projective Fourier sum

Use the mark transform $\mathcal P_{q,r}$ of [the Poisson formula (7)](HesseFrequencies.md#frequency-formula-including-the-markings). For $w\in\Gamma_d$ put
$$
c(w)=\frac{N^3}{r^2}
 \widehat f_{q/B}\left(\frac{Nw}{Kr}\right)\mathcal P_{q,r}(w).
$$
For a projective frequency $\xi\in\mathscr L_p$ define
$$
S_\xi=\sum_{\substack{w\in\Gamma_d\\w\bmod p\ {\rm spans}\ \xi}} c(w).
$$
Then
$$
A(U)-C=\sum_{\xi\perp U} S_\xi,\qquad
\sum_{U\in\mathscr L_p}|A(U)-C|^2
=p\sum_\xi |S_\xi|^2+\left|\sum_\xi S_\xi\right|^2.
\tag{12}
$$
Indeed Poisson summation at $r$ for the chosen pattern and line $U$ imposes $w\bmod p\perp U$. The missing residues $w=0\bmod p$ give exactly $C$. Write $w=pw'$ with $w'\in\Gamma_d$ since $(p,d)=1$. Then $pr^{-1}\equiv d^{-1}\bmod K$, and the prefactor is $p^{-2}N^3/d^2$. This gives the first formula. For the second, each $\xi$ has $p+1$ perpendicular lines. Distinct $\xi,\xi'$ have just one common perpendicular line. Expand the squared modulus. The sums converge absolutely by smoothness.

### Counting pairs with the same projective frequency

Truncate to $0<\|w\|\le R=Bp^\chi$, with $w\ne0\bmod p$. The total absolute tail is $O_A(B^{-A})$ for any fixed $A$, as in (6). Put $h=Bp^{-1/2-\chi}$. The lattice has minimum greater than $h$ by (5). For $h\le R'\le R$, the number of nonzero lattice points in the box of radius $R'$ is
$$
\ll (R')^3/d+(R'/h)^2 .
\tag{13}
$$
When the points span three dimensions use the [volume argument](FourProjections.md#three-independent-directions). Otherwise pack disjoint balls of radius $h/2$ in their span, using the Euclidean norm and equivalence of the norms. Thus the number at $R$ is $O(p^{1+4\chi})$.

For a projective frequency $\xi$ write $m_\xi$ for its number of retained vectors. If they span a plane over $\mathbb R$, intersect $\Gamma_d$ with that plane. This is a saturated rank-two subgroup in $\Gamma_d$, meaning that a lattice vector whose nonzero multiple is in it already belongs to it. In particular the reduction of the subgroup modulo $p$ has rank two. To see this directly, choose a basis of $\Gamma_d$ and use the primitive integral normal in basis coordinates. Its kernel has a basis extending to an integer basis by adjoining a vector pairing to one. The basis of $\Gamma_d$ itself stays invertible modulo $p$ since $p\nmid d$.

The area of that plane lattice is $\gg h^2$ by its minimum. For example, disks of radius $h/2$ have disjoint interiors modulo the lattice. Those points reducing into $\xi$ form a subgroup of index $p$ in the plane lattice, allowing the zero residue for an upper bound. The [rank-two volume estimate](HesseFrequencies.md#the-lattice-sections) thus gives $m_\xi\ll R^2/(p h^2)=p^{4\chi}$. If they span three dimensions use the subgroup of index $p^2$ in $\Gamma_d$, giving $m_\xi\ll R^3/(d p^2)\ll p^{-1+3\chi}$. Together these cases contribute $\ll p^{1+8\chi}$ to $\sum m_\xi^2$.

If the vectors for $\xi$ span a real line, they are multiples of its first lattice vector up to sign. That first vector cannot vanish modulo $p$. For $m_\xi\ge j$ its norm is at most $2R/j$. Distinct such $\xi$ give distinct first vectors after choosing one sign. By (13) the number of these $\xi$ is
$$
\ll p^{1+3\chi}/j^3+p^{1+4\chi}/j^2,\qquad j\le 2R/h .
$$
For larger $j$ there are none. Summing with weights $2j-1$ costs $\ll p^{1+4\chi}\log(2p)$. This proves
$$
\sum_\xi m_\xi^2\ll p^{1+8\chi}\log(2p).
$$
Use $|c(w)|\ll1$, the bound for the total number at $R$, and the tail estimate in (12). Divide by $J$. This proves (11).

One consequence is that even the average over **unit slopes** $(1,l,k)$ with $lk\ne0$ differs from $\overline A$ by
$$
O\big(p^{-1/2+4\chi}\sqrt{\log(2p)}\big).
$$
There are $J-(p-1)^2=3p$ excluded lines. Use the zero sum of centered values over all lines and Cauchy–Schwarz on the excluded set. Thus in (7) or (10) we can just as well compare with uniform unit slopes.

## The correlation still needed

By (12) an exact version of the discrepancy per pattern is
$$
A(L_p^*)-\overline A
=\sum_{\xi\in\mathscr L_p} S_\xi
\left(\mathbf 1_{\xi\perp L_p^*}-\frac{p+1}{p^2+p+1}\right).
\tag{14}
$$
Both the spectrum $S_\xi$ and the slopes (1) depend on the same primary tuple. Equation (11) allows a large value at a singled-out line. In particular it does not license replacing the indicator in (14) by its mean. A sufficient next step is cancellation in the sum (10) with (14) inserted, in the order of limits (8). This would settle this moment. The full conjecture asks for limiting frequencies for every finite abelian group of odd prime-power order.

## Reproduce the checks

Run **python -I -B check-one-direction.py** in this directory. The [program](check-one-direction.py) uses integers and exact rational numbers. See the [recorded output](OneDirectionCheck.json).

* The slope formulas agree with the full table of pairs on 339,705 unit coefficient tuples at nine primes. At 7 the all-ones coefficients instead have three lines, demonstrating the role of the congruence class.
* For $q=(1,1,1,56),(1,1,7,8),(7,4,8,9)$ take $(d,p)=(5,11)$ or $(11,5)$ and radii $H_0=7,11$ respectively. The test weight is $\prod_i(H_0+1-|n_i|)$ in the box, with zero at the origin. The script first counts on every line. Independently it groups the finite Fourier expansion modulo $dp$ by nonzero scalar multiples at each prime. A nonzero orbit contributes $p-1$ at a perpendicular point and $-1$ otherwise, and similarly at $d$. It verifies (12) line by line after multiplication by $(dp)^2$, including the second moment. There are 492 individual comparisons. For the first tuple with $p=5$, the zero residue contributes $Z=702$. Omitting it from the correction would give a wrong mean.
* Among 1,414 frequency vectors in three lattice examples there are 2,824 ordered pairs reducing into the same line while independent over the rationals. The gcd of their minors in lattice coordinates is always divisible by $p$. The script also checks an exact sum over three choices of which prime to remove at $r=5\cdot11\cdot17$.

The finite weight tests the identities independently of the discriminant weight. These computations do not verify the asymptotic estimates.

[Nine Lean results](OneDirection.lean) · [Unposted Activity draft](OneDirectionActivity.txt) · [Alternative large-divisor estimate](FourProjections.md)
