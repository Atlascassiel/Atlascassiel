# One cubic root at a squarefree modulus and bounded extra tests

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I can keep the width fixed in an integer search for independent 3-classes.** Only one cubic congruence in the search needs a modulus growing with the field bound. That modulus can be squarefree. All repeated prime factors together cost a modulus at most $R^{15}$, depending only on the width $R$. The search uses one lattice reduction per candidate and does not require an ideal class calculation.

The [previous fixed-width result](FixedWidth.md) used the least ideal norm of a fourth class in the definition of a witness. Here that class appears only in the proof. Its norm is never an input. This changes which triples are counted. I get the same order of error in the density and an explicit sum of integer tests to evaluate. **I have not evaluated its limit.**

[Search](#the-integer-search) · [Counting the losses](#two-uniform-divisibility-estimates) · [Open mean](#the-remaining-average) · [Examples](#finite-checks) · [Lean](BoundedLift.lean) · [Program](check-bounded-lift.py) · [Report](BoundedLiftCheck.json)

This is a written argument for review. It uses the coordinates of Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17), the [second cubic congruence](RankLift.md) and the [fixed-width estimates](FixedWidthProof.md).

## The integer search

Fix $X\le d<2X$, $D=-d$ fundamental, and a positive integer $R$. Use the [expanded integer search](RankLift.md#the-expanded-test) with one additional cutoff. To specify it, start with
$$
 Q=(v,a,b,c),\quad v>0,\quad abc\ne0,\quad \gcd(v,abc)=1,\quad
 \|Q\|_\infty\le V=3R^{3/2}X^{1/4},\qquad M=|abc-v^3|\ge2.
$$
With $p^e\parallel M$ define
$$
 s=\prod p^{\lfloor e/2\rfloor},\qquad
 B=\prod_{e\ge2}p^e,\qquad U=M/B .
$$
Thus $s$ is the largest positive integer with $s^2\mid M$. **Skip if $s>R^5$.** Then $U$ is squarefree, $\gcd(U,B)=1$ and $B\le s^3\le R^{15}$ because $e\le3\lfloor e/2\rfloor$ for $e\ge2$.

1. At the possibly large modulus $U$ take all roots of the single congruence $a x^3=b\bmod U$.
2. For each $g\mid s$ coprime to 6, take $a z^3=b\bmod (B/g^2)$ and $b w^3=a\bmod g$. Write $H=M/g^2$, let $h$ be the part of $B/g^2$ supported on primes of $g$, and put $G=g^2h$. Lift $w$ uniquely to $L\bmod G$ with $bL^3=a$. Set $K=a/(vL)\bmod G$. Require $1+Lz+Kv/(az)=0\bmod h$. Division means multiplication by a modular inverse. A modulus of one gives just one choice and an empty test.
3. Combine $x,z$ to obtain $l\bmod H$ by the Chinese remainder theorem. This gives exactly the [labels $(Q,g,l,w)$](RankLift.md#the-expanded-test) for these retained $Q$. Indeed $G\mid B$ and $l=z\bmod h$, so the compatibility test is independent of $x$.
4. Use the indicated triangular basis and take the first vector of a basis reduced with LLL parameter $3/4$. Use one deterministic reduction depending only on the label. Apply all the [integer tests on the vector, norms and discriminant](RankLift.md#the-expanded-test), including the long-vector inequality and the final check of $w$. Require $\sqrt d>4R$. Each passing label contributes one to $N_D$.

Use $N_D=0$ for $\sqrt d\le4R$. For successful labels the [inverse and forward formulas](RankTwoReconstruction.md#reconstruct-the-generators) give primary coordinates bounded by $2R^{3/2}d^{1/4}$ and vector coordinates bounded by $2R^2\sqrt d$. Since $2\cdot2^{1/4}<3$ and $2\sqrt2<3$, the two box cutoffs admit these coordinates in **every** window containing $d$. Thus $N_D$ is intrinsic for the chosen algorithm and width.

The [label bound](RankLift.md#counting-the-expanded-search) gives $O(XR^6)$ candidate reductions in the window. This omits the cost of factoring, finding roots and reducing each lattice. For $T_D=|\mathrm{Cl}(D)[3]|$ put $P_j=(3^j-1)(3^j-3)$ and
$$
 W_D=\sum_{j\ge1}2\cdot3^j\mathbf1_{\{N_D>2R^3P_j\}} .
$$
For sufficiently large $X$ and an absolute sufficiently large $R_*\le R\le X^{1/7}$, I obtain
$$
 \boxed{\displaystyle\sum_D N_D\ll XR^6,\qquad
 \sum_D|W_D-\max(T_D-3,0)|\ll X/R .}
 \tag{1}
$$
A positive count certifies two independent classes by [the lattice argument](RankLift.md#why-the-lattice-still-separates-different-inputs). The proof of the second bound follows.

## Two uniform divisibility estimates

Use the nonnegative [local weight $\mathcal W$](FixedWidthProof.md#how-many-labels-at-a-prime) at the **unscaled** tuple $Q$. Temporarily drop $\gcd(v,abc)=1$. Use nonzero coordinates of absolute value at most $V$, with $M\ne0$. For real $Y\ge1$, I claim
$$
 \sum_{\exists p>Y:\ p\mid v,\ p\mid abc}\mathcal W(Q)
 \ll V^4 Y^{-15/16},\qquad
 \sum_{\substack{s>Y\\\gcd(v,abc)=1}}\mathcal W(Q)
 \ll V^4 Y^{-15/16}.
 \tag{2}
$$
Here $p$ denotes a prime. The second sum tests the full square divisor, including products of many small primes. I give the details needed to make the constants uniform even when $Y$ is fixed.

### Large divisors

Put $y_0=V^{1/64}$. For $p>\max(Y,y_0)$ in the first sum there are $O(V^4/p^2)$ choices by divisibility of two nonzero entries. Use the pointwise bound $\mathcal W\ll V^{1/1024}$ and sum over $p$. Writing $A=\max(Y,y_0)$, we have $V^{1/1024}\le A^{1/16}$.

For an integer $u>A$ with $u^2\mid M$ first fix $v$. The nonzero product $abc$ lies in a single residue class modulo $u^2$ in $[-V^3,V^3]$. Each nonzero value has $O_\epsilon(V^\epsilon)$ ordered signed factorizations by the divisor bound. Also $u\le\sqrt{2} V^{3/2}$. Hence including the local weight, the sum over all such $u$ costs at most
$$
 \ll V^{1+1/1024}\sum_{A<u\le\sqrt{2}V^{3/2}}(1+V^3/u^2)
 \ll V^{4+1/1024}/A .
$$
Use the pointwise and factorization estimates with exponents adding to $1/1024$. The last inequality follows from $u^2\le2V^3$ in the sum. This proves the required bounds above $y_0$.

### Small prescribed divisors

For $p\le y_0$ in the first sum, prescribe a nonunit hit, meaning $p\mid v$ and $p\mid abc$. This costs $O(V^4/p^2)$ including the weight. For $u\le y_0$ in the second sum prescribe $u^2\mid M$ with $v$ a unit at each prime of $u$. This costs $O_\epsilon(V^4/u^{2-\epsilon})$. It suffices to sum these bounds for $p>Y$ or $u>Y$ with $\epsilon=1/16$. For the second bound we may take $u=s$ for the actual input before relaxing to divisibility.

Here is a verification using [the box sieve with prescribed primes](FixedWidthProof.md#average-number-of-local-choices).

* A prescribed nonunit hit at $p>3$ has density at most $3/p^2$ and weight at most three. A prescribed unit prime $p^f\parallel u$, $p>3$, needs exponent $e\ge2f$ in $M$. Since $a,b,v$ are units, the digits of $c$ are forced modulo $p^e$. The weight grows at most linearly in $e$. The sum of complete-period means over such exponents is at most $C(f+1)/p^{2f}$ with $C$ absolute. The product is $O_\epsilon(u^{-2+\epsilon})$ by the divisor bound. At 2 and 3 use bounded weight and force the required digits directly. A nonunit hit there costs only an absolute factor.
* Keep the same discarded set of tuples whose product of extra powers $p^{e-1}$ at unit hits through $y_0$ exceeds $V^{1/8}$. Its entire weighted cost $O(V^{4-3/64})$ fits either individual bound since $u,p\le V^{1/64}$. In expanding the remaining prescriptions, use each actual exponent first and then enlarge its condition to divisibility.
* The initial modulus at 2 and 3 is at most $V^{1/32}$ in the unit prescription. Other prescribed primes have distinct product at most $V^{1/64}$. Additional selected primes have distinct product at most $V^{1/4}$, and the extra powers cost at most $V^{1/8}$. Thus the combined modulus is at most $V^{27/64}$. This still satisfies the block estimate there since $V^{27/64}y_0^9/V\le1$. The same bound covers the single nonunit prescription.
* On primes outside the prescription the proof is unchanged. Select the remaining hits through $y_0$ up to distinct product $V^{1/4}$. Sieve the unselected smaller primes for avoidance of unit hits. When all hits are selected the sum of the selected and avoided means at each free prime is at most $1+O(p^{-2})$. In the crossing case the selected product still exceeds $V^{15/64}$, and the same exponential bound in the block index is summable. Removing prescribed primes from the free products preserves the upper bounds used there.

This proves (2).

## From triples to labels

Start with the [fixed-width witness count](FixedWidth.md#the-count-for-one-discriminant), including its small prime conditions and the exclusions $p^2\nmid Y_i q_i$ at primes $p>R$. Here $Y_i$ is an ideal norm and $q_i$ the coefficient of $\sqrt D/2$ in its cube generator. Retain the two size cutoffs with $\tau=2^{-120}$ for this lower bound. Put $P=R^{10}$.

### Primes between R and P

Add one condition to the definition of [exceptional classes](FixedWidthProof.md#exceptional-classes). For each nonidentity class killed by three put
$$
 A(C)=\sum_{I\in C}\#\{p:R<p\le P,\ p\mid Yq\}
$$
using all primitive integral ideals $I$ of norm $Y$ in $[R\sqrt d/2,R\sqrt d)$ and their nonzero cubic coefficient $q$. Declare $C$ exceptional also when $A(C)>10^{-7}R^2$. Write $K_D$ for the new number of exceptional classes. I claim
$$
 \sum_D K_D\ll X/R.
 \tag{3}
$$

Indeed the sum of the $A(C)$ is $O(XR)$. Use the [single ideal calculation](FixedWidthProof.md#exceptional-classes) with $Z=R\sqrt X$, $Q_*=4 Z^{3/2}/\sqrt X$ and $1\le q\le Q_*$. The total number of ideals is $O(XR)$ because the nonnegative residue bound $B_q(Y)$ has mean one and period at most $Q_*\ll Z$, and each residue costs $O(X/Z^{3/2})$. For $p\mid q$, sum over the $O(Q_*/p)$ choices of $q$ first. This gives $O(XR/p)$. For $p\mid Y$ with $p\nmid q$ and $p\le X^{1/16}$ the enlarged period is at most $pQ_*\ll Z$, with mean $1/p$ after imposing the restriction. This also gives $O(XR/p)$. The sum of $1/p$ for $R<p\le R^{10}$ is bounded absolutely by the elementary prime count in doubling intervals used there. Each $Y<2Z$ has only boundedly many prime factors exceeding $X^{1/16}$. These facts prove (3) by dividing the total by $10^{-7}R^2$.

For the lower bound, at $R<p\le P$ discard triples with at least two norms divisible by $p$, or with all three units and $p\mid v,q_i$ for some $i$. With precisely one nonunit neither gcd test can fail by [the local analysis](PairRank.md#exact-local-exclusions). With all units a common divisor of the vector is allowed.

Write $A$ for the largest of the three $A(C_i)$ for an ordered pair of classes with no exceptional class among the four. The [direction counts](RankLift.md#why-the-width-can-shrink) give loss at most
$$
 2(6 A\cdot16\cdot8R+3 A\cdot8R\cdot8)\le0.002R^3 .
$$
For the first term choose an index and a second index, then an ideal with one of the listed prime divisors of its norm. The second ideal has at most two nonunit directions with at most eight choices each. The third is free. For the other term use a prime of $q_i$, choose another ideal freely and use the single forced direction for the last. The factor two includes the signs and the division by two.

The [lower coefficient before these exclusions](FixedWidthProof.md#enough-ordered-pairs) is at least $0.343381-0.03-0.001-0.005$. After them it still exceeds $0.3$. All choices in that proof can be made for sufficiently large **constant** $R_*$, uniformly for larger $R$ in the stated range.

### Losses over the entire window

The remaining losses will be charged over all fields. Let $t=\gcd(v,a,b,c)$ as in [the normalization](FixedWidthProof.md#normalize-the-four-coefficients). After the preceding exclusions every prime of $t$ exceeds $P$. Indeed at a smaller prime $p\mid v,abc$ was already excluded. Bound the following losses in the same half-weighted signed count.

1. If $t>1$, then $t>P$. The [dyadic estimate on common factors](FixedWidthProof.md#summing-the-multiplicities) with $\epsilon=1/16$ gives $O(V^4P^{-7/16})$ witnesses in this range by summation.
2. For $t=1$, [the number of vectors per local lattice](FixedWidthProof.md#how-many-vectors-in-a-lattice) is $O(1)$. If a prime still divides both $v$ and $abc$ it exceeds $P$. The first bound in (2) charges all these witnesses by $O(V^4P^{-15/16})$.
3. For the remaining $Q$, discard $s>R^5$. The second bound in (2) charges $O(V^4R^{-75/16})$.

Write $E_D$ for these losses at one field divided by $R^3$. Since $V^4=81XR^6$ and $P=R^{10}$,
$$
 R^3\sum_D E_D\ll XR^{13/8}+XR^{-27/8}+XR^{21/16}\ll XR^2.
 \tag{4}
$$
In particular $\sum_D E_D\ll X/R$.

For every survivor the common divisor $g$ of the three vector entries is coprime to $6Y_1Y_2Y_3$. Indeed the small prime tests exclude primes through $R$. If $p>R$ divides $g$ and some $Y_i$, the [split-prime argument](FixedWidthProof.md#unit-leading-coefficient) forces all three norms to be divisible by $p$ and $p^3\mid M$. For $p\le P$ this contradicts the exclusions on two norms. For $p>P$ it contradicts $s\le R^5$.

### Recovery and the score

The [lifting proof](RankLift.md#why-the-second-row-has-full-precision) now gives $g^2\mid M$ and a unique label. The fixed size cutoffs force $M\ge2$ and $\|n\|_2^2>7MR$ for sufficiently large $X$ since $R^{3/2}d^{-1/4}\le X^{-1/28}$. For a good pair the fourth class has least norm at least $H_0\sqrt d/R$. Every nonparallel lattice vector $b$ has
$$
 M\sqrt{a(C_4)}\le|\mathcal A(b)|\le\sqrt3 R\sqrt d\,\|b\|_2 .
$$
Consequently $\|b\|_2/\|n\|_2\gg \tau\sqrt{H_0}\,R$ by the [size estimates](RankWindow.md#ensuring-recovery-from-the-first-vector). Choose $R_*$ so the ratio exceeds two. Primitivity in this lattice then forces the first reduced vector to be $\pm n$. Every retained signed input for a good pair is recovered. At most two signed inputs give one label, by reconstruction from the two possible vector signs.

For upper bounds the unrestricted [expanded test](RankLift.md#why-the-width-can-shrink) gives at most $1.8R^3$ per good ordered pair, by counting **all** ideals in the annuli, and at most $1024R^3$ per pair universally. This uses just the ray bound, which holds in the fixed-width range. Each accepted label reconstructs two opposite signed inputs, including for the upper bound.

Let $T=T_D\ge9$, $F=(T-1)(T-3)$, $z=N_D/R^3$ and let $b$ count ordered independent pairs with at least one exceptional class among the four. The estimates are
$$
 0.3(F-b)\le z+E_D,\qquad z\le1.8(F-b)+1024b.
$$
By uniformity of the four class labels, $b\le4K_DF/(T-1)$. If $100000(K_D+E_D/20000)\le T-1$, then $25000b\le F$ and $5E_D\le T-1$. Thus $F/4\le z\le2F$ and the [threshold comparison](RankWindow.lean) gives exactly $W_D=T-3$. Otherwise $0\le W_D\le27T$ by the same comparison with $z\le1024F$. In either case the [checked inequality](BoundedLift.lean) gives
$$
 |W_D-(T-3)|\le5400000K_D+270E_D .
$$
For $T=1,3$ the score and desired excess are zero. Summing with (3) and (4) proves (1).

## The remaining average

Take $J\ge2$ least with $3^J\ge R^4$ and $L=R^{11}$. For this search use the count **directly**. There is no division by 24. Define
$$
 H_R(k)=\sum_{1\le j<J}2\cdot3^j\,\mathbf1_{\{k>2R^3P_j\}} .
$$
Let $A_R(X)$ be the average of $H_R(N_D\bmod L)$ over **all** negative fundamental discriminants $D=-d$ with $d\le X$. Compute $N_D$ from the integer labels and group them by the same $D$ before taking the remainder. Each field with no successful label contributes zero and stays in the denominator.

For the proportion $f(X)$ of these fields with trivial 3-Sylow group, (1) gives
$$
 |2 f(X)-1-A_R(X)|\ll 1/R
$$
for every sufficiently large fixed $R$, then sufficiently large $X$ depending on $R$. Indeed the [omitted levels](RankTail.md#a-sharp-bound-for-the-omitted-score) cost $O(XR^3/3^J)$ per window and taking remainders costs at most $(3R^4/L)\sum_D N_D$. Sum the windows and apply the [first moment and the limiting argument](FixedWidth.md#the-open-estimate). Hence the required estimate for this special case is exactly
$$
 \boxed{\displaystyle
 \forall\epsilon>0,\ \forall R\text{ sufficiently large},\
 \forall X\text{ sufficiently large depending on }R,\epsilon,\quad
 \left|A_R(X)-\left(2\prod_{i\ge1}(1-3^{-i})-1\right)\right|<\epsilon .}
$$
For example the first threshold alone asks how often **at least one** label survives for a discriminant. A count of the total labels cannot give that frequency without a bound on repetitions or another way of identifying equal outputs. Even the first threshold has no asymptotic evaluation here. The [full conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) asks for every finite abelian group of prime power order at the corresponding odd prime, including the trivial group at each prime.

## Finite checks

The [program](check-bounded-lift.py) performs three different checks.

**Enumeration of roots.** In the box $1\le v\le12$, $1\le a\le b\le|c|\le12$ with both signs of $c$, exactly 3,267 inputs pass the initial coprimality and modulus tests. For each it compares the split computation with direct enumeration of all residues. The 6,161 unrestricted labels drop to 4,515 at width 1 and 6,145 at width 2. Every retained label and basis agreed. At width 2 there were 295 labels with $g>1$, including six with $G>g^2$. For example $(11,6,8,-8)$ gives $M=1715=343\cdot5$ and the split uses $B=343$, $U=5$.

**Two direct integer searches.** The inputs here are just $Q,X,R$. At $Q=(23,41,-28,21)$, $X=16384$, $R=2$, the determinant is $36275=25\cdot1451$. Two labels reach lattice reduction. The one with $(g,l,w)=(5,698,2)$ gives $n=(-530,65,-475)$, $Y=(213,197,163)$ and $D=-19427$. The second input $Q=(267,-110,-107,26)$, $X=3000000$, $R=3$ gives 27 labels. One succeeds with $g=7$, $G=343$ and $D=-3321607$.

**Counts at selected fields.** For this independent direction of the check, enumerate all triples of ideals by class and trace their labels through the same reduction. Count each successful label once, verifying the pairing of opposite signs. The six runs considered 76,364 ordered triples and performed 86,352 reductions after initial filters. Here the column headed $g=1$ and the unrestricted column both omit the new cutoff. The bounded column applies it to the expanded search.

| $D$ | $R$ | $g=1$ | Unrestricted | Bounded | Bounded score | Actual excess |
|---:|---:|---:|---:|---:|---:|---:|
| $-3299$ | 1 | 0 | 0 | 0 | 0 | 6 |
| $-19427$ | 2 | 0 | 24 | 24 | 6 | 6 |
| $-19427$ | 3 | 184 | 192 | 192 | 6 | 6 |
| $-3321607$ | 2 | 2,936 | 3,096 | 3,000 | 24 | 24 |
| $-3321607$ | 3 | 8,200 | 8,544 | 8,520 | 24 | 24 |
| $-3321607$ | 4 | 16,608 | 17,432 | 17,432 | 24 | 24 |

For $D=-3321607$, $R=2$, the removed tuple $(139,174,-148,3)$ has $s=155>32$ even though its vector has $g=1$. The cutoff can remove ordinary labels too. The loss of 96 labels leaves $3000>96\cdot2^3$, so the second threshold still fires. At width 3 this search scores 24 where the [previous witness definition](FixedWidth.md#finite-checks) scored 6. At width 1 the field $D=-3299$ is still missed. These widths lie below the range in the estimate.

Run `python -I -B check-bounded-lift.py` from a full checkout of this directory using Python 3.11 or later and compare standard output with the [report](BoundedLiftCheck.json). The [11 Lean results](BoundedLift.lean) include the bound on repeated factors, the medium-prime loss and the error estimate with omitted witnesses given the stated comparison inequalities. The analytic divisibility estimates, the arithmetic correspondence and the limiting mean are outside this Lean file. No new Left to Solve Activity ID or registered step is claimed.
