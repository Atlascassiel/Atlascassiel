# Separating one binary digit from a change of scale

I next [tested the parity signs with the actual cubic equation and line counts](QuarticPolar.md#the-parity-sign-with-the-quotient-retained).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**The marked count at 3 splits exactly into two errors.** One compares frequencies that differ in a single binary digit of their three coordinates. The other compares counts at scales differing by two. The local weights in the first error sum to zero within sets of seven or eight possibilities. Their average with the actual lattice and real weights is still unknown.

For odd determinant I obtained a [four-case rule at 2](#the-odd-determinant-table) and its full Fourier transform. [Lean](DyadicMarks.lean) checks the finite table with sorted pairs and seven supporting results. [The independent test](check-dyadic-marks.py) checks all 8,192 inputs modulo four with odd determinant and all 8,192 Fourier coefficients. Averaging over the coefficients modulo four alone leaves nonzero terms.

The starting point is [the marked frequency count](HesseFrequencies.md#frequency-formula-including-the-markings), based on [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). This note gives written reductions for review. Neither the second moment 6 nor the [full conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) is proved here.

## Which powers of two can occur

Use $q=(v,a,b,c)$, $m=abc-v^3\ne0$, $e=\nu_2(m)$ and point $n=(x,y,z)$. Here $\nu_2$ counts factors of two, with value infinity at zero. For the [integer formulas](RankTwoReconstruction.md#the-integer-test) write
$$
\begin{aligned}
P&=xyz,& S&=x^3bc+y^3ac+z^3ab,\\
T&=x^3y^3c+x^3z^3b+y^3z^3a,&
F&=(S-3v^2P)^2-4m(T-3vP^2).
\end{aligned}
$$
The last identity is [discriminant_square](DyadicMarks.lean). Write $D=F/m^4$ and $Y_1=(ayz-vx^2)/m$ with $Y_2,Y_3$ given by simultaneous cyclic permutation. We number the three retained rows from 1 here.

The [local core test](DeterminantSieve.md#local-estimates-used-in-the-proof) at 2 requires these quantities to be integral at 2, with $D\equiv1\bmod4$ or $D\equiv8,12\bmod16$. Whenever $Y_i$ is even, the matching coefficient has the same parity as $D$. If both are even, $Y_i$ must have valuation one. This uses the periodic version of the test, with the same valuation comparisons at zero.

For an accepted point put $t=\min(\nu_2(x),\nu_2(y),\nu_2(z))$. Then
$$
\boxed{3t\le 2e.}
\tag{1}
$$
Indeed $F$ is homogeneous of degree six in $n$, so the zero point fails. If $3t>2e$, then $\nu_2(D)\ge6t-4e\ge2$ and all $Y_i$ have valuation at least $2t-e>t/2$. Hence all three coefficients are even and all three valuations must be one. This forces $t=1,e=1$. But $m$ even with $a,b,c$ even gives $v$ even, so $8\mid m$, a contradiction. The arithmetic steps are in [content_bound and even_coefficients](DyadicMarks.lean).

A restriction to odd vectors would lose points for some even determinants. For $q=(1,1,1,5)$ and $n=(2,2,8)$ we get $m=4$, $D=621$, $(Y_1,Y_2,Y_3)=(3,3,-11)$. This passes the local test. For $q=(1,1,3,3)$ and $n=(4,8,8)$ it passes with $(e,t)=(3,2)$, attaining equality in (1). These examples concern the prime 2 alone. They are not claims about the real cutoffs.

## The frequency identity

Keep all cuts of [the smooth count](HesseFrequencies.md#a-smooth-version-of-the-plane-count). Write $B$ for the fourth root of the discriminant scale, $N=B^2$, $r$ for the squarefree part left after removing all prime powers at primes up to $H$, and $K=2^E K_o$ with $E=4H+4$ for the original period and $K_o$ odd. In particular $e\le H$, $r$ is odd and $(K,r)=1$. For one actual pattern let $\Gamma_r$ be the lattice of integer vectors perpendicular to its prescribed lines modulo the primes of $r$. Write $A_*$ for the original count and $M_q$ for its continuous prediction, as in [the plane comparison](SlopePencils.md#statement-and-coordinates).

Let $P_2$ and $P_o$ be the parts of the original mark at 2 and at the other primes of $K$. For any mark $Q$ of period $l$ define
$$
Q^\vee(w)=l^{-3}\sum_{z\bmod l} Q(z)\exp(2\pi i\,w\cdot z/l).
$$
The three coordinates vary independently. Each local mark is invariant under multiplying $n$ by a scalar unit. This multiplies $Y_i$ and $D$ by the square and the sixth power of the unit. These preserve the valuation tests and the allowed discriminants at 2, since an odd square is one modulo eight. Thus the Fourier transform is also invariant under scalar units. By the Chinese remainder theorem the mark factor at $w$ in the Poisson formula is $P_o^\vee(w)P_2^\vee(w)$. The unit factors from the two inverses and $r^{-1}$ disappear by this invariance.

Let $P_{2,t}$ be the part with exact exponent $t$ in (1) and let $\pi_t=P_{2,t}^\vee(0)$ be its mass, measured among **all** residues. Define
$$
\begin{aligned}
U(w)&=\frac{N^3}{r^2}\widehat f_{q/B}\left(\frac{Nw}{Kr}\right)P_o^\vee(w),\\
Q_t&=2^{E-t},\qquad
R_t(w)=P_{2,t}^\vee(w)-\frac{\pi_t}{7}
 \left(8\,\mathbf1_{Q_t\mid w}-\mathbf1_{Q_t/2\mid w}\right),\\
T_t&=\frac{N^3}{r^2}\sum_{0\ne w\in\Gamma_r}
\widehat f_{q/B}\left(\frac{Nw}{2^tK_o r}\right)P_o^\vee(w).
\end{aligned}
\tag{2}
$$
Divisibility of a vector means divisibility of all three coordinates. The transform of the real test uses the negative sign.

With all sums over $t$ from zero to $\lfloor2e/3\rfloor$, the identity is
$$
\boxed{\displaystyle
A_*-M_q=
\sum_t\sum_{0\ne w\in\Gamma_r} U(w)R_t(w)
+\frac17\sum_t\pi_t(8T_t-T_{t+1}).}
\tag{3}
$$
Indeed, separate $P_{2,t}^\vee$ in the absolutely convergent Poisson expansion. A frequency in $\Gamma_r$ divisible by $Q_t$ is exactly $Q_t$ times another frequency in $\Gamma_r$, since $r$ is odd. Also $P_o^\vee(Q_t w)=P_o^\vee(w)$ by scalar invariance. This gives $T_t$, and replacing $Q_t$ by $Q_t/2$ gives $T_{t+1}$. These indices satisfy $t+1\le E$. The factor eight is the change of volume for doubling in three dimensions.

## The zero mean at one digit

Fix $t$. For $a\in\{0,1\}^3$ compare
$$
w_a=w+(Q_t/2)a\bmod Q_t.
$$
This varies only the highest bit in each coordinate modulo $Q_t$. The transform $P_{2,t}^\vee$ has this period because every point in its support is divisible by $2^t$. For $n=2^t n'$ in this support the phase gains the factor $(-1)^{a\cdot n'}$. At least one coordinate of $n'$ is odd. The sum over the seven nonzero $a$ is $-1$ by [seven_signs](DyadicMarks.lean). The sum over all eight is zero.

* If some lower bit of $w$ is nonzero, all eight vectors have the same common exponent. Neither indicator in (2) is set. The eight values of $R_t$ sum to zero.
* Otherwise one vector is zero modulo $Q_t$. Its transform is $\pi_t$ and its residual is zero. The other seven have common exponent $E-t-1$. Their transforms sum to $-\pi_t$, so the seven residuals sum to zero.

These are statements about residues. A translation by $(Q_t/2)a$ need not stay in the actual lattice, and $U(w)$ need not stay fixed. This is the obstacle to cancelling the first sum in (3).

## The odd determinant table

Suppose $m$ is odd. We can use period four at 2. Indeed $m^4\equiv1\bmod16$, and the required test on $F$ depends only on its inputs modulo four. For the squared term, if $S-3v^2P$ is odd, the result is already one modulo four, which suffices. If it is even, its square modulo 16 depends only on its residue modulo four. The valuations of $Y_i$ needed here depend only on their numerators modulo four.

Simultaneously permute $(a,x),(b,y),(c,z)$ so the odd coefficients come first. A parity string gives the residues of $x,y,z$ in that order, with 1 meaning odd. All strings absent from the row fail.

| Primary parities | Always accepted | Additional cases |
|---|---|---|
| $v$ even, $a,b,c$ odd | 100, 010, 001, 111 | None |
| $v,a,b$ odd, $c$ even | 001, 101, 011 | 110 when $c\equiv2\bmod4$ |
| $v,a$ odd, $b,c$ even | 111 | 101 when $b\equiv2\bmod4$, 110 when $c\equiv2\bmod4$, and 011 under (4) |
| $v$ odd, $a,b,c$ even | 111 | Exactly one coordinate even and its matching coefficient $2\bmod4$ |

The extra test on 011 in the third row is
$$
x+y+z+va+b+c\equiv1\bmod4 .
\tag{4}
$$
For example $v=a=1$, $b=c=2$, $y=z=1$ selects $x\equiv2\bmod4$. It rejects $x\equiv0\bmod4$.

Here is a finite proof of the table. In [the Lean file](DyadicMarks.lean), **localTest** takes $H_1=(S+v^2P)\bmod4$ and computes
$$
\left(H_1^2+4(v^3+3abc)(T+vP^2)\right)\bmod16 .
$$
This gives the correct test by the previous argument, even though the odd square itself need only be correct modulo four. The three row tests use $a y z+3v x^2$ and its cyclic permutations modulo four, valid because division by an odd number preserves both parity and valuation one. **tableTest** is the displayed table. **full_table** uses Lean's kernel to compare these Boolean functions on four residues for each of seven variables, skipping even determinants and orders with an even coefficient before an odd one. Symmetry covers every order. The reduction to these finite tests is the written argument above. The [independent code](check-dyadic-marks.py) evaluates the original expanded discriminant on every ordering.

### Fourier coefficients

Use period four, so the Fourier coefficients below have normalization $1/64$. Let $p_\eta$ be the accepted fraction within parity $\eta\in\{0,1\}^3$. All are zero or one except the half in (4). At even frequencies
$$
P_2^\vee(2h)=\frac18\sum_\eta p_\eta(-1)^{h\cdot\eta}.
\tag{5}
$$
For any other frequency $w$, a complete parity class contributes zero. The half class in (4) contributes only when **all three** components of $w$ are odd. In that case, with $C=1-va-b-c$, the value is
$$
P_2^\vee(w)=\frac1{16}(-1)^{(C-2+w_2+w_3)/2}.
\tag{6}
$$
In fact the four points of the half class are $(C-2,1,1)+2(-i-j,i,j)$ modulo four with $i,j\in\{0,1\}$. The phase sum vanishes unless the three components have the same parity. When they are odd, $w_1(C-2)\equiv C-2\bmod4$, giving (6). With the larger original period $2^E$, the transform vanishes outside multiples of $2^{E-2}$ and one uses the reduced frequency in (5) and (6).

### What happens if the coefficients are averaged first

There are 128 primary residue tuples modulo four with $m$ odd. Under their **uniform** distribution, a point with $k=0,1,2,3$ odd coordinates passes in $0,32,72,80$ tuples, respectively. These counts follow by summing the four-case table over all orders. The half class in (4) is balanced over the two possible odd residues of $v$. Formula (5) therefore gives
$$
128\,\mathbb E_q P_2^\vee(2h)=
\begin{cases}
49 & |h|_1=0,\\
-15 & |h|_1=1,\\
-3 & |h|_1=2,\\
5 & |h|_1=3,
\end{cases}
\qquad h\in\{0,1\}^3.
\tag{7}
$$
Other frequencies have mean zero. Thus even under a uniform coefficient average the seven nonzero parity frequencies have **three different weights**. Their mean is $-7/128$. In the original problem the primary tuple, lattice and marks are coupled, so the uniform calculation cannot be substituted for their joint distribution.

## What remains to be shown

Sum (3) over the original primary tuples and patterns, divide by $B^4$ and use [the successive limits of the signed count](HesseFrequencies.md#the-remaining-signed-count). It would suffice to prove separately that the two resulting signed errors vanish. Only their sum has to vanish. The first tests one digit in each frequency coordinate while holding its lower bits fixed. The second tests a factor of eight in the counts under a single doubling of scale. This avoids assuming a specific distribution of all directions on the sphere.

One concrete next test is to fix the odd-determinant sector and study (5) for the three nonzero weights of $h$. Retain the equation $r\mid a w_1^3+b w_2^3+c w_3^3-3v w_1w_2w_3$ and the actual perpendicularity and multiplicity from [the integer frequency count](HesseFrequencies.md#the-remaining-signed-count). Uniformity in one variable with the others frozen can fail. One also has to control (6), the even determinants and the doubling term.

## Reproduce the checks

[Lean](DyadicMarks.lean) · [Python](check-dyadic-marks.py) · [Recorded output](DyadicMarksCheck.json) · [Unposted Activity draft](DyadicMarksActivity.txt)

Run **python -I -B check-dyadic-marks.py**. Besides the full odd-determinant table and Fourier transform, the program checks 20,480 point instances on five even determinants and 1,672 finite frequency tests in 292 groups. The group tests use integer polynomials modulo $X^{2^{E-1}}+1$ for the small periods $2^E$ with $E=1,2,3$.

For $q=(1,1,2,2)$ it also tests (3) with artificial weights on one nonzero representative of every residue of $\Gamma_5$ modulo four, using the line $(1,2,3)$. This is an algebra test with a separately chosen lattice. The integer outputs below multiply the total and each of the two terms by $7\cdot64$.

| Artificial weight | Total | Digit term | Doubling term |
|---|---:|---:|---:|
| Indicator of the zero residue modulo four | 196 | 0 | 196 |
| Indicator of the residue $(1,1,1)$ | 28 | 28 | 0 |
| $(w_1-2w_2+w_3)^2$ on the specified representatives | 56,448 | −4,928 | 61,376 |

Each term can vanish with the other still present. These tests establish neither behavior for the smooth arithmetic weights.
