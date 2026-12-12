# One more prime factor and the exact sign

I next [checked the actual divisors of 45,601 and isolated the remaining weighted discrepancy](DivisorSample.md).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For every prime $p\ge5$, a nonzero local Fourier sum forces one more factor of $p$ in the cubic than in the determinant.** If at least one frequency coordinate is a unit, the entire sum has a short formula. It has just two possible nonzero values, with opposite signs. This holds even if all four coefficients are divisible by the prime.

This is a written proof for review in the [comparison for the second moment at 3](HesseFrequencies.md#the-remaining-signed-count). [Seven Lean proofs](ExtraDigit.lean) and [four more](SlopeChart.lean) check the algebra. The local counting argument below has not been formalized. The new formula cancels on complete sets of last digits. I still need an estimate on the **actual divisors**, which can miss some digits. The second moment 6 and the [full odd-prime distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open.

I use the parametrization of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The starting point is [the full determinant restriction](NormSupport.md).

## Result and example

Work in $\mathcal O=\mathbb Z_p$ with valuation $\nu$, where $\nu(0)=+\infty$. A unit has valuation zero. A primitive vector has at least one unit coordinate. Write $\mathrm e_j(a)=\exp(2\pi i\,a/p^j)$ using the residue of $a$. Keep the **original**, unscaled coefficients $Q=(v,a,b,c)$ and put
$$
\begin{aligned}
m&=abc-v^3\ne0,\quad e=\nu(m),\\
C(w)&=a w_1^3+b w_2^3+c w_3^3-3v w_1w_2w_3,\qquad U=\nabla C/3,\\
V(w)&=\sum_{n\bmod p^{e+2}}P_{Q,p}(n)\,\mathrm e_{e+2}(w\cdot n).
\end{aligned}
$$
Here $P_{Q,p}$ is the [original local indicator](TernaryMark.md#inputs-and-local-rule), and $e$ can be zero.

For **every** frequency,
$$
\boxed{V(w)\ne0\quad\Longrightarrow\quad p^{e+1}\mid C(w).}
\tag{1}
$$
For **primitive** $w$ I get the exact formula
$$
\boxed{
V(w)=
\begin{cases}
p^{e+2}\left(1-p\,\mathbf1_{p^{e+2}\mid C(w)}\right)
   &p\nmid w_1w_2w_3,\quad p^{e+1}\mid C(w),\\
0 &\text{otherwise}.
\end{cases}}
\tag{2}
$$
In the nonzero case let $t$ be the minimum valuation of the coordinates of $U(w)$. The entire value comes from points $n$ of minimum valuation $t$. The sums over the other minimum valuations vanish separately.

For example, take $p=5$ and $Q=(0,1,1,1)$. The determinant is 1. At $w=(1,1,2)$ the cubic is 10 and the sum is **25**. At $w=(1,1,22)$ it is 10,650 and the sum is **−100**. Multiplying all coefficients by 5 makes $e=3$. Then $w=(1,1,z)$ gives a nonzero sum exactly when $z^3\equiv-2\bmod125$. It gives **3,125** unless the congruence holds modulo 625, in which case it gives **−12,500**.

## The last digit of the point

Use $n=(n_1,n_2,n_3)$ and $(Q_1,Q_2,Q_3)=(a,b,c)$ with cyclic indices $(i,j,l)$. Use the [polynomials, traces and identities (3)](NormSupport.md#remove-the-common-factor) evaluated at the unscaled tuple. In particular
$$
A_i=Q_i n_j n_l-v n_i^2,\qquad Y_i=A_i/m,\qquad D=F/m^4,\qquad
R=\nabla F/(6m^3).
$$
The row norms $Y_i$ and discriminant $D$ must be integral. The test requires $p^2\nmid D$. When $p\mid Y_i$ it requires $p\mid Q_i$ exactly when $p\mid D$, and if both hold then $\nu(Y_i)=1$.

At any point with integral norms and discriminant the following is a polynomial expansion in $h$, with integral coefficients in the higher terms,
$$
D(n+mh)=D(n)+6R\cdot h+\text{terms of degree at least two}.
\tag{3}
$$
For a unit determinant this follows directly. With a unit row it follows from [the integral trace expansion](NormSupport.md#imprimitive-points-with-a-nonunit-coefficient) and the square identity $Q_i^2 D=W_i^2-4Y_i^3$. In the remaining case remove $p^k$ from the tuple and the point as in [the earlier argument](NormSupport.md#remove-the-common-factor). With $m_0=m/p^{3k}$ the scaled point changes by $m_0 p^{2k}h$ and the scaled discriminant is $p^{2k}D$. The scaled determinant is a unit or some scaled row is a unit, so division back by $p^{2k}$ preserves integrality of all positive-degree terms. In particular $R$ is integral.

Suppose $w$ is primitive. Group the points modulo $p^{e+1}$. Starting from an accepted point, take the lifts $n+mp h$ with $h\bmod p$. All row tests are fixed once $D\bmod p$ is fixed. Indeed the $Y_i$ are fixed modulo $p$. If $p\mid Q_i,Y_i$ then $p\mid v n_i$ from $A_i=mY_i$, so that row is fixed modulo $p^2$.

The full sum of the phases over $h$ is zero. By (3) a nonzero group therefore requires $p\mid D$, primitive $R$, and $w$ parallel to $R$ modulo $p$. Otherwise all lifts pass or the sum over the excluded plane vanishes. In such a group **all $Y_i$ are units**. To see this suppose $p\mid Y_i$. The rule and [the square obstruction](NormSupport.md#remove-the-common-factor) give $\nu(Y_i)=\nu(Q_i)=1$. Then $p^2\mid W_i$ by $W_i^2=Q_i^2D+4Y_i^3$, and $p\mid n_i$ from $2n_i^3=Q_iG-mW_i$. In [the differentiated identity](NormSupport.md#a-normal-vector-to-the-discriminant)
$$
Q_i^2 R_j=W_i(Q_i B_j-2n_i^2\mathbf1_{i=j})-2Y_i^2\partial_j A_i
$$
the right side is divisible by $p^3$. This contradicts primitivity of $R$.

Such a group has a representative with **$D=0$ exactly**. Adjust one coordinate of $h$ at each successive power of $p$ using (3) and a unit component of $6R$. At this representative the excluded lifts are precisely a plane through zero in $h$. All $p^2$ phases on it agree. The group contributes
$$
-p^2\,\mathrm e_{e+2}(w\cdot n).
\tag{4}
$$
Here the representative itself is excluded because $D=0$. Its phase determines the sum over the other lifts.

## Recovering the tangent point

I parameterize all such exact zeros using triples $\xi$ of units on $C(\xi)=0$. Write $Z=1/(\xi_1\xi_2\xi_3)$. The formulas are
$$
\boxed{n=Z U(\xi),\qquad R(n)=2Z^2\xi,\qquad Y_i(n)=1/\xi_i^2.}
\tag{5}
$$

First take a zero with the three $Y_i$ units. Let $r_i=-W_i/(2Y_i)$, so $r_i^2=Y_i$ and $W_i=-2r_i^3$. The [two trace equations](SlopeChart.lean), after clearing denominators, give at $D=0$
$$
W_1W_2W_3=u^3,\qquad aW_2W_3+bW_1W_3+cW_1W_2=3v u^2 .
$$
They apply also when $v=0$. Since $u^2=4Y_1Y_2Y_3$, the square and cube of $-u/2$ agree with those of $r_1r_2r_3$. Thus $u=-2r_1r_2r_3$. Taking $\xi_i=1/r_i$ gives $C(\xi)=0$ from the second trace equation, and $v W_i=Q_i u+2n_i Y_i$ gives $n=ZU(\xi)$.

Conversely evaluate at $U(\xi)$ first, writing $\xi=(x,y,z)$. The [row and slope identities](ExtraDigit.lean) give
$$
Y_1=(yz)^2,\quad B_1=a x^4-2v x^2yz
$$
and their cyclic versions. The identities **recover** and **trace_row** give $W_1=-2(yz)^3$ and its cyclic versions. Since $C(\xi)=0$, at least one row coefficient is nonzero, so the square identity gives $D=0$ over $\mathbb Q_p$. For $R_1$ the differentiated identity using the first row reduces to **normal** when $a\ne0$. With the second row it reduces to **other** when $b\ne0$. Interchange the other two coordinates if necessary. These give $R_1=2(xyz)^3 x$ and cyclically. The formulas allow cancellation of a nonzero row over the field even when it is a nonunit. Scaling by $Z$ gives (5) since $R$ has degree five, $Y_i$ degree two and $W_i$ degree three. It also gives $W_i(n)=-2/\xi_i^3$. Thus the construction recovers $\xi$.

It follows already that a nonzero group needs all three frequency coordinates to be units, since $w$ is parallel to $\xi$ modulo $p$. We still have to sum the phases in (4).

## Group the directions by slope

Let $t=\min_i\nu(U_i(\xi))$. Formula (5) and $A_i(n)=mY_i(n)$ imply $2t\le e$, so $t$ is finite. The minimum valuation of $n$ is $t$. Multiplying $\xi$ by a unit scales $n$ by its inverse and preserves $t$.

Consider directions up to unit scaling. Partition the exact directions by their projective residue modulo $p^{t+1}$. This means that two unit triples agree after unit scaling modulo that power. The residue fixes $t$ by evaluation of $U$. I call each resulting set a chart.

**Different charts give disjoint groups modulo $p^{e+1}$ in $n$.** If two such points agree, they have the same $t$. Their norms agree modulo $p^{t+1}$ by the quadratic formula for $A_i$. Their traces $W_i$ agree modulo $p$ by [the trace expansion](NormSupport.md#imprimitive-points-with-a-nonunit-coefficient) with increment $mp h$. Hence the $r_i=-W_i/(2Y_i)$ agree modulo $p$, and their squares agree modulo $p^{t+1}$. Their sums are units because $p$ is odd. Dividing the difference of the squares by the sum shows that the $r_i$, hence the $\xi_i$, agree modulo $p^{t+1}$.

In a chart permute coordinates so the second component of $U$ has valuation $t$. Normalize the third coordinate of the direction and of the frequency to 1. This is legitimate for $w$ by scalar invariance of the sum, including each chart's contribution. Write the direction as $(x,y,1)$ with
$$
a x^3+b y^3+c-3vxy=0,\qquad A=a x^2-vy,\quad B=b y^2-vx .
$$
Thus $\nu(B)=t$ and $p^t\mid A$. Fix a center $(x_0,y_0,1)$ and put $h=p^{t+1}$. The chart is a graph
$$
x=x_0+h z,\qquad y=y(z),\qquad z\in\mathcal O,\quad y(z)\equiv y_0\bmod h .
$$
Indeed substitute $x=x_0+p^t X,\ y=y_0+p^t Y$ and divide the equation by $p^{2t}$. The constant vanishes, all coefficients are integral and the linear coefficient of $Y$ is a unit. Solving coefficient by coefficient gives a power series $Y(X)$ with integral coefficients and zero constant term. At $X=pz$ this converges, and uniqueness for $Y\in p\mathcal O$ follows by factoring the difference of the equations. The coefficient linear in that difference is a unit modulo $p$.

Write $l=dy/dx=-A/B$ for the slope, and $n_0=x l-y$ for the intercept with sign reversed. The normal vector with second coordinate one is $(-l,1,n_0)$ by Euler's identity. The key derivative is
$$
\frac{dl}{dx}
=-2\frac{axB^2+byA^2+vAB}{B^3}
=\frac{2mxy}{B^3}.
\tag{6}
$$
The [curvature identity](SlopeChart.lean) proves the last equality on the cubic. In particular the numerator after cancellation is a fixed determinant times a unit.

### Counting without repetition

Set
$$
D_0=e-2t+1,\qquad N=e+1-t=D_0+t .
$$
Here $D_0$ is a precision exponent, unrelated to the discriminant. By (6)
$$
\frac{dl}{dz}=p^{D_0} L(z),\qquad \frac{dn_0}{dz}=x\,\frac{dl}{dz},
\qquad
L(z)=\frac{2(m/p^e)xy}{(B/p^t)^3}.
\tag{7}
$$
The constant term of $L$ is a unit. Its coefficient of $z^j$ is divisible by $p^j$. Indeed $x,y,B/p^t$ are integral power series in $pz$, and $B/p^t$ has unit constant term.

It follows that $(l(z)-l(0))/p^{D_0}$ preserves the valuation of each difference and permutes residues modulo every power of $p$. Integrate the series termwise. The linear coefficient is a unit and the coefficient in degree $j\ge2$ has valuation at least $j-1-\nu(j)\ge1$, tending to infinity. Thus the difference of two values is the difference of the arguments times a unit. The same calculation for $n_0$ gives at least the same precision.

For each direction the scalar in (5) ranges over all unit multiples of $p^t$ when the normal has been normalized to second coordinate one. Consequently the distinct groups in the chart are represented exactly once by
$$
n=p^t b_0(-l(z),1,n_0(z)),\qquad
z\bmod p^t,\qquad b_0\in(\mathbb Z/p^N)^\times .
\tag{8}
$$
The second entry determines $b_0$ modulo $p^N$. The first then determines $z$ modulo $p^{N-D_0}=p^t$, and the third is already fixed at this precision. For $t=0$ the $z$ sum has one term.

## Evaluate the phases

Write the normalized frequency as $(w_1,w_2,1)$. Only charts agreeing with it modulo $p$ can contribute by (5). In those charts the phase in (4) is
$$
\mathrm e_{N+1}(b_0\phi(z)),\qquad
\phi=w_2-y+(x-w_1)l,\qquad
\phi'=(x-w_1)p^{D_0} L(z).
\tag{9}
$$
Here $\phi\equiv0\bmod p$, so the indicated precision of $b_0$ suffices.

If $r=\nu(x_0-w_1)\le t$, then $1\le r\le t$. Divide $\phi'$ by $p^{D_0+r}$. The remaining series has unit constant term and coefficient of degree $j$ divisible by $p^j$, since $h/p^r$ is a multiple of $p$. As above, $(\phi(z)-\phi(0))/p^{D_0+r}$ permutes residues. Thus summing over $z\bmod p^t$ gives zero. The character on the permuted variable has order $p^{t+1-r}$, between $p$ and $p^t$.

Otherwise take the center with $x_0=w_1$ and write $y_*=y(0)$. Then
$$
\phi'=p^{D_0+t+1} z L(z),\qquad
\phi(z)\equiv w_2-y_*\pmod {p^{N+1}} .
$$
For the congruence integrate as before. In degree $j\ge2$ the coefficient after removing $p^{N+1}$ has valuation at least $j-2-\nu(j)\ge0$ for $p\ge5$. The $z$ sum now contributes the factor $p^t$.

Summing (4) over the units $b_0$ in (8), by subtracting multiples of $p$ from all residues, gives
$$
-p^{t+2}\left(p^N\mathbf1_{p^{N+1}\mid w_2-y_*}
         -p^{N-1}\mathbf1_{p^N\mid w_2-y_*}\right).
\tag{10}
$$
For this to be nonzero, $w$ must agree with the chart modulo $p^{t+1}$ since $N\ge t+1$. In particular $t$ is exactly the minimum valuation of $U(w)$, and there can be at most one contributing chart. Factoring the difference of the cubic at $w_2$ and $y_*$ gives
$$
\nu(C(w))=t+\nu(w_2-y_*)
$$
there, since the factor is $3B(w_1,y_*)$ plus terms divisible by $p^{t+1}$.

Conversely suppose $w$ has unit coordinates and $p^{e+1}\mid C(w)$. Set $t=\min_i\nu(U_i(w))$. By [row](ExtraDigit.lean),
$$
A_1(U(w))=m(w_2w_3)^2-av w_1 C(w).
$$
The right side has valuation $e$, so $2t\le e$. Permute and normalize as before. With $x=w_1$, put $y=w_2+p^{t+1}z$ in the cubic and divide by $p^{2t+1}$. The constant term is integral, the linear coefficient is a unit and every higher coefficient is divisible by $p$. Solving one digit at a time gives a unique root $y_*$ in the specified class. This supplies the chart. Since $t+N=e+1$, equation (10) is exactly (2), including its sign and the claim on point valuations.

## Frequencies divisible by the prime

For (1) it remains to treat $w\in p\mathcal O^3$. If $e=0$ the result is immediate. For $e>0$ I give the additional steps to [the proof for the full determinant](NormSupport.md). In this section only, use the scaled notation from that proof. Write $Q=p^k q$, $n=p^k s$, $m=p^{3k}m_0$, $E=\nu(m_0)$ and $C=p^k C_q$. The desired conclusion becomes
$$
m_0 p^{2k+1}\mid C_q(w).
\tag{11}
$$

First take $k=0$.

* At a primitive point, [the scalar average](NormSupport.md#two-ways-to-force-a-zero-sum) gives $m_0p\mid s\cdot w$. Apply [the cubic factorization](NormSupport.md#primitive-points-and-the-unscaled-case) to $w/p$. This gives $m_0p^3\mid C_q(w)$.
* For imprimitive $s$ and $p\mid v$ we already have [the bound $E=2$](NormSupport.md#imprimitive-points-with-a-nonunit-coefficient), so $p\mid w$ suffices.
* In the [normalized cubic ring](NormSupport.md#a-cubic-ring-for-imprimitive-points-with-unit-coefficients) write $X$ for the point and $W$ for the dual element of the frequency. When $J=X^\#/m_0$ is primitive, use $XW=m_0 Z_1$ from the translation argument. The [transfer identity](NormSupport.md#transfer-to-the-frequency) gives $(NW)J=m_0 W Z_1^\#$, with $N$ now denoting the ring norm. Since $p\mid W$, we gain $m_0p\mid NW$. If $J$ is imprimitive, every row norm is divisible by $p$ and $D$ is a unit. In this part already $X\mapsto X(1+p h)$ preserves acceptance. Indeed $J$ stays imprimitive and $\eta=NX/m_0^2$ stays a unit, so $u$ and $D$ stay units by (7) and (3) of that proof. This partitions the points into cosets as before. We obtain $XW\in m_0p\mathcal R$, so $\eta NW=m_0 NZ_1$ gives $m_0p^3\mid NW$. In both parts the correction $(m_0/b)w_3^3$ respects (11). The two parts are invariant under the translations used for each.

Now take $k>0$. If $s$ is imprimitive and some row norm is a nonunit, the [earlier argument](NormSupport.md#when-k-is-positive-and-some-norm-is-a-nonunit) gives $k=1$, $p^2\mid w$ and $m_0p^3\mid NW$ already. This proves (11) in that case.

In all remaining cases use [the previous normal and translation argument](NormSupport.md#the-last-case-with-a-common-factor), including the simultaneous scalar average. Here $R$ denotes the normal in **scaled** variables and $U_q=\nabla C_q/3$. It gives, with $M_0=m_0p^{2k}$,
$$
\begin{aligned}
w&=\lambda R+p^k r,\qquad s\cdot R\equiv0,\quad U_q(R)\equiv\mu s\bmod M_0,\\
m_0p^k&\mid s\cdot r,\qquad m_0\mid C_q(r),\qquad m_0\mid 3R\cdot U_q(r).
\end{aligned}
$$
If $p\mid\lambda$ the [four terms in the cubic expansion](NormSupport.md#finish-the-cubic-expansion) all have the extra factor, using $3k\ge2k+1$ for the final term.

Otherwise $p\mid R$ since $p\mid w$. This forces $s$ primitive. Indeed in the imprimitive case all norms are units. Then $W_1$ is a unit by the square identity since the scaled discriminant is divisible by $p^2$. Equation (9) of the earlier proof in the normalized first row gives $R\equiv W_1 J\bmod p$ with $J$ primitive, impossible. Thus $s$ is primitive and $p\mid\mu$ from the congruence for $U_q(R)$. Write $U_q(R)=\mu s+M_0 h$. We get
$$
M_0 p\mid R\cdot U_q(R),\qquad m_0p^{k+1}\mid U_q(R)\cdot r .
$$
For the term quadratic in $r$, use $m_0\mid s\cdot(R/p)$ and $m_0\mid s\cdot r$. When $E>0$ apply the primitive-point factorization to $r+Z(R/p)$ as a polynomial in $Z$. Its linear coefficient shows $m_0p\mid 3R\cdot U_q(r)$. For $E=0$ this is immediate from $p\mid R$. These bounds give (11) term by term and complete (1).

## Which last digits cancel

Return to the original coefficients. In [the shortened frequency sum](NormSupport.md#the-remaining-sum) at fixed prime cutoff $H$ put
$$
P_H=\prod_{5\le p\le H}p ,
$$
over primes. Every nonzero summand now satisfies
$$
C(w)=P_H d\,m,\qquad d\in\mathbb Z .
$$
At each prime in this product where $w$ is primitive, all its coordinates must be units. The normalized local factor is
$$
\frac{V(w)}{p^{3(e+2)}}=p^{-2(e+2)}(1-p\,\mathbf1_{p\mid d}).
\tag{12}
$$
The formula places no sign condition on the other primes. In particular keep their actual transforms.

There is an exact consequence for [the earlier divisor character expansion](DivisorCharacters.md#the-character-expansion). Use shortened frequencies and write $m=sr$ with $s$ the signed small-prime part. Fix $s,v,a,b,w$ with $M=ab\ne0$. At a unit residue $r$ set $c_r=(sr+v^3)/M$ and give nonintegral choices weight zero. Use the product of the small-prime transforms as the coefficient, before restricting $r$ to actual divisors or applying the real weight.

Fix $5\le p\le H$ where $w$ is primitive. Write $f=\nu_p(M)$, $e=\nu_p(s)$. In this variable a sufficient local modulus is $p^{f+2}$ regardless of $e$. Indeed changing $r$ by $p^{f+2}$ preserves local integrality of $c_r$ and changes $c_r$ by a multiple of $p^{e+2}$. Thus (2) applies with the same value. For other primes take any sufficiently high fixed local precision, including the valuation of $M$ needed for division. For example one may take $p'^{\,\nu_{p'}(M)+4\nu_{p'}(s)+4}$ at each other small prime $p'$ by the original integer tests, and retain the part of $|M|$ supported above $H$ for integrality.

Hold all those other residues fixed. Take the $p$ lifts of one unit residue modulo $p^{f+1}$ to modulus $p^{f+2}$. If local integrality or the unit-coordinate requirement fails, the weights all vanish. Otherwise $c_r$ changes by $p^{e+1}$ times a unit per step, and so does $C(w)$, since the coefficient of $c_r$ is $w_3^3$. If $p^{e+1}\nmid C(w)$ they again all vanish. In the remaining case precisely one lift gives the negative value and the others the positive value. Their sum is zero.

Consequently in the multiplicative character expansion every surviving character needs the full power $p^{f+2}$ in its conductor at **every** such prime. A character that factors through $p^{f+1}$ is constant on these lifts, so its coefficient vanishes. This extends the [earlier sign argument at 2](DivisorCharacters.md#the-missing-constant-term) to all the indicated odd primes, including those dividing the determinant. The local factor at 2 still needs its own rule.

The construction varies one residue, with other residues fixed by the Chinese remainder theorem. It cannot force the divisors of the integer $F_1$ in [the actual search](NormSupport.md#the-remaining-sum) to sample those residues evenly. The real transform and the prime-by-prime line multiplicities also depend on the divisor. Controlling this weighted discrepancy in [the stated order of limits](HesseFrequencies.md#the-remaining-signed-count) remains the analytic problem.

## Reproduce the checks

[Unit case Lean file](ExtraDigit.lean) · [Trace and slope Lean file](SlopeChart.lean) · [Python program](check-extra-digit.py) · [Exact report](ExtraDigitCheck.json)

I posted [the first seven declarations](ExtraDigitActivity.txt) and [the next four](SlopeChartActivity.txt) as Atlascassiel. The [public Activity entries #2458704 and #2459670](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2456755) match those texts. I compiled both files with Lean 4.33.1 against the root import at FormalConjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The axiom reports list propext and Quot.sound, plus Classical.choice for **ratio**. These are algebraic lemmas, separate from a registry verdict.

Run **python -I -B check-extra-digit.py** with assertions enabled and [check-ternary-mark.py](check-ternary-mark.py) alongside it. The program checks the dependency digest. It uses only the standard library.

* For unit determinant there are 74,871,480 primitive frequency cases across the tested coefficient tuples. At 5 the program takes all 500 tuples in $\{0,1,2,3,4\}^4$ with determinant a unit. At 7, 11 and 13 it takes ten tuples each. It sums over scalar orbits of points by counting exact dot products. The representative tuples are a finite test.
* For positive valuations the 21 tables use selected coefficient tuples at 5 and 7 and fix the minimum point valuation $t$. They include 1,113,182,463 frequency classes counted across the tables. Each table uses modulus $p^{e+2-t}$ after removing $p^t$ from the point. The program checks (2) on primitive classes with the stated point valuation restriction, and checks (1) for all nonzero contributions including frequency lifts. It counts scalar orbits by solving the linear congruence for perpendicularity. It checks the first and second Fourier sums and compares 4,779 individual results with direct sums of the scalar orbit weights. The complete slower comparison over every direction exceeded five minutes. These sampled comparisons supplement the complete tables from the faster method.
* In 120 charts at 5, 7, 11 and 13 the determinant valuations reach 24. The tests cover 3,600 slope differences, 11,400 differences away from the center and 7,200 centered valuations. Separately 6,912 coefficient choices in 768 complete sets of last digits give zero signed total in each set. In 384 sets the prime divides both $M$ and $s$.

The counts use exact arithmetic and include multiplicity across different inputs. They test the formulas and leave the infinite arguments for independent review.
