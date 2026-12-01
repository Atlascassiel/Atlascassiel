# When does cubing return an ideal class to small norm?

Cubing an ideal class gives an exact test for order three. Its cube has least ideal norm one precisely when the cube is principal. I counted how often cubing lands at **each small norm**, including composite norms. After removing the returns forced by small ideal powers, the count at every fixed norm has the same leading term as the ordinary class count and a strictly negative correction. I also found a test using one continued-fraction convergent. On the genuine nonidentity returns to norm one I calculated the limiting law of the following digit. This gives a quantitative bound for the fraction of fields that can be missed by restricting that digit. [Original Cohen–Lenstra question](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier obstruction to using the norm of the input alone](PrincipalGenusLabels.md)

## A field you can check

Take the reduced quadratic form $[28,5,59]$ of discriminant $-6583$. Its least ideal has norm 28. The primitive ideal representing its cube has norm $n=28^3=21952$, with a basis $n,(285+\sqrt{-6583})/2$. The second basis element has norm $(285^2+6583)/4=21952$. It therefore generates the whole ideal. The original class has order three. This example will also identify a specific continued-fraction digit below. [Exact PARI/GP results](CubeNormReturnExamples.txt)

## Two terms at a specified norm

Let $D=-d<-4$ be fundamental. Write $G_d$ for its imaginary quadratic class group. For $g\in G_d$ take its reduced primitive integral ideal $I$ of least norm $a=\ell(g)$. Put $r=\gcd(a,d)$ and $s=a/r$. At a split prime a primitive ideal uses at most one of the two primes above it. At a ramified prime its exponent can only be one. Inert primes cannot divide it. Thus $I=RS$ with $R^2=(r)$ and $N(S)=s$. Its primitive cube $I^3/(r)=RS^3$ has norm $n(g)=rs^3$. The same calculation gives $RS^k$ for every positive odd $k$ after dividing $I^k$ by $(r)^{(k-1)/2}$.

For $j<\sqrt d/2$ use the following three counts. All three keep both orientations when the classes are distinct.

| Count | What is counted |
|---|---|
| $A_d(j)$ | Classes $g$ with $\ell(g)=j$ |
| $C_d(j)$ | Classes $g$ with $\ell(g^3)=j$ |
| $H_d(j)$ | Classes $g$ with $n(g)=j$ |

A primitive integral ideal of norm below $\sqrt d/2$ is the unique primitive ideal of such small norm in its class. Indeed, for two in the same class, $I_1\bar I_2$ is principal with norm below $d/4$. Every nonrational integer has norm at least $d/4$ since its imaginary coordinate is a nonzero multiple of $\sqrt d/2$. Hence $I_1$ is a rational multiple of $I_2$. Primitivity makes the two equal. A least ideal is primitive, so $A_d(j)$ counts exactly the primitive ideals of norm $j$. This also proves that every input counted by $H_d(j)$ contributes to $C_d(j)$.

Sum over the $N_X$ fields with $X<d\le2X$. Define three multiplicative functions $U,B,K$ with value one at 1. For $q$ prime, $e\ge1$, put $t=q^{-1/3}$ and $\Delta_q=(1+t)(1+t^2)+t^3(1+t)^2$. The local factors are

$$
\begin{aligned}
U(q^e)&=\frac{q+\mathbf1_{e=1}}{q+1},\\
B(q^e)&=\frac{q\mathbf1_{3\mid e}+\mathbf1_{e=1}}{q+1},\\
K(q^e)&=\frac{t(1+t)+(1+t^3)\mathbf1_{3\mid e}+t^3(1+t)^2\mathbf1_{e=1}}{\Delta_q}.
\end{aligned}
$$

Let $b>0$ be the absolute value of the dyadic secondary coefficient for the sum of $|G_d[3]|-1$,

$$
b=-\frac{8\sqrt3\,(2^{5/6}-1)\zeta(1/3)}{5\Gamma(2/3)^3}
 \prod_q\left(1-\frac{q^{1/3}+1}{q(q+1)}\right).
$$

For $1\le j<\sqrt X/2$ write $E_j=X^{2/3+\epsilon}\operatorname{rad}(j)^{2/3}$, where the radical is the product of distinct prime divisors. I obtain

$$
\begin{aligned}
\sum_d A_d(j)&=N_X U(j)+O_\epsilon(E_j),\\
\sum_d H_d(j)&=N_X B(j)+O_\epsilon(E_j),\\
\sum_d (C_d(j)-A_d(j))&=N_X B(j)-bX^{5/6}K(j)+O_\epsilon(E_j).
\end{aligned}\tag{1}
$$

The first two errors also satisfy the stronger quadratic-field counting estimate used below. In particular $\sum_d(C_d-H_d-A_d)(j)=-bX^{5/6}K(j)+O_\epsilon(E_j)$. All factors of $K$ are positive. At a prime square, the primary difference $C_d-A_d$ averages to zero in the limit and the secondary term is negative. At a prime cube, primitive split prime powers account for a primary difference of $q/(q+1)$ per field. At $j=1$, $C_d(1)=|G_d[3]|$, $A_d(1)=H_d(1)=1$, and (1) recovers the classical two-term count. If the class number is coprime to three, cubing permutes the classes and $C_d(j)=A_d(j)$ for every $j$ in that field.

### Proof of (1)

Let $T=|G_d[3]|=|G_d/G_d^3|$. A cube class has $T$ preimages. Finite character orthogonality expresses $T\mathbf1_{[L]\in G_d^3}$ as a sum over the characters of $G_d/G_d^3$. Sum over primitive ideals $L$ of norm $j$. The trivial character contributes $A_d(j)$. Each remaining inverse pair of characters corresponds, by Hasse, to one cubic field $F$ of discriminant $-d$. At each $q^e\parallel j$ the local sum for either character is the following real number $W_{q,e}(F)$.

| Splitting type of $q$ in $F$ | $111$ | $3$ | $21$ | Partially ramified |
|---|---:|---:|---:|---:|
| $W_{q,e}$ | $2$ | $2$ if $3\mid e$, else $-1$ | $0$ | $\mathbf1_{e=1}$ |

In the first two columns $q$ splits in the quadratic field, and the two prime ideal choices have inverse characters. The third column is inert in the quadratic field. In the last column the ramified quadratic ideal has order dividing two, so its order-three character is one. Total ramification in the cubic is absent at fundamental discriminant. Multiplication over primes proves the exact identity

$$
C_d(j)-A_d(j)=2\sum_{\operatorname{disc}(F)=-d}\prod_{q^e\parallel j} W_{q,e}(F). \tag{2}
$$

Bhargava, Taniguchi and Thorne count these cubic fields with local conditions. In the order of the table, the normalized primary masses are $q/[6(q+1)]$, $q/[3(q+1)]$, $q/[2(q+1)]$, $1/(q+1)$. The secondary numerators are $(1+t)^3/6$, $(1+t^3)/3$, $(1+t)(1+t^2)/2$, $t^3(1+t)^2$. They sum to $\Delta_q$. Taking the weighted sums in (2) gives $B$ and $K$ above. A specified splitting type costs at most $q^{2/3}$ in the uniform error. The number and absolute weights of terms in the expansion are bounded by a fixed constant to the number of prime factors of $j$. The factor is absorbed into $X^\epsilon$. The unrestricted primary coefficient is $3/\pi^2$, and $N_X=3X/\pi^2+O(\sqrt X)$. [Bhargava–Taniguchi–Thorne, Theorems 1.2–1.3 and Table 1](https://arxiv.org/pdf/2107.12819#page=3)

For $A_d(j)$ the quadratic prime must be split, with two choices, or ramified with $e=1$, with one choice. For $H_d(j)$ a split prime also requires $3\mid e$. Each permitted combination determines a primitive input ideal of norm $rs\le j$, so that input already has least norm. Quadratic split, inert and ramified local masses are $q/[2(q+1)]$, $q/[2(q+1)]$, $1/(q+1)$, including $q=2$. Applying the quadratic counting formula gives the first two estimates. Each prime factor of $K(j)$ is at least a fixed positive multiple of $q^{-1/3}$, so $K(j)\gg_\epsilon j^{-1/3-\epsilon}$. Therefore the negative term dominates its error uniformly for $j\le X^{1/6-\delta}$ with any fixed $\delta>0$. [Bhargava–Taniguchi–Thorne, Proposition 4.2](https://arxiv.org/pdf/2107.12819#page=16)

## A growing range of norms

For $J<\sqrt X/2$, removing all forced returns through $J$ keeps exactly the classes with $n(g)>J$ and $\ell(g^3)\le J$. For $J\to\infty$ with $J\le X^{1/6-\delta}$ I obtain

$$
\sum_d\left(\#\{g:n(g)>J,\ \ell(g^3)\le J\}
        -\#\{g:\ell(g)\le J\}\right)
=-\tfrac32 b\,L(2/3)X^{5/6}J^{2/3}(1+o(1)). \tag{3}
$$

Here $L(s)=\prod_q(1-q^{-s-1/3})(1+\sum_{e\ge1}K(q^e)q^{-es})$. This Euler product and its coefficient series converge absolutely for $\Re s>1/3$. Indeed $K(q)-t=-t^5(1+t)/\Delta_q$, $K(q^2)=O(t)$, and $K(q^e)=O(1)$ uniformly. Thus the local contribution above degree zero is summably small in that half-plane. Each factor is positive at $s=2/3$, giving $L(2/3)>0$. Convolving the coefficients of $L(s)$ with $m^{-1/3}$ gives

$$
\sum_{j\le J}K(j)=\tfrac32 L(2/3)J^{2/3}+O_\epsilon(J^{1/3+\epsilon}).
$$

This follows by summing $\sum_{m\le x}m^{-1/3}=\tfrac32 x^{2/3}+O(1)$ and bounding the coefficient sum and tail using absolute convergence at $1/3+\epsilon$. The accumulated error in (1) is $O_\epsilon(X^{2/3+\epsilon}J^{5/3})$. Dividing by $X^{5/6}J^{2/3}$ proves (3).

## Finding the least norm from one convergent

Fix a cutoff $1\le M<\sqrt d/4$. Take the primitive odd power ideal of norm $n=rs^k$. If $n\le M$, its least norm is $n$. Otherwise write it with the integral basis $n,(B+\sqrt{-d})/2$ for $0\le B<2n$. Put $V=\lfloor2\sqrt{nM/d}\rfloor$. If $V=0$, there is no return of norm at most $M$. Otherwise take the **last regular continued-fraction convergent** $m/v$ of $B/(2n)$ with denominator $v\le V$, including a terminal rational. Calculate the integer

$$
F(m,v)=\frac{(Bv-2nm)^2+dv^2}{4n}.
$$

If $F(m,v)\le M$, it is the least norm of the powered class. If $F(m,v)>M$, the least norm exceeds $M$. For the principal test $M=1$, $d>16$, the single comparison $|Bv-2nm|\le2\sqrt n$ suffices. It gives $0<F\le2$, with equality at 2 requiring the nonsquare $d$ to be a rational square.

To prove the test, a primitive lattice vector $\alpha$ in the ideal $J$ represents the primitive integral ideal $(\alpha)J^{-1}$ in the inverse class, of norm $N(\alpha)/n=F$. Conversely all primitive ideals in that class arise from primitive vectors. Conjugation preserves the least norm. A genuine return must have $1\le v\le V$ after a sign choice, since $v=0$ gives at least $n>M$. Its error obeys $|vB/(2n)-m|\le\sqrt{M/n}$. The last eligible convergent minimizes this error among all allowed positive denominators. For a nonterminal convergent, expand any competing numerator-denominator vector in the unimodular basis of it and its successor. A nonzero successor coefficient and a positive denominator below the successor's force the two nonzero coefficients to have opposite signs. The two signed convergent errors have opposite signs, so the absolute error is at least that of the first vector. For a terminal convergent the error is zero. The integer determinant of a genuine small vector and the minimizing vector has absolute value at most $2V\sqrt{M/n}\le4M/\sqrt d<1$. It vanishes. Both vectors are primitive and have positive denominator, so they coincide. This proves necessity and sufficiency.

## Which fields can a digit cutoff miss?

For each inverse pair of nonidentity order-three classes choose the reduced form $[a,b,c]$ with $0<b<a<c$. In the principal test write $x=Bv-2nm$ and let $h$ be the **next** continued-fraction digit. The convergent cannot be terminal. Indeed $x=0$ would make the primitive generator purely imaginary and its ideal invariant under conjugation. In $RS^3$ this would force $S=1$ by prime ideal factorization. The input class would have order dividing two. For the same reason $v>0$. With $\cos\theta=x/(2\sqrt n)$ and $\sin\theta=v\sqrt d/(2\sqrt n)$, the complete-quotient identity gives

$$
0\ \le\ \frac{2n}{v|x|}-h\ <2,\qquad
\frac{2n}{v|x|}=\frac{\sqrt d}{|\sin(2\theta)|}.
$$

For the first inequality, the exact reciprocal approximation error is the next complete quotient plus the previous convergent denominator divided by $v$. Taking the integer part of the complete quotient gives $h$. In the example $\xi=285/43904$, $m/v=0/1$, $h=154$, and the reciprocal error is $43904/285$.

Under the uniform measure on inverse pairs in $X<d\le2X$, the generator angle is asymptotically uniform on $(0,\pi)$, up to the reflection that changes the sign of the real coordinate. Passing to the primitive generator divides both coordinates by $r$ and preserves $|\sin(2\theta)|$. Hence for fixed $t\ge1$,

$$
\lim_{X\to\infty}\Pr_{\rm pairs}(h>t\sqrt d)=\frac{2}{\pi}\arcsin(1/t).
$$

The error of at most $2/\sqrt d$ after rescaling does not change this continuous limiting distribution. The input is the angular count from integral cubic forms and its proof by compact exhaustion. [Generator-angle counting argument and attribution](CubicHessianDistribution.md#distribution-of-a-mark) · [Bhargava–Varma's cubic correspondence](https://arxiv.org/abs/1401.5875)

In a field of 3-rank at least $u\ge1$, keeping more than $(3^{u-1}-1)/2$ pairs certifies rank at least $u$. If the test misses such a field, at least $3^{u-1}$ pairs were removed. The mean total number of pairs per field tends to $1/2$. Thus the upper limiting fraction of **all fields** missed by the restriction $h\le t\sqrt d$ is at most

$$
\frac{\arcsin(1/t)}{\pi\,3^{u-1}}.
$$

The same bound holds for a cumulative discriminant cutoff by summing dyadic intervals. In the 158,130-field sample, $t=4$ missed six of the 1,549 fields of rank at least two. At $t=8$ it detected all 1,549, while missing 2,853 fields of positive rank. The density *inside* a fixed digit window still requires information about simultaneous returns to norm one within one field. Counting all returns with multiplicity supplies only the first moment. For the trivial group at three, the exact missing limit can also be written as the mean of the excess number of inverse pairs per field. [Precise remaining limit](QuotientResidueTests.md#what-remains-at-three)

**Two counterexamples to an exact fixed cutoff.** In the next interval the rank-two field of discriminant $-787355$ has four inverse pairs with following digits $168719,3551,8895,8452$. Only 3551 is at most $8\sqrt{787355}$. The larger cutoff $16\sqrt d$ also misses a rank-two field. At $d=12966639$ its four digits are $281894,61215,76767,3922$ and only 3922 qualifies. Each field actually has four pairs. An independent class-group computation and a complete enumeration of reduced forms check both cases. [Forms, invariant factors and digit certificates](CubeNormReturnExamples.txt)

### A power-saving bound for large digits

For every $T\ge2$, the number of inverse pairs in $X<d\le2X$ discarded by the restriction $h\le T\sqrt d$ is

$$
\ll_\epsilon X^\epsilon\bigl(X/T+X^{3/4}\bigr). \tag{4}
$$

Consequently the restricted pair count retains the full negative $X^{5/6}$ coefficient as soon as $T\ge X^{1/6+\delta}$ for fixed $\delta>0$. The count of qualifying fields of any fixed minimum rank changes by $o(X^{5/6})$ when the corresponding pair threshold is applied. The same holds for the sum of the excess number of pairs in each field, since deleting one pair changes that excess by at most one. This gives control at the scale of the secondary term for a growing digit cutoff.

For the proof fix $a$ and $r\mid a$, so $n=a^3/r^2$. Each principal primitive cube gives a generator $(x+v\sqrt{-d})/2$ with

$$
x^2+dv^2=4n,\qquad v>0,\qquad \gcd(v,n)=1.
$$

Indeed the generator is primitive as an element of the quadratic order because its ideal is primitive. At an odd prime dividing both $n$ and $v$ the norm equation would give $p\mid x$, contradicting primitivity. At two, writing the element as $z+v\omega$ in an integral basis shows that even $v$ forces odd $z$, and then the norm is odd. Thus $x^2\equiv4n\bmod v^2$ has $O_\epsilon(X^\epsilon)$ possible residues for $x$. Each odd prime power gives at most two roots of the unit square congruence. The factor at two gives at most eight roots by removing the factor four. For fixed $a,r,v,|x|$ the equation determines $d$; at most $2^{\omega(a)}$ primitive ideals of norm $a$ can contribute there.

The condition on $h$ gives $v|x|<2n/(T\sqrt d)$. First suppose $|x|\ge\sqrt{2n}$. Then $v\ll\sqrt{n/X}/T$. For fixed $v$ the dyadic interval for $d$ cuts out an interval for $|x|$ of length $O(Xv^2/\sqrt n)$, by taking the difference of squares on this branch. Counting the permitted residues modulo $v^2$ costs $O_\epsilon(X^\epsilon(1+X/\sqrt n))$ for each $v$. Multiplying by the number of possible $v$ gives $O_\epsilon(X^{1/2+\epsilon}/T)$ since $n\ll X^{3/2}$.

Otherwise $v\asymp\sqrt{n/X}$ and $|x|\ll\sqrt n/T$. Counting the residues in this interval costs $O_\epsilon(X^\epsilon(1+X/(T\sqrt n)))$ for each $v$. This gives $O_\epsilon(X^\epsilon(\sqrt{n/X}+\sqrt X/T))$ for fixed $a,r$. Finally $a\le\sqrt{2X/3}$, $r$ has at most $O_\epsilon(X^\epsilon)$ choices, and $\sum_{a\ll\sqrt X}a^{3/2}/\sqrt X\ll X^{3/4}$. Include the possible ideal multiplicity and shrink the intermediate epsilons to obtain (4). This argument treats the actual primitive generator in every field, including ramification at two.

## Checks and credit

A separate family makes all four digits of an order-nine subgroup exceed $\sqrt d\,(\log X)^{1/3}$ together. I counted distinct fields in that family and obtained a joint law for the four normalized digits. [Four simultaneous large digits](FourLargeCubeDigits.md)

Three disjoint discriminant intervals gave 26,133 quadratic fields and 3,271,774 oriented classes. The reduced-form cubing calculation agreed **field by field, at every norm tested**, with a separate enumeration using 10,701 cubic fields and their prime splitting. The ordinary and forced counts also agreed with independent products of local factors. The three observed cumulative differences in (3) were $-2263,-12556,-59155$. A separate PARI/GP comparison checked the one-convergent criterion 3,699 times at powers 3, 5 and 9, including 1,732 returns with nonzero imaginary coordinate. The following digit and generator identities were checked independently in Python for 67,151 inverse pairs. [PARI/GP code](check-cube-norm-returns.gp) · [Raw counts](CubeNormReturnExamples.txt) · [Digit checks](check-cube-return-digits.py) · [Digit results](CubeReturnDigitExamples.txt)

Syxtek (GitHub **Atlascassiel**), working with Codex. The field correspondence is due to Hasse. The mean and secondary term use the work of Davenport–Heilbronn and Bhargava–Taniguchi–Thorne. The coefficient parametrization uses Bhargava–Varma. The finite group fibre count, ideal norm, determinant, local-factor cancellation and digit identities have separate Lean proofs. The counting and limiting arguments are given above as written proofs. [Lean source](CubeNormReturns.lean)
