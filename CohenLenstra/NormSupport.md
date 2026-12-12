# The full determinant divides the frequency cubic

I next [obtained one more factor of each prime above 3 and computed the exact sign for primitive frequencies](ExtraDigit.md).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**Every nonzero summand in the [signed comparison at 3](TernaryMark.md#the-change-to-the-signed-sum) satisfies the cubic congruence modulo the entire determinant.** This includes 2, all exponents and points with an arbitrary common factor. It removes the outstanding divisor in [the fourth-power bound](FourthPower.md). The [signed weights still have to cancel](#the-remaining-sum).

This is a written proof for independent review. I proved [seven algebraic results in Lean](NormSupport.lean) and posted them to [Activity #2456755](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2454335). The case analysis and Fourier argument below are on paper. The [finite checks](NormSupportCheck.json) include a counterexample to a tempting shortcut. The second moment 6 at 3 and the [full distribution for every odd prime](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open. I use the parametrization of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf).

## Why the first approach failed

The [earlier Lean proof](CubicSupport.md) gives a sufficient condition for unit inputs. I tried to deduce its three quadratic congruences from a nonzero local sum. Take
$$
Q=(1,1,1,487),\qquad p=3,\qquad w=(1,1,10).
$$
The determinant is $486=2\cdot3^5$. All three entries $Q_i w_i^2-Q_0w_jw_l$ are **18 modulo 27**. Yet the complete local sum is **729**. The cubic is $486972=2004\cdot243$, as required by the weaker conclusion below.

| Minimum valuation of the point coordinates | Accepted points modulo 729 | Signed sum |
|---|---:|---:|
| 0 | 8,748 | 0 |
| 1 | 7,290 | 0 |
| 2 | 18,954 | 729 |
| At least 3 | 0 | 0 |

To check the table, first solve $yz=x^2\bmod243$. This leaves 2,066,715 candidates. Apply the original rule to the three numerators and the discriminant. For each row, count points with phase index $i=x+y+10z\bmod729$. Use these counts as coefficients of a polynomial. Its remainder modulo $1+X^{243}+X^{486}$ is constant, equal to the last column. This works because the phase uses a primitive 729th root of unity. The [program](check-norm-support.py) uses only integer arithmetic for this enumeration.

## Local statement

Work in $\mathcal O=\mathbb Z_p$, the ring of $p$-adic integers. Write $\nu$ for the valuation, with $\nu(0)=+\infty$. A unit has valuation zero. Call a vector primitive if at least one coordinate is a unit. Divisibility of a vector means divisibility of all entries. Use $(i,j,l)$ cyclically in $(1,2,3)$.

Take $Q=(Q_0,Q_1,Q_2,Q_3)$ integral with $\Delta=Q_1Q_2Q_3-Q_0^3\ne0$. Let $e=\nu(\Delta)>0$, $\ell=1$ at 3 and $\ell=2$ elsewhere. With $L=p^{e+\ell}$ set
$$
\begin{aligned}
C_Q(w)&=\sum_{i=1}^3 Q_i w_i^3-3Q_0 w_1w_2w_3,\\
V_p(w)&=\sum_{n\bmod L}P_{Q,p}(n)\exp(2\pi i\, w\cdot n/L).
\end{aligned}
$$
Here the indicator $P_{Q,p}$ uses [the original local rule](TernaryMark.md#inputs-and-local-rule). Write $D_*$ for the original signed discriminant.

* Require integral row norms $Y_i$ and integral $D_*$. For odd $p$ require $p^2\nmid D_*$. At 2 require $D_*\equiv1\bmod4$ or $D_*\equiv8,12\bmod16$.
* Whenever $p\mid Y_i$, require $p\mid Q_i$ exactly when $p\mid D_*$. When both hold require $\nu(Y_i)=1$.

I claim
$$
\boxed{V_p(w)\ne0\quad\Longrightarrow\quad p^e\mid C_Q(w).}
\tag{1}
$$
This is a necessary condition. The converse need not hold.

## Remove the common factor

Let $k$ be the minimum valuation of the four entries of $Q$. Put
$$
Q=p^k q,\quad q=(v,a,b,c),\quad m=abc-v^3,\quad E=\nu(m)=e-3k .
$$
At an accepted point $n=p^k s$ by [the integral square argument](TernaryMark.md#an-integral-square). Write $s=(x,y,z)$ and $(q_1,q_2,q_3)=(a,b,c)$. The formulas in these variables are
$$
\begin{aligned}
A_i&=q_i s_j s_l-v s_i^2,\qquad Y_i=A_i/m,\\
g&=bcx^3+acy^3+abz^3-3v^2xyz,\\
T&=cx^3y^3+bx^3z^3+ay^3z^3-3v(xyz)^2,\\
F&=g^2-4mT,\qquad D=F/m^4=p^{2k} D_*.
\end{aligned}
$$
In particular $Y_i$ is unchanged. The original row test uses $Q_i=p^k q_i$. The new phase has denominator $p^{E+2k+\ell}$. The target is
$$
m p^{2k}\mid C_q(w).
\tag{2}
$$

The same [integrality argument](TernaryMark.md#an-integral-square) applies to the scaled tuple, since it only needs integral norms and $D$. Thus the following quantities are integral, including at 2,
$$
G=g/m,\quad u=(vG-2xyz)/m,\quad W_i=(q_i G-2s_i^3)/m,\quad
B_i=(q_jq_l s_i^2-v^2s_js_l)/m .
$$
We will use [the trace identities](RankTwoReconstruction.md#reconstruct-the-generators) and their consequences
$$
\begin{aligned}
W_i^2&=q_i^2D+4Y_i^3,\qquad u^2=v^2D+4Y_1Y_2Y_3,\\
vW_i&=q_i u+2s_iY_i,\qquad v B_i=s_js_l-q_jq_lY_i,\\
q_i^2Y_jY_l&=v^2Y_i^2-s_i^2Y_i-s_i q_i u,\\
2B_i^2&=s_i(q_l W_j+q_j W_l)+2v^2Y_jY_l .
\end{aligned}
\tag{3}
$$
Each follows by substitution after clearing denominators.

One consequence is that **$p^2\mid Q_i$ forces $Y_i$ to be a unit**. Otherwise the test gives $\nu(Y_i)=1$ and $p\mid D_*$. In $W_i^2=Q_i^2D_*+4Y_i^3$ the right side has valuation 3 at odd primes or 5 at 2, since even $D_*$ is divisible by 4. A square cannot have either valuation.

## Two ways to force a zero sum

Scalar units preserve acceptance. The norms scale by squares and the discriminant by sixth powers. Both tests at 2 are preserved. Averaging a character over units modulo $p^d$ gives zero unless its phase numerator is divisible by $p^{d-1}$. This follows by subtracting the sum over multiples of $p$ from the sum over all scalars. We may therefore use
$$
m p^{2k+\ell-1}\mid s\cdot w.
\tag{4}
$$

We will also use translations. The sum on an accepted set invariant under a subgroup of translations vanishes unless the character is trivial on that subgroup. We can use this together with (4) even for subgroups depending on $s$. Partition the points into groups carried to one another by scalar units. Choose an orbit of groups with nonzero total. The scalar average gives a point satisfying (4) in that orbit. Carry it by a unit into a group whose sum is nonzero. The point still satisfies (4). This is [the same simultaneous choice](CubeLifts.md#two-constraints-on-the-same-point) as in the prime cube case.

## Primitive points and the unscaled case

For primitive $s$ and $E>0$ there is a unit $\gamma$ such that
$$
q_i\gamma\equiv s_i^3,\qquad v\gamma\equiv xyz\pmod m .
\tag{5}
$$
At odd primes use $G/2$. At 2 some $q_i$ is a unit, since $q$ is primitive and $m$ is even. Thus $G$ is even by the equation for $W_i$. By (3), $W_i\equiv q_iD$ and $u\equiv vD\bmod2$. Take $\gamma=(G-mD)/2$. In both cases a unit coordinate of $s$ proves $\gamma$ is a unit.

Consequently, for any vector $r$ with $m\mid s\cdot r$ we have
$$
\gamma C_q(r)\equiv\sum_i(s_i r_i)^3-3\prod_i(s_i r_i)\equiv0\pmod m.
\tag{6}
$$
The last polynomial has factor $\sum_i s_i r_i$. This works also for vectors of polynomials. It proves (2) for primitive $s$ when $k=0$ by (4). We reuse (6) when $k>0$.

## Imprimitive points with a nonunit coefficient

Assume $p\mid s$. If $E=0$ then $k>0$ and all $Y_i$ are multiples of $p^2$, impossible by the row tests. Thus $E>0$. First suppose $p\mid v$. At least one of $a,b,c$ is a unit and at least one is a nonunit.

If only $q_i$ is a nonunit, $vB_i=s_js_l-q_jq_lY_i$ forces $p\mid Y_i$. Hence $\nu(Q_i)=1$ and $k=0$. Now $E=1$ but $p^3\mid A_i$, contradicting $\nu(Y_i)=1$.

If $q_i$ is a unit and $q_j,q_l$ are nonunits, (3) gives $p\mid u$ from $vW_i$. The identity for $q_i^2Y_jY_l$ gives $p^2\mid Y_jY_l$. Any positive valuation among these two norms must equal one. Thus both have valuation one, both corresponding original coefficients have valuation one and $p\mid D_*$. This gives $k=0$, $E=2$. By the last identity in (3), $p\mid B$ in every coordinate. At 2 use that all traces $W_i$ are even.

Now translate $s$ by $m\tau$, where $\tau=p^{\ell-1}h$ and $h$ is arbitrary. The changes in $Y$ are multiples of $p^\ell$. At 3 the nonunit rows gain a further factor of 3, since both their coefficient and $v$ are multiples of 3. For the traces use [the expansion](TernaryMark.md#varying-one-coordinate)
$$
\begin{aligned}
G(s+m\tau)-G(s)
 &=3m B\cdot\tau+3m\sum_i(q_j q_l s_i\tau_i^2-v^2s_i\tau_j\tau_l)+m^2g(\tau),\\
W_i(s+m\tau)-W_i(s)
 &=q_i\,\frac{G(s+m\tau)-G(s)}m
   -2(3s_i^2\tau_i+3m s_i\tau_i^2+m^2\tau_i^3).
\end{aligned}
$$
Every change in $W_i$ is divisible by $p^2$. The unit row in (3) fixes $D$ modulo $p^2$ at odd primes, using the cube of $Y_i$ at 3. At 2 the even trace and the change divisible by 4 fix $D$ modulo 16. This preserves acceptance. Translation therefore forces $p\mid w$, enough for (2) since $E=2$.

## A cubic ring for imprimitive points with unit coefficients

For the rest of the imprimitive cases $E>0$ and $v$ is a unit, so $a,b,c$ are units. Normalize to
$$
q=(1,1,b,c),\qquad m=bc-1.
$$
Indeed first divide $q$ by $v$. Next put $s_i=t_i z_i$, $U=t_1t_2t_3$, $t=(1,1,v/a)$ using the old $v,a$. The new row coefficients are $(q_i/v)U/t_i^3$, the new frequency is $(t_iw_i)_i$ and its cubic is $U/v$ times the old cubic. The determinant changes by $v^{-3}$. The norms change by units and the discriminant by a unit square, preserving even the conditions at 2. See [the diagonal change](FourthPower.md#the-count-at-three). We reuse $s,w,q,m$ in the new variables.

Use the free rank-three ring $\mathcal R=\mathcal O[\theta]/(\theta^3-b)$. The element $\theta$ is invertible. Represent points and frequencies in dual bases,
$$
X=x+y\theta^{-1}+z\theta,\qquad W=w_1+w_2\theta+w_3\theta^{-1}.
$$
The constant coefficient of $XW$ is $s\cdot w$. Thus a frequency pairing to zero modulo $m$ with all of $X\mathcal R$ satisfies $XW\in m\mathcal R$, by testing the three basis vectors.

Write $N$ for the determinant of multiplication and $X^\#$ for the adjugate element. In particular
$$
\begin{aligned}
NX&=x^3+y^3/b+bz^3-3xyz,\qquad C_q(w)=NW+(m/b)w_3^3,\\
J&=X^\#/m=J_1+J_2\theta+J_3\theta^{-1},\\
(J_1,J_2,J_3)&=(x^2-yz,\ y^2/b-xz,\ bz^2-xy)/m,\\
(Y_1,Y_2,Y_3)&=(-J_1,-bJ_2,(xy-J_3)/b),\\
\eta&=NX/m^2=u-xJ_1-yJ_2 .
\end{aligned}
\tag{7}
$$
So $J$ and $\eta$ are integral. The identities $XX^\#=NX$, $(XW)^\#=X^\#W^\#$ and $(X^\#)^\#=(NX)X$ follow by multiplication. In particular $J^\#=\eta X$. The derivative of $N$ at $X$ along $h$ is three times the constant coefficient of $X^\#h$. These polynomial formulas also work at 3 and in rings with zero divisors.

### Transfer to the frequency

If $XW=mZ$, then
$$
\boxed{(NW)J=mW Z^\#,\qquad \eta\,NW=m NZ.}
\tag{8}
$$
For the first equation compute $W(XW)^\#$ in two ways and cancel $m$. For the second take norms and cancel $m^2$. Thus $m\mid NW$ if **either** $J$ is primitive **or** $\eta$ is a unit. In the first case use a unit coordinate of $J$. These are the two implications formalized in [support and support_norm](NormSupport.lean), using the basis $1,\theta,\theta^2$. The cancellations occur over the coefficient domain. No assumption that $\mathcal R$ is a field is needed.

### When k is zero

Translate $X$ by $p^\ell Xh$ for arbitrary $h\in\mathcal R$. The element $d=1+p^\ell h$ is a unit by the geometric series. Hence each point of the coset $X+p^\ell X\mathcal R$ gives the same coset. We have
$$
X\mapsto Xd,\qquad J\mapsto Jd^\#,\qquad \eta\mapsto\eta Nd.
$$
The norms are fixed modulo $p^\ell$. The quantity $u$ is fixed modulo $p^2$ by (7). At 3 use $N(1+3h)\equiv1\bmod9$ by the derivative formula, and $p\mid x,y$ in the other terms. Thus $W_1=u+2xY_1$ is fixed modulo $p^2$. Its square minus $4Y_1^3$ preserves the discriminant test, using the even trace for even $D$ at 2 and the cube at 3. The row coefficients are units, so this also preserves the row tests.

A nonzero sum on such a coset requires $XW\in m\mathcal R$. If $J$ is imprimitive, all $Y_i$ are divisible by $p$. The row test then forces $D$ to be a unit, whence $u$ is a unit by (3), and so is $\eta$. Thus (8) and (7) give (2) in both cases.

### When k is positive and some norm is a nonunit

The original tests force $p\mid D_*$, $k=1$ and valuation one for that norm. Its trace is divisible by $p$ by (3), and by 4 at 2. Since $v=1$ and $p\mid s$, the same divisibilities pass first to $u$, then to every $W_i$. Equation (3) now forces all norms to be nonunits and hence to have valuation one. From $u^2=D+4Y_1Y_2Y_3$ we have $p^2\mid u$ also for odd primes. Consequently $J$ has minimum valuation one and $p^2\mid\eta$.

Two translation groups preserve this case.

* For $s\mapsto s+mp^\ell h$, the norms change by multiples of $p^{\ell+1}$. In $u=(G-2xyz)/m$ the linear coefficient in $\tau=p^\ell h$ is $3B_i-2s_js_l$ in coordinate $i$, divisible by $p$ by (3). The higher terms are integral by the expansion above. Therefore $u$ changes by a multiple of $p^2$ at odd primes and of 8 at 2.
* For $X\mapsto X(1+p^\ell h)$, $J$ is fixed modulo $p^{\ell+1}$ and $\eta$ modulo $p^{\ell+2}$. Hence $Y$ is fixed modulo $p^{\ell+1}$ and $u$ modulo $p^{\ell+2}$.

In either case $D=u^2-4Y_1Y_2Y_3$ retains valuation 3 at odd primes and stays fixed modulo 64 at 2. This preserves the test after division by $p^2$. Each group can be used separately on this entire part of the sum. Thus $p^2\mid w$ and $XW\in mp^2\mathcal R$ for some accepted point. In (8) use $Z\in p^2\mathcal R$ to obtain $mp^4\mid(NW)J$, so $mp^3\mid NW$. The correction $(m/b)w_3^3$ also vanishes modulo $mp^2$. This proves (2).

## The last case with a common factor

We have $k>0$. Either $s$ is primitive with arbitrary $q$, or $p\mid s$ in the normalized ring case with **all** $Y_i$ units. Put $t=\min_i\nu(s_i)$, so $t=0$ in the primitive case. When $t>0$, (7) gives a primitive $J$ and $E\ge2t$ from $X^\#=mJ$. In particular $t$ is finite.

We need two different precisions. The translation step must keep the norms fixed far enough to preserve the row tests. Within each group the discriminant test will then depend on just one linear expression.

### A normal vector to the discriminant

Write $R=\nabla_s F/(6m^3)$ with the gradient in the three point coordinates. The polynomial $\nabla_s F/6$ is integral. For $E=0$ this gives integral $R$ directly. At 2, $4\mid D$ implies $g$ is even. Both $\nabla_s g$ and $\nabla_s T$ have a factor of 3. Differentiating $g^2-4mT$ therefore gives even $R$ at 2. For $E>0$ use any unit row $q_i$, which exists since $q$ is primitive. The [differentiated trace identity](CubeLifts.md#the-last-digit-after-division) gives
$$
q_i^2 R_j=W_i(q_i B_j-2s_i^2\mathbf1_{i=j})-2Y_i^2\,\partial_j A_i.
\tag{9}
$$
This gives integral $R$ and even $R$ at 2 since $W_i$ is even there.

Separate the two discriminant classes at 2. Define
$$
H=\begin{cases}
R & p\text{ odd},\\
R/2 & p=2,\ D_*\text{ even},\\
2R & p=2,\ D_*\text{ odd}.
\end{cases}
\qquad U_i(h)=q_i h_i^2-v h_jh_l,\qquad M=mp^{2k}.
$$
I claim that for some $\mu\in\mathcal O$,
$$
s\cdot H\equiv0,\qquad U(H)\equiv\mu s\pmod M .
\tag{10}
$$
Indeed [Euler's identity and the tangent identity](CubeLifts.md#the-tangent-identity) give
$$
s\cdot R=mD,\qquad s_2 U_1(R)-s_1 U_2(R)
  =m D(aW_2-bW_1)Y_3/2
$$
and the cyclic versions. The quotient $(aW_2-bW_1)/2$ is integral, including at 2. If $t>0$ it equals $a yY_2-b xY_1$ since $v=1$, so it is divisible by $p^t$. For $H=R/2$ the extra factor of 4 in $D_*$ accounts for dividing the quadratic expression by 4. Hence $M\mid s\cdot H$ and all the displayed cross differences for $H$ vanish modulo $Mp^t$.

We also need $p^t\mid U(H)$. This is automatic for $t=0$. For $t>0$ we have $B=(J_1+x^2,J_2+y^2/b,J_3)$ and $p^t\mid\partial_j A_i$. Equation (9) makes $H$ a scalar multiple of $J$ modulo $p^t$, even when dividing by 2 since $W_i$ is even in that case. In the dual basis, $U(J)$ in point coordinates differs from $J^\#$ only by the third entry $(m/b)J_3^2$. Now $J^\#=\eta X$ gives the assertion. Choose $i$ with $\nu(s_i)=t$ and set $\mu=U_i(H)/s_i$. Divide the cross differences by $s_i$ to get (10).

### The translation group

In point coordinates set
$$
\mathcal I=\begin{cases}
m\mathcal O^3 & t=0,\\
X\mathcal R+m\mathcal R & t>0,
\end{cases}
\qquad \delta=p^{k+\ell}.
$$
Use groups $s+\delta\mathcal I$ modulo the phase period. For $t>0$ each new element is $X(1+\delta a')+m\delta b'$ with $a',b'\in\mathcal R$. The ideal generated by this element and $m$ is unchanged, since $1+\delta a'$ is invertible. The value of $t$ is fixed as well. Thus these groups partition the relevant points and scalar units permute the groups. At 2 intersect each group with the chosen discriminant class.

For $h\in\mathcal I$, the formulas for $Y,D$ at $s+Zh$ have integral coefficients in the formal variable $Z$.

* For $t=0$ and $E=0$ this is direct. For $t=0$ and $E>0$ expand $Y$ and $W$ in multiples of $m$ as above, and recover $D$ by (3) in a unit row.
* For $t>0$ substitute $X(1+Za')+mZb'$. The adjugate has all coefficients divisible by $m$ since $(X(1+Za'))^\#=mJ(1+Za')^\#$. The norm has all coefficients divisible by $m^2$. Its term independent of $mZb'$ has factor $NX$, its first variation uses the adjugate just computed, and higher terms have at least two explicit factors of $m$. Use (7) and $D=u^2-4Y_1Y_2Y_3$.

In addition
$$
\frac{H\cdot h}{m}\in\mathcal O\qquad(h\in\mathcal I).
\tag{11}
$$
For $t=0$ this follows from the definition of $\mathcal I$. For $t>0$ the derivative of $D$ along $h$ is $6R\cdot h/m$, integral by the polynomial argument. It is divisible by 4 at 2 from the expression using $u^2$, since $u$ is even. At 3 the derivative of $\eta$ is divisible by 3. In fact the contribution of $Xa'$ to the derivative is $\eta$ times three times the constant coefficient of $a'$, and that of $mb'$ is three times the constant coefficient of $Jb'$. All $s_i,h_i$ are multiples of 3, so $u'$ and $W_1'$ are multiples of 3 by (7) and (3). Now use $D=W_1^2-4Y_1^3$. This proves (11) at every prime.

### The linear condition on frequencies

Within the group based at an accepted point, the norms are fixed modulo $p^2$ and
$$
D(s+\delta h)=D(s)+6\delta\, R\cdot h/m+\delta^2 b_h,\qquad b_h\in\mathcal O .
$$
Use precision $p^{2k+2}$ for odd $p$ and for odd $D_*$ at 2. For even $D_*$ at 2 use $2^{2k+4}$. In each case the error term vanishes at this precision. The linear term is a unit times $H\cdot h/m$ times $p^{k+2}$ in the first two cases, or $2^{k+4}$ in the last. Hence the decision within the chosen class depends only on $H\cdot h/m\bmod p^k$. This statement includes the test that $D_*$ is integral.

The phase gain is the character of $h$ with exponent $w\cdot h/p^{E+k}$. It must be trivial on the kernel of $h\mapsto H\cdot h/m\bmod p^k$ for a nonzero group sum. It therefore factors through a subgroup of $\mathbb Z/p^k$. Every character of such a subgroup extends to the cyclic group, as one sees by taking a root of its value on a generator. Absorb the unit $p^E/m$ in the scalar. We get
$$
(w-\lambda H)\cdot\mathcal I\subseteq mp^k\mathcal O
$$
for some $\lambda\in\mathcal O$. Since $\mathcal I$ contains $m\mathcal O^3$, this means
$$
w=\lambda H+p^k r,\qquad r\in\mathcal O^3,\qquad r\cdot\mathcal I\subseteq m\mathcal O.
\tag{12}
$$
Use (4) at the same point, as justified above. Together with (10) it gives $mp^k\mid s\cdot r$.

### Finish the cubic expansion

I claim $C_q(r+ZH)$ has all coefficients divisible by $m$. This is immediate when $E=0$. When $t=0$ and $E>0$, apply (6) to the polynomial vector using $s\cdot r$ and $s\cdot H$. When $t>0$, both vectors annihilate $X\mathcal R$ modulo $m$ by (11) and (12). The dual element of $r+ZH$ therefore has product with $X$ divisible coefficientwise by $m$. Apply (8) over $\mathcal O[Z]$ using a unit coordinate of $J$, then use the correction in (7). In particular
$$
m\mid C_q(r),\qquad m\mid 3 H\cdot U(r).
$$
Finally expand
$$
C_q(w)=\lambda^3 C_q(H)+3p^k\lambda^2 U(H)\cdot r
  +3p^{2k}\lambda H\cdot U(r)+p^{3k}C_q(r).
$$
The first term vanishes modulo $M$ by (10), since $C_q(H)=H\cdot U(H)$. For the second use (10) and $mp^k\mid s\cdot r$. The last two vanish by the coefficient divisibilities. This proves (2) and completes (1).

## The remaining sum

Use the [shortened periods and notation in formula (6)](TernaryMark.md#the-change-to-the-signed-sum). Here $Q$ is the original tuple, $\Delta$ its determinant and $H$ again denotes the prime cutoff. At every $p\le H$ dividing $\Delta$ use (1). At the remaining primes dividing $r$ use [the perpendicular line condition](HesseFrequencies.md#count-perpendicular-lines-without-searching-for-roots) with the original squarefree and coprimality cuts. We can now set $d_{\rm rem}=1$. For nonzero frequencies restrict the sum to
$$
w\ne0,\qquad C_Q(w)=d\Delta,\qquad d\in\mathbb Z .
$$
There is exactly one $d$ per retained frequency, including $d=0$ when $C_Q(w)=0$. Keep the original summand
$$
\frac{B^6}{r^2}\widehat f_{Q/B}\left(\frac{B^2w}{J_H|\Delta|}\right)
\prod_{p\le H}\frac{V_p(w)}{L_p^3}
\prod_{p\mid r}\nu_p(w).
$$
The line counts $\nu_p(w)$, the signs of the local sums, the real cutoffs, normalization and order of limits all remain. The original translated samples still require the factor $K/K_Q$ for the old period $K$ and shortened period $K_Q$.

The equation here uses the **shortened** frequencies. For the exact finite sum include $d=0$. In the limiting comparison [the earlier exact-zero bound](HesseFrequencies.md#an-estimate-for-exact-zeros) removes those terms at negligible cost under its cutoffs. Indeed the frequency change at fixed $H$ multiplies the shortened vector by a bounded nonzero integer, preserving the zero condition.

For $Q=(v,a,b,c)$ and shortened $w=(x,y,z)$, set $A=(a,b,c,d)$ and $W=(x,y,z,v)$. The equation is now
$$
\prod_i A_i+3\prod_i W_i=\sum_i A_i W_i^3
$$
directly over the integers. We can use [the four projections](FourProjections.md#a-symmetric-equation) without putting the small-prime part of the determinant into every coordinate. For example, let $M=ab\ne0$. Then
$$
\Delta (Md-z^3)=M(ax^3+by^3-3vxyz)+v^3 z^3=:F_1 .
$$
Indeed $F_1=M C_Q(w)-\Delta z^3$. In [the divisor search](DivisorCharacters.md#the-divisor-and-the-two-recovered-integers), with $\Delta=sr$ as there, we can require $s\mid F_1$ **before** enumerating $r$. For $F_1\ne0$ look among positive divisors of $|F_1/s|$ and keep both integrality tests
$$
c=(sr+v^3)/M,\qquad d=(F_1/(sr)+z^3)/M .
$$
If $c$ is integral then $r\mid C_Q(w)$ by $(r,M)=1$. Dividing further by $s$ needs care when $(s,M)>1$. Retain the test for $d$ there. Conversely the displayed formulas imply $C_Q(w)=d\Delta$ by cancellation of $M$. The earlier nonvanishing argument for $F_1$ applies on the retained nonzero levels with the radical cut. Symmetry of this equation does not imply symmetry of the weights.

This gives an exact integer equation on which to estimate the signed sum. A count of solutions by itself gives no cancellation. The next task is to bound the contribution of its solutions in [the original limiting comparison](HesseFrequencies.md#the-remaining-signed-count), including the [large signed differences](ParityTails.md#why-the-signs-still-matter). Even that comparison addresses only the second moment at 3.

## Reproduce the checks

[Lean source](NormSupport.lean) · [Activity text](NormSupportActivity.txt) · [Python program](check-norm-support.py) · [Exact report](NormSupportCheck.json)

* I checked the Lean file against the root import at FormalConjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. The seven axiom reports use only propext and Quot.sound, plus Classical.choice in support_norm. The [Activity text](NormSupportActivity.txt) includes all seven proofs. These declarations do not prove the registered statement or earn a registry verdict.
* Run **python -I -B check-norm-support.py** with assertions enabled and [check-ternary-mark.py](check-ternary-mark.py) alongside it. The program verifies the dependency hash. The 113 tables use selected tuples and fixed minimum valuations of the point coordinates at 2, 3 and 5. They cover 16,360,287 frequency classes in total, with accepted points on 47 tables. For nonempty tables it checks the first and second Fourier sums, and checks the cubic for all nonzero contributions including lifts of the frequency. Unit orbits reduce the enumeration.
* Among 342 accepted examples with unscaled unit coefficients at 2, 3, 5, 7 and 11, a coordinate of $J$ was a unit in 209. The other 133 used $\eta$. All 1,710 sampled translations preserved acceptance.
* The 135 scaled examples at those five primes use normalized tuples $(1,1,1,1+m)$ and original determinant exponents up to 25. Fifteen examples use the case where all norms are nonunits. The other 120 give 6,000 tests of the linear approximation and 6,000 tests of compatible frequencies. The program also checks 1,572 acceptance-preserving translations across the two cases. These are selected local examples. They give no uniform bound for the global sum.
