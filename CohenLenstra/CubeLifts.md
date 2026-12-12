# A cubic restriction at odd prime cubes and beyond

I next [extended the cubic condition to all points at odd prime fourth powers](FourthPower.md) and [calculated the signed table at 3](FourthPower.md#the-count-at-three).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I can now remove odd prime cubes from the remaining divisor in the signed sum.** When a prime occurs four or more times in the determinant, only the sum over points whose three coordinates are divisible by its square can still contribute outside the restriction.

This is a written argument for review, in the comparison for the second moment at 3. [Fifteen Lean results](CubeLifts.lean) verify polynomial steps. [The exact checks](CubeLiftsCheck.json) test examples. The global cancellation, second moment 6 at 3 and [full odd-prime law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open. I use the parametrization of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf).

## Statement

Keep [the local rule](TernaryMark.md#inputs-and-local-rule), including the tests on each row. Fix an odd prime $p$, a tuple $q=(v,a,b,c)$ and a nonzero determinant $m=abc-v^3$. Write $e=\nu_p(m)$, $M=m/p^e$, and $\ell=1$ at 3 or $2$ elsewhere. A unit has valuation zero. All integrality and congruences below are at $p$.

For a frequency $w$, define
$$
\begin{aligned}
C_q(w)&=a w_1^3+b w_2^3+c w_3^3-3v w_1 w_2 w_3,\\
V_p(w)&=\sum_{n\bmod p^{e+\ell}}P_{q,p}(n)
   \exp(2\pi i\,w\cdot n/p^{e+\ell}).
\end{aligned}
$$
Here $P_{q,p}$ is one on the accepted points and zero elsewhere. The content exponent of $n$ is the minimum valuation of its three coordinates. We only distinguish $0$, $1$ and $\ge2$.

I get the following two implications.

* **Full transform.** For $1\le e\le3$, if $V_p(w)\ne0$ then $p^e\mid C_q(w)$.
* **Restricted transform.** At every $e\ge1$ the same implication holds if the sum runs over points of content exponent 0 or 1 only. It holds for each of these two sums separately.

[The earlier argument](TernaryMark.md#a-cubic-condition-at-odd-prime-squares) treats content exponent 0 at all powers and the full transform for $e=1,2$. At $e=1$ there are no accepted points of positive content exponent. At $e=2$ the proof for points divisible by $p$ groups the last digits together, which also works at each of the two positive ranges separately since the groups fix $n$ modulo $p^2$.

It remains to take $e\ge3$, write $n=p s$ and treat primitive $s$ at all such $e$, plus $p\mid s$ at $e=3$. Divisibility of a vector means divisibility of every coordinate.

## Two constraints on the same point

Write $L=p^{e+\ell}$. Group the points by their residue modulo $L/p$. Starting at an accepted point, vary
$$
n\longmapsto n+(L/p)h,\qquad h\in\mathbb F_p^3 .
$$
The phase gains $\exp(2\pi i\,w\cdot h/p)$. Suppose acceptance depends on $h$ only through $R\cdot h\bmod p$. Translation by vectors perpendicular to $R$ forces the sum in this group to vanish unless $w\equiv\lambda R\bmod p$. For $R=0$ this requires $p\mid w$.

We can also require
$$
\boxed{w\cdot s\equiv0\bmod p^{e+\ell-2}.}
\tag{1}
$$
To see why both constraints apply together, let scalar units act on the groups. They preserve acceptance by homogeneity and preserve each content range. Choose an orbit of groups with nonzero total. By the [unit average](TernaryMark.md#a-cubic-condition-at-odd-prime-squares) some accepted point there has $L/p\mid w\cdot n$. Choose a group in that orbit with nonzero sum. A unit takes the point into that group and preserves the divisibility. Use this point as the base for the last digit calculation. This gives (1) and the condition on $w\bmod p$ at the same point.

## When a row coefficient is a unit

Write $q_1=a,q_2=b,q_3=c$. I use [the integral quantities and identities (2)–(3)](TernaryMark.md#an-integral-square), calling the row traces $W_i$ here. With $i,j,k$ distinct, put
$$
\begin{aligned}
A_i(n)&=q_i n_j n_k-vn_i^2,\quad Y_i=A_i(n)/m,\\
g(n)&=bc n_1^3+ac n_2^3+ab n_3^3-3v^2 n_1 n_2 n_3,\\
G&=g(n)/m,\qquad B_i=(q_jq_k n_i^2-v^2 n_jn_k)/m,\\
W_i&=(q_iG-2 n_i^3)/m,\qquad u=(vG-2n_1 n_2 n_3)/m.
\end{aligned}
$$
The trace and norm identities give $q_i^2 D=W_i^2-4Y_i^3$ and $v^2D=u^2-4Y_1Y_2Y_3$.

Set $\tau=p^{\ell-1}h/M$, so the change in $n$ is $m\tau$. For a unit row $q_i$,
$$
\Delta W_i\equiv3q_i B\cdot\tau\bmod p^2 .
$$
Indeed the remaining linear term is $-6n_i^2\tau_i$. Quadratic terms from $g$ have a factor of 3, a coordinate of $n$ and two entries of $\tau$. Cubic terms in $\tau$ have a factor of $m$. These all vanish modulo $p^2$, including at 3.

Each norm changes by a multiple of $p^\ell$, so its cube stays fixed modulo $p^2$. At 3 the extra row test needs $Y_j$ modulo 9 only when $3\mid q_j$. Then $3\mid v$ since $3\mid m$, and $Y_j$ stays fixed modulo 9 as well. The trace formula for $D$ using the unit row now shows that acceptance depends only on $B\cdot h\bmod p$. In particular,
$$
w\equiv\lambda B\bmod p .
\tag{2}
$$

### Frequencies divisible by the prime

If $e=3$ and $p\mid s$, the numerator of each $B_i$ is divisible by $p^4$. Hence $p\mid w$ and $p^3\mid C_q(w)$.

For primitive $s$ the case $p\mid w$ works at every $e\ge3$. At $e=3$ it is immediate. For $e>3$, $G'=G/p^3$ is integral by the unit row equation. It is a unit since $s$ is primitive and
$$
q_iG'\equiv2s_i^3,\qquad vG'\equiv2s_1s_2s_3\bmod p^{e-3}.
$$
Write $w=p r$. By (1), $p^{e-3}\mid s\cdot r$. Thus $G'C_q(r)$ is congruent modulo $p^{e-3}$ to twice the cubic $\sum_i(s_i r_i)^3-3\prod_i(s_i r_i)$, which has $s\cdot r$ as a factor. Multiply back by $p^3$.

This also settles $p\mid v$. In fact $2B_i^2=n_i(q_kW_j+q_jW_k)+2v^2Y_jY_k$ forces $p\mid B$ in that case, and (2) applies.

### When the four entries of the tuple are units

Suppose $p\nmid v$ and $s$ is primitive. All $q_i$ are units since $p\mid m$. Put $P=s_1s_2s_3$ and $d=m/p^2$. The congruences $q_i s_j s_k\equiv v s_i^2\bmod d$ show that $P$ is a unit. Define
$$
H_i=Y_i/s_i^2,\qquad q_i P/s_i^3=v+dH_i .
$$
Let $S,J,T$ be the sum, sum of pairwise products and product of the three $H_i$, respectively. Multiplying the three equalities gives
$$
v^2 S+dvJ+d^2 T=p^2.
\tag{3}
$$
We also have
$$
p u=-P(vJ+2dT).
\tag{4}
$$
Indeed $g(s)=P(2dvS+d^2J)$ by summing the pairwise products of $v+dH_i$ and subtracting $3v^2$. Insert this into $u=(v g(n)-2m n_1 n_2 n_3)/m^2$ and use (3), as in [moments](CubeLifts.lean). Since $p\mid d$, first (4) and then (3) give
$$
p\mid J,\qquad p^2\mid S .
\tag{5}
$$

Set $z_i=s_i w_i$. The identities $v B_i=n_j n_k-q_jq_kY_i$ and $q_j q_k s_i^3\equiv v^2P\bmod p$ turn (2) into
$$
z_i\equiv t H_i\bmod p,\qquad t=-\lambda vP.
$$
Write $z_i=t H_i+p r_i$. By (1) and (5) the sum of the $r_i$ vanishes modulo $p$. Now
$$
P C_q(w)=v\left(\sum_i z_i^3-3\prod_i z_i\right)+d\sum_i H_i z_i^3.
\tag{6}
$$
The first parenthesis factors as $(\sum z_i)((\sum z_i)^2-3\sum_{i<j} z_i z_j)$. Equation (1) supplies $p^e$ at $p\ne3$. At 3 it supplies $3^{e-1}$, and the second factor supplies the missing 3.

The last sum in (6) needs only two powers of $p$. The polynomial with roots $H_i$ gives $H_i^3\equiv T\bmod p$, and
$$
\sum_i H_i^4=S^4-4S^2J+2J^2+4ST\equiv0\bmod p^2 .
$$
Consequently $\sum_i H_i z_i^3\equiv t^3\sum_i H_i^4+3pt^2 T\sum_i r_i\equiv0\bmod p^2$. This proves the desired divisibility.

**An empty range.** If also $p\equiv2\bmod3$, cubing is bijective modulo $p$ since $\gcd(3,p-1)=1$. The three $H_i$ are equal modulo $p$ by $H_i^3\equiv T$. Their sum forces all three to vanish modulo $p$. Then $p^2\mid J$ and $p\mid u$ by (4). All $Y_i$ are divisible by $p$, so $v^2D=u^2-4Y_1Y_2Y_3$ gives $p^2\mid D$. This contradicts acceptance. Thus for these primes, $p\nmid v$ and $e\ge3$, **no point of content exponent 1 passes**.

## When all four entries share the prime

Write $q=p q_0$, $q_0=(v_0,a_0,b_0,c_0)$, $m_0=m/p^3$, $E=e-3$. In this section evaluate all polynomials and traces at $(q_0,s)$, where $s=(x,y,z)$. Use subscripts 0 on $F,D,G$ to emphasize this change. In particular
$$
F_0=g_0^2-4m_0(c_0 x^3 y^3+b_0 x^3 z^3+a_0 y^3 z^3-3v_0 x^2 y^2 z^2),\qquad D_0=F_0/m_0^4.
$$
The norms are unchanged and $D_0=p^2D$. Thus $p^2\mid D_0$. All scaled traces, $G_0$ and the $B_i$ are integral by [the same square identities](TernaryMark.md#an-integral-square), which only need integral norms and discriminant.

Put
$$
N=\nabla F_0/6,\qquad R=N/m_0^3 ,
$$
where the derivatives are in $x,y,z$. The three components of $N$ are the cyclic versions of the integer polynomial called `H` in [the Lean file](CubeLifts.lean). This definition is separate from the $H_i$ in (3).

### The last digit after division

If $E=0$ then $R$ is integral directly. If $E>0$, we need only primitive $s$. A unit coordinate $s_i$ forces $q_{0,i}$ and $G_0$ to be units by $q_{0,i}G_0=2s_i^3+m_0W_i$. For that row
$$
q_{0,i}^2 R_j =
 W_i(q_{0,i}B_j-2s_i^2\mathbf1_{i=j})-2Y_i^2\partial_j A_i(s).
\tag{7}
$$
This follows by differentiating the trace identity after multiplication by $m_0/6$, or directly by [normal_x and normal_y](CubeLifts.lean) with permutations. In particular $R$ is integral even at 3.

The last digit change is now $s\mapsto s+m_0\tau$, $\tau=p^{\ell+1}h/M$. The norms are fixed modulo $p^2$ and
$$
\Delta D_0\equiv 6R\cdot\tau\bmod p^4 .
\tag{8}
$$
For $E=0$ expand $F_0/m_0^4$ directly. For $E>0$ expand the integral trace and norm formulas in the unit row. In the variable $\tau$ they have integral coefficients, as in [the trace change](TernaryMark.md#varying-one-coordinate). The linear part of $\Delta D_0$ is (8) by (7), and terms of degree at least two vanish modulo $p^4$ since $p^2\mid\tau$.

The factor $6p^{\ell+1}$ has valuation 3 for every odd $p$. The original $D=D_0/p^2$ is therefore determined modulo $p^2$ by $R\cdot h\bmod p$ within this group. As in (1),
$$
w\equiv\lambda R\bmod p,\qquad m_0 p^2\mid w\cdot s .
\tag{9}
$$
If $E=0$ and $p\mid s$, then $p\mid R$ by homogeneity. This settles the last case of nonprimitive $s$ at $e=3$.

### The tangent identity

Take $s$ primitive. Define
$$
U_i(t)=q_{0,i}t_i^2-v_0 t_j t_k,\qquad C_{q_0}(t)=t\cdot U(t).
$$
I use two polynomial identities [verified in Lean](CubeLifts.lean) as `euler` and `tangent`.
$$
\begin{aligned}
s\cdot N&=F_0,\\
yU_1(N)-xU_2(N)
  &= F_0 m_0 (b_0x^3-a_0y^3)(c_0xy-v_0z^2).
\end{aligned}
$$
The same relation holds after cycling the indices. Divide the second identity by $m_0^6$. The two last parentheses are $m_0(a_0 W_2-b_0 W_1)/2$ and $m_0Y_3$. It follows that
$$
\begin{aligned}
s\cdot R&=m_0D_0,\\
yU_1(R)-xU_2(R)&=m_0D_0(a_0 W_2-b_0 W_1)Y_3/2.
\end{aligned}
\tag{10}
$$
All these quantities vanish modulo $m_0p^2$. Since $s$ has a unit coordinate, $U(R)$ is a scalar multiple of $s$ modulo $m_0p^2$. Hence $C_{q_0}(R)\equiv0\bmod m_0p^2$.

Write $w=\lambda R+p r$. By (9) and (10), $m_0p\mid s\cdot r$, so $m_0p\mid U(R)\cdot r$. I also claim
$$
m_0\mid R\cdot U(r),\qquad m_0\mid C_{q_0}(r).
\tag{11}
$$
For $E=0$ this is immediate. For $E>0$ put $z_i=s_i r_i$. The unit $G_0$ satisfies
$$
G_0 U_i(r)\equiv 2s_i(z_i^2-z_jz_k)\bmod m_0
$$
by the trace identities. All three parentheses agree modulo $m_0$ because their differences factor as $(z_i-z_j)\sum z_i$. Thus $U(r)$ is a multiple of $s$ modulo $m_0$. Taking dot products with $R$ and $r$ proves (11).

Finally, [first_change](CubeLifts.lean) gives
$$
C_{q_0}(w)=\lambda^3 C_{q_0}(R)+3p\lambda^2 U(R)\cdot r
             +3p^2\lambda R\cdot U(r)+p^3 C_{q_0}(r).
$$
Each term vanishes modulo $m_0p^2$. Since $C_q(w)=p C_{q_0}(w)$, this gives all $e=E+3$ factors of $p$ and finishes the proof.

## What changes in the signed sum

In [the revised sum (6)–(7)](TernaryMark.md#the-change-to-the-signed-sum), at the same cutoff $H$, we can now take
$$
d_{\rm rem}=2^{\nu_2(m)}
\prod_{\substack{3\le p\le H\\ \nu_p(m)\ge4}}p^{\nu_p(m)} .
$$
The product is over primes. Every nonzero summand satisfies $|m|/d_{\rm rem}\mid C_q(w)$. More precisely, if $p$ is an odd prime in this product and $p^e\nmid C_q(w)$, only the sum over $p^2\mid n$ can contribute at that prime. The frequency scale and the factor $K/K_q$ for old translated samples are unchanged.

This cuts down the frequencies to consider. It gives no bound yet on the signed sum over the surviving frequencies. In particular, [large differences between odd and even shifts](ParityTails.md#why-the-signs-still-matter) still need control.

## A numerical example

Take $p=3$, $q=(0,27,3,3)$, $s=(9,7,1)$ and $n=3s$. Then $m=243$, $m_0=9$, the norms are $(7,1,7)$ and $D=93$. The last digit changes $n$ by $243h$. In (8) we get $R\equiv(1,2,1)\bmod3$. Exactly 18 of the 27 lifts pass, those for which $h_1+2h_2+h_3$ is 0 or 2 modulo 3.

For instance $w=(1,2,-23)$ lies in that direction modulo 3 and $w\cdot s=0$. Its cubic is $27+24-36{,}501=-36{,}450=-150\cdot243$. These two tests are necessary for this group and its unit orbit to contribute. Other groups can still cancel their contribution.

## Reproduction and limits

Run `python -I -B check-cube-lifts.py` in this directory and compare the output to [CubeLiftsCheck.json](CubeLiftsCheck.json). [The script](check-cube-lifts.py) checks the hash of [the earlier local test](check-ternary-mark.py) before loading it. It uses only the Python standard library. Compile [CubeLifts.lean](CubeLifts.lean) in the [same Lean environment](TernaryMark.md#reproduce-the-checks). All 15 results use a commutative ring. The local analysis and its application to the signed sum are written arguments.

* Exact polynomial division gives zero remainder for $C_{q_0}(N)$ and all three cross differences on division by $F_0$. The program checks the displayed factorization and Euler identity separately.
* The first series tests 642,034 lifts and 65,838 compatible frequencies. At 3 and $e=3$ it tries every $s$ modulo 9 and all 27 lifts for each of 20 input tuples, counting tuples as supplied. At 5 and 7 it selects groups starting from a passing point. It also tests 100 groups for unit tuples with $4\le e\le8$ at 3, 7 and 13.
* A separate series with $p\mid q$ tests another 5,913 lifts and 945 frequencies at 3, 5 and 7 for $4\le e\le9$. Of its 35 groups, 17 contain both passing and failing lifts.
* For the empty range, the program constructs 395,148 inputs with $p=5,11,17$, $e=3,4,5,8$, $s=(1,1,1)$ and $v=1$. It takes $a=1+p^{e-2}i$, $b=1+p^{e-2}j$ for all $0\le i,j<p^2$, choosing $c$ to make $\nu_p(m)=e$. Every one fails the original local test.

The counts include repeated inputs and frequency tests. They test local arithmetic on specified examples, without the global real cutoffs. [The Activity draft](CubeLiftsActivity.txt) is unposted.
