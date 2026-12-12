# The cubic condition through fourth powers

I next [proved the last algebraic implication for arbitrary exponents in Lean](CubicSupport.md).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**If an odd prime divides the determinant exactly four times, a nonzero local transform forces its fourth power to divide the frequency cubic.** The point coordinates may have any common factor. At 3 the part of the sum with all coordinates divisible by 9 has a particularly short [table of signed values](#the-count-at-three).

This is a written proof for independent review. [Twelve Lean checks](FourthPower.lean) cover algebraic steps, including some identities used earlier. [The numerical checks](FourthPowerCheck.json) cover the tables and separate examples. This work uses the parametrization of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The signed average, second moment 6 at 3 and [full odd-prime distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open.

## The remaining sum

Use [the original local rule](TernaryMark.md#inputs-and-local-rule) and [the Fourier conventions](CubeLifts.md#statement). Let $p$ be odd, $q=(v,a,b,c)$ and $m=abc-v^3=p^4 M$ with $p\nmid M$. Take $\ell=1$ at 3 and $\ell=2$ at all other odd primes. The [previous result](CubeLifts.md#statement) handles points $n$ with at least one coordinate indivisible by $p^2$. We need the sum over $n=p^2 s$,
$$
V^{(2)}_p(w)=
\sum_{s\bmod p^{2+\ell}} P_{q,p}(p^2s)\,
\exp(2\pi i\, w\cdot s/p^{2+\ell}).
$$
I show
$$
V^{(2)}_p(w)\ne0\quad\Longrightarrow\quad
p^4\mid C_q(w),\qquad
C_q(w)=a w_1^3+b w_2^3+c w_3^3-3v w_1w_2w_3 .
\tag{1}
$$
All congruences are local at $p$. Set $s=(x,y,z)$ and define
$$
\begin{aligned}
A_1&=ayz-vx^2,\quad L_1=bcx^2-v^2yz,\\
g(s)&=s\cdot L(s)=bcx^3+acy^3+abz^3-3v^2xyz,\\
T(s)&=cx^3y^3+bx^3z^3+ay^3z^3-3v(xyz)^2 .
\end{aligned}
$$
Use cyclic permutations for the other rows. The three norms and the discriminant are
$$
Y_i=A_i(s)/M,\qquad
M^4 D=(g(s)/p^2)^2-4M T(s).
\tag{2}
$$
Thus $p^2\mid g(s)$ at any accepted point. Also $s$ is primitive, meaning at least one entry is a unit. Otherwise $n$ is divisible by $p^3$, and homogeneity of degree six in $n$ forces $p^2\mid D$.

## The cases where the prime divides v

If $q=p q_0$, write $q_0=(v_0,a_0,b_0,c_0)$ and evaluate $A_0,g_0,T_0$ using $q_0$. Here $a_0 b_0 c_0-v_0^3=p M$. We have
$$
Y_i=p A_{0,i}/M,\qquad M^4 D=g_0^2-4pM T_0.
$$
All norms are divisible by $p$, as are all row coefficients. The row tests now require $p\mid D$ and each norm to have valuation one. Together with $p^2\nmid D$ this means exactly
$$
g_0\equiv0,\quad T_0\not\equiv0,\quad
A_{0,i}\not\equiv0\ \text{for each }i\pmod p .
$$
The rule depends only on $s\bmod p$, so summing over the remaining digits forces $p^{1+\ell}\mid w$ coordinatewise. This implies (1).

If $p\mid v$ and some row coefficient is a unit, at least one and at most two of $a,b,c$ are divisible by $p$. In fact $\nu_p(abc)$ is 3 when $\nu_p(v)=1$ and 4 when $\nu_p(v)\ge2$. Choose a coefficient of valuation at least two, say $a$. Then $p\mid Y_1$. The row test requires $p\mid D$ and $\nu_p(Y_1)=1$. But the [integral trace](TernaryMark.md#an-integral-square) satisfies $W_1^2=a^2D+4Y_1^3$. The two terms on the right have valuations at least five and exactly three. Their sum has odd valuation three, impossible for a square. This case has no accepted points.

## The case where v is a unit

Now $a,b,c$ are units too. With $g(s)$ divisible by $p^2$, the decision in (2) needs $g(s)/p^2$ and $T(s)$ modulo $p^2$ and the $A_i$ modulo $p$. Split the sum according to whether $L(s)$ vanishes modulo $p$.

### When L vanishes

The change $s\mapsto s+p^{1+\ell}h$ for $h\bmod p$ preserves the rule. In fact
$$
g(s+d h)=g(s)+3d L(s)\cdot h+3d^2 L(h)\cdot s+d^3 g(h)
\tag{3}
$$
by [shift](FourthPower.lean). At $d=p^{1+\ell}$ the change is divisible by $p^4$ since $p\mid L(s)$, with the factor of 3 supplying one power at 3. The remaining inputs have the required precision. Summing the phase over $h$ forces $w=p r$.

The accepted subset in this case is stable under multiplication of $s$ by units. The [unit average](TernaryMark.md#a-cubic-condition-at-odd-prime-squares) shows that a nonzero sum requires some $s$ with $p^{1+\ell}\mid w\cdot s$, hence $p\mid r\cdot s$. From $L(s)\equiv0\bmod p$ and primitivity, all $s_i$ are units. The equations give
$$
q_i\equiv v s_i^3/(xyz)\bmod p,\qquad(q_1,q_2,q_3)=(a,b,c).
$$
Therefore $(xyz) C_q(r)$ reduces to $v(\sum(s_i r_i)^3-3\prod(s_i r_i))$, which vanishes modulo $p$ since the sum of its three arguments does. Multiplying by $p^3$ proves (1).

### When L has a unit entry

For an accepted $s$ put
$$
K_s=\{h\bmod p^2:L(s)\cdot h\equiv0\bmod p^2\}.
$$
I claim that the sets $s+p^\ell K_s$ partition the accepted points in this case, and $K_s$ stays fixed throughout each set. For $p\ge5$ this follows from (3) with $d=p^2$. The first term in the change is divisible by $p^4$ by the definition of $K_s$. All later terms are divisible by $p^4$ directly. Both $T$ and $L$ are fixed modulo $p^2$ and the norms stay fixed modulo $p$.

At 3 the displacement is only $3h$. Work first in $\mathbb F_3$. Write $\sigma_i=q_i/v$, so $\sigma_i^2=1$ and $\sigma_1\sigma_2\sigma_3=1$. For a vector $t$, let $X_i=\sigma_i t_i$. Then
$$
g(t)=v^2\sum X_i,\qquad
L_i(t)=v^2\sigma_i(X_i^2-X_jX_k).
$$
If $\sigma\cdot t=0$, the three parentheses are equal, since their differences have the form $(X_i-X_j)\sum X_i$. Thus $L(t)$ is proportional to $\sigma$ on this plane. In particular $s$ lies on it by $3\mid g(s)$ and $L(s)$ is a nonzero multiple of $\sigma$. Every $h\in K_s$ therefore lies on the same plane modulo 3.

Return to (3). For $d=3$ the three terms of the change are
$$
9 L(s)\cdot h,\qquad 27 L(h)\cdot s,\qquad 27g(h).
$$
Each vanishes modulo 81. The first uses the definition of $K_s$, the last two the plane identities. The cubes in $T$ are fixed modulo 9 and its other term has a factor of 3, so $T$ is fixed modulo 9 as well.

It remains to justify the partition at 3. Quadratic expansion gives
$$
L(s+3h)\equiv L(s)+3\big(L(s+h)-L(s)-L(h)\big)\bmod9 .
$$
The parenthesis modulo 3 lies in the span of $\sigma$, because $s,h,s+h$ all lie on the plane. Hence $L(s+3h)\equiv(1+3u)L(s)\bmod9$ for some $u$. This gives the same kernel. Every member of the set therefore generates that same set, proving the partition.

On each set the additional phase is $\exp(2\pi i\,w\cdot h/p^2)$. Unless
$$
w\equiv\lambda L(s)\bmod p^2,
\tag{4}
$$
summing over the kernel gives zero. Indeed a unit entry of $L(s)$ allows one to solve for that coordinate of $h$ and sum the other two independently.

### From the direction to the cubic

The [dual identity](FourthPower.lean) gives
$$
a L_1^2-v L_2L_3
=abcx\,g(s)-m\big(ax(cy^3+bz^3)+vyz A_1\big)\equiv0\bmod p^2 ,
$$
and the two other rows follow by cycling. Thus (4) gives $q_i w_i^2\equiv v w_j w_k\bmod p^2$. If $p\mid w$, then $p\mid\lambda$ by the unit entry of $L$. Dividing (4) by $p$ gives the same row congruences for $w/p$ modulo $p$. Multiply each by its corresponding coordinate and sum to get $p\mid C_q(w/p)$.

Otherwise all $w_i$ are units. Let $r_i=q_i w_i^3/(v w_1w_2w_3)$. The row relations give $r_i\equiv1\bmod p^2$ and $\prod r_i=abc/v^3\equiv1\bmod p^4$. The product of two differences $r_i-1$ vanishes modulo $p^4$. Expanding the product therefore gives $\sum r_i\equiv3\bmod p^4$. This proves (1).

## The count at three

This table is for $V^{(2)}_3$ only, with $s,w\bmod27$. It records the value followed by its multiplicity. Every row accounts for $27^3=19{,}683$ frequencies. The value at $w=0$ is the number of accepted points.

| Inputs | Positive values | Negative values | Zeros |
|---|---|---|---:|
| Unit tuple, $\beta=1$, $M'\equiv1\bmod3$ | 4,374 × 3 | −2,187 × 6 | 19,674 |
| Unit tuple, $\beta=1$, $M'\equiv2\bmod3$ | 3,402 × 3, 486 × 6, 243 × 108 | −1,701 × 6, −243 × 120 | 19,440 |
| Unit tuple, $\beta=2$ or $4$ | 1,458 × 9 | −729 × 18 | 19,656 |
| $q=3q_0$ with $3\nmid v_0$ | 4,374 × 3 | −2,187 × 6 | 19,674 |
| Other tuples | — | — | 19,683 |

For a unit tuple, take $M'=M/v^3\bmod9$. The number $\beta\in\{1,2,4\}$ represents $b/a$ up to a cube of a unit modulo 729. To check there are exactly these classes, the script constructs all $\beta j^3\bmod729$ with $j$ a unit. They cover the 486 units with disjoint images for the three choices of $\beta$.

Here is the reduction to 18 inputs. Dividing all of $q$ by $v$ changes the norms and discriminant by unit factors. This leaves $v'=1$ and determinant $81M/v^3$. Next let $s_i=t_i z_i$ with $t_i$ units, $U=t_1t_2t_3$, and replace each row coefficient $q_i/v$ by $(q_i/v)U/t_i^3$. The determinant is unchanged. In these variables the old $A_i,g,T$ of the divided tuple are $t_i^2,U,U^2$ times the new expressions, respectively. The frequency changes to $(t_iw_i)_i$, a permutation of the frequency vectors. See [change_g, change_T and change_C](FourthPower.lean), with denominators cleared.

Take $t_1=1$, $t_2=j$ with $b/a\equiv\beta j^3\bmod729$ and $t_3=v/(aj)$. This gives representatives
$$
(1,1,\beta,(1+81M')/\beta)\bmod729,
\qquad M'\in\{1,2,4,5,7,8\}.
$$
That precision suffices in (2) since we need $M'$ modulo 9 and $g$ modulo 81. For the scaled case with $3\nmid v_0$ the rule needs only $q_0\bmod3$. The same unit changes modulo 3 give $(1,1,1,1)$ there, represented by $q=(3,3,3,12)$. If $3\mid v_0$, some row coefficient of $q_0$ vanishes modulo 3, so its $A_{0,i}$ vanishes too.

To reproduce a table, take one representative $s$ of each accepted orbit under unit multiplication modulo 27. These orbits have 18 points by primitivity. For any $w$, sum
$$
27\,\mathbf1_{27\mid s\cdot w}-9\,\mathbf1_{9\mid s\cdot w}
$$
over those representatives, by the unit average. For example the input $(1,1,1,163)$ has 189 such orbits. At zero this gives $189(27-9)=3{,}402$. The [program](check-fourth-power.py) also checks that the sum of the values is zero and the sum of their squares equals $27^3$ times the number of accepted points.

## Consequence and checks

In [the signed sum](TernaryMark.md#the-change-to-the-signed-sum), replace [the previous remaining divisor](CubeLifts.md#what-changes-in-the-signed-sum) by
$$
d_{\rm rem}=2^{\nu_2(m)}
\prod_{\substack{3\le p\le H\\ \nu_p(m)\ge5}}p^{\nu_p(m)} .
$$
The product is over primes. Every nonzero summand satisfies $|m|/d_{\rm rem}\mid C_q(w)$. The old translated samples still require the factor $K/K_q$. A restriction on the possible frequencies gives no estimate yet on their signed sum. The next local case is $e=5$, with $p^2\mid n$.

Run `python -I -B check-fourth-power.py` here. It uses the standard library, checks the hash of [the earlier checker](check-ternary-mark.py) and should reproduce [the report](FourthPowerCheck.json) exactly. The 19 tables account for 373,977 frequency evaluations by unit orbits. For each input the script first compares every $s\bmod27$ against the original point rule. For the 18 unit inputs it checks that the accepted groups used for the proof cover the accepted set without overlaps. Further checks include 48,600 changes of coordinates and 26,187 point comparisons at 3, 5, 7, 11 and 13. These last two counts are sample tests, with repetitions. They do not enter the proof of (1).

Compile [FourthPower.lean](FourthPower.lean) in [the same Lean environment](TernaryMark.md#reproduce-the-checks). The Lean file verifies polynomial identities. The support argument and its application to the signed sum remain written proofs. The [Activity draft](FourthPowerActivity.txt) is unposted.
