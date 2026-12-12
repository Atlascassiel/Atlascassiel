# Two independent short frequencies are rare

I subsequently [bounded the one remaining frequency direction](FrequencyNorm.md) and [extended the signed estimate through $B^{2.501}$](FrequencyNormCount.md).

**Clarification to the last factor estimate below.** The displayed $O(B^{2.022})$ uses the shared dependence on $d$. Indeed $|t|\le C B^3 e/d$ and $|y|\le dB^{-1.999}$ imply $|ty^3|\ll e d^2B^{-2.997}\le B^{2.018}$. The separate row bounds in the table alone give $O(B^{2.028})$. This weaker estimate also suffices at the stated $B^{1.65}$ cutoff and is the one used in the exact exponent check.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**I can reduce the next range of the lattice calculation to a single direction of frequencies.** The modulus can now go up to $B^{2.501}$ in this reduction. Two independent short frequencies force a small binary cubic satisfying an additional equation. Counting the possible cubics and the planes of coefficients gives a power saving. For one direction I can remove small coordinates, large common factors and some exceptional factorizations.

This is a reduction of the [frequency problem](TangentHeight.md#what-still-needs-proof). A single direction can contribute many multiples. Its total contribution still needs a bound, so the [signed main term](TangentHeight.md#application-to-the-signed-count) still stops at $B^{5/2-\eta}$. The full [odd-prime Sylow problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remains open. The setting comes from [Carlo Pagano's parametrization with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). I use [four Lean calculations](FrequencyRank.lean) in the written proof below.

## What the reduction says

Use the [direction lattices](DualCubicFrequencies.md#the-arithmetic-of-the-frequencies), with the upper bound for $d$ enlarged as follows. Let $q_0=(v,a,b,c)$ be an integer tuple in the sup norm box of radius $CB$, with $vabc m\ne0$ and $m=abc-v^3$. Write
$$
L(x,y,z)=ax^3+by^3+cz^3-3vxyz.
$$
For a squarefree divisor $d$ of $|m|$ coprime to 6, impose one allowed line or the zero subspace modulo each prime of $d$. Let $e$ be the product of the zero-subspace primes, $r=d/e$, and $\Lambda$ the resulting lattice of index $d^2e$. Its dual is $\Gamma/d$, with
$$
\Gamma=\{u\in\mathbb Z^3:u\cdot n=0\bmod d\text{ for all }n\in\Lambda\}.
$$
At each prime dividing $r$ this imposes one linear equation. Every $u\in\Gamma$ satisfies $r\mid L(u)$. Define
$$
N=B^2,\quad d\le B^{2.501},\quad H=dB^{0.001}/N,\quad
\mathcal U=\{u\in\Gamma:0<\|u\|_\infty\le H\}.
$$
Here and below the decimal exponents are exact. The number of lattice choices for each tuple is $B^{o(1)}$, by the divisor bound.

There is a set of $O(B^{3.980+o(1)})$ exceptional primary tuples. Away from them, for **every** choice with $e\le B^{0.013}$, either $\mathcal U$ is empty or all its elements lie on one line through zero. In the latter case
$$
B^{2.491}<d\le B^{2.501},\qquad
t=m/r,\qquad 0\ne j=L(u)/r,\qquad t L(u)=j m.
\tag{1}
$$
For each $u=(x,y,z)\in\mathcal U$, the following restrictions hold.

| Variables | Lower bound for absolute value | Upper bound |
|---|---:|---:|
| $v,a,b,c$ | $>B^{0.94}$ | $CB$ |
| $x,y,z$ | $>B^{0.44}$ | $B^{0.502}$ |
| $t$ | $>B^{0.45}$ | $O(B^{0.522})$ |
| $j$ | $\ge 1$ | $O(B^{0.018})$ |

Each pair of distinct positions in $(v,a,b,c,x,y,z,t)$ has gcd at most $B^{0.06}$. Also
$$
|jab-tz^3|,\quad |jac-ty^3|,\quad |jbc-tx^3|>B^{1.65}.
\tag{2}
$$
Throughout, the gcd is taken on absolute values.

For the exceptional tuples with any $e$, and for **all** tuples with $e>B^{0.013}$, we have the combined bound
$$
\boxed{\displaystyle
\sum_{q_0}\ \sum_{\substack{d,\Lambda\\
q_0\ {\rm exceptional}\ {\rm or}\ e>B^{0.013}}}
\frac{\#\mathcal U}{e}\ll B^{3.999+o(1)} .}
\tag{3}
$$
Thus their short nonzero frequencies save a power on average even with this multiplicity. The estimates here concern the frequencies themselves. Extra weights must be accounted for before any application.

## Preliminary estimates

We have $H\le B^{0.502}$ and $BH^3/d=d^2B^{-4.997}\le B^{0.005}$. First discard the tuples admitting an exact nonzero zero of $L$ up to height $4B^{0.502}$. If $Z_*$ counts these zeros for a tuple, the [linear count](DualCubicFrequencies.md#how-often-a-small-cubic-is-exactly-zero) gives $\sum Z_*\ll B^{3.506}$. The [packing bound (1)](DualCubicFrequencies.md#a-lattice-estimate-with-the-zero-subspaces-included) gives
$$
\#\mathcal U/e\ll Z_*+B^{0.005}(1+Z_*).
\tag{4}
$$
That bound uses only $r\mid L$ on differences and applies with the new $H$. For $H<1$ there is nothing to count. Thus the discarded tuples cost $O(B^{3.511+o(1)})$ in (3). Every subsequent exceptional tuple costs at most $B^{0.005+o(1)}$.

Suppose $Z_*=0$ and $e>B^{0.013}$. If the short vectors span three dimensions they number $O(H^3/r)$ by [volume comparison](OutsideSquares.md#summing-the-lattices) since $\Gamma$ has index $r$. After division by $e$ the cost is $O(H^3/d)=O(B^{-0.995})$. In dimension at most two, distinct short vectors are separated by at least $(r/(6CB))^{1/3}$ in sup norm. A shorter difference would be an exact nonzero zero. Packing disks in their plane gives
$$
\#\mathcal U/e\ll 1/e+(BH^3/d)^{2/3}e^{-1/3}
\ll B^{-0.001}.
$$
This proves the large-$e$ part of (3).

Now let $Z_*=0$, $e\le B^{0.013}$. If $d\le B^{2.491}$ then $BH^3/r\le B^{2\cdot 2.491-4.997+0.013}=B^{-0.002}$. This forces $\mathcal U$ empty for sufficiently large $B$. In the remaining range $r>B^{2.478}$, which gives the upper bound for $t$. The bound $|L(u)|/r\ll BH^3/r\le B^{0.018}$ gives the upper bound for $j$. We also have the useful joint estimate
$$
|tj|\ll B^4H^3/r^2=d e^2 B^{-1.997}\le B^{0.530}.
\tag{5}
$$

## Two frequencies give an extra equation

Suppose $u=(x,y,z)$ and $w=(X,Y,Z)$ are independent members of $\mathcal U$. Put $\ell_1=xS+XT$, $\ell_2=yS+YT$, $\ell_3=zS+ZT$. Each coefficient of $L(Su+Tw)$ is divisible by $r$. Indeed modulo each prime of $r$ the vector $Su+Tw$ lies on the annihilating plane. The cubic vanishes there. The polynomial has degree at most three and each prime exceeds three, so it vanishes coefficientwise. Write
$$
L(Su+Tw)=r(A S^3+D S^2T+E ST^2+G T^3).
$$
The coefficient list $f=(A,D,E,G)$ is nonzero since $L(u)\ne0$. Its height is $O(B^{0.018})$, as for $j$ above.

For fixed $f$ we gain one equation in the six frequency entries. The [polar identity](FrequencyRank.lean) gives
$$
3A XYZ-D(xYZ+XyZ+XYz)
+E(Xyz+xYz+xyZ)-3G xyz=0.
\tag{6}
$$
The four coefficients have disjoint monomial supports here, so for $f\ne0$ this polynomial in six variables is nonzero. The grid root bound gives $O(B^{5\cdot 0.502})$ ordered pairs for each $f$. In particular we do not need to count them in a lattice depending on the unknown tuple.

For a fixed independent pair the restriction map
$$
(v,a,b,c)\longmapsto
-3v\ell_1\ell_2\ell_3+a\ell_1^3+b\ell_2^3+c\ell_3^3
$$
has rank three over $\mathbb Q$. To see this, first observe that no $\ell_i$ is identically zero. Otherwise the two remaining coordinates satisfy a nontrivial linear equation modulo every prime of $r$, since every allowed direction has at least two nonzero coordinates. Their two-by-two determinant is divisible by $r$ and has absolute value at most $2H^2<r$. That contradicts independence.

Take two independent forms as coordinates $S',T'$. If the third has both coefficients nonzero in these coordinates, the three cubes are independent by their mixed coefficients. If the third is proportional to one of them, the product is independent of the two pure cubes. This gives rank at least three in both cases. It is at most three because (6) gives a nonzero linear functional on the image. Its four multipliers, up to nonzero factors and signs, are the coefficients of the nonzero product $\ell_1\ell_2\ell_3$ in reverse order.

Consequently all candidate tuples for a fixed pair and fixed $f$ lie in a rational plane through zero. Take the preimage of the line spanned by $f$ under this restriction map. We have allowed any scalar multiple of $f$, so no further factor for the number of possible $r$ is needed.

## Counting primary tuples in these planes

First discard every tuple annihilated by a nonzero integer linear form of height at most $C_1 B^{0.31}$, for a sufficiently large absolute $C_1$. This costs $O(B^{3.93})$. Use primitive forms of height $s$. There are $O(s^3)$ such forms. For a fixed form the congruence argument in [the linear count](DualCubicFrequencies.md#how-often-a-small-cubic-is-exactly-zero), with largest coefficient $s$, bounds the number of tuples by $O(B^3/s+B^2)$. Sum over $s$.

For a rational plane $W$, let $\Delta$ be the area of a fundamental parallelogram of $W\cap\mathbb Z^4$. It has a basis $b_1,b_2$ with product of lengths $O(\Delta)$. Take a shortest nonzero vector and complete it to a basis. Subtract a multiple of the first vector to reduce the parallel component of the second to at most half the first length. The sine of the angle is then at least $\sqrt3/2$.

If $\Delta\le B^{0.62}$, take $n$ in the integer cube $[0,M]^4$, $M=\lfloor C_1 B^{0.31}\rfloor$. The pair $(n\cdot b_1,n\cdot b_2)$ takes only $O(M^2\Delta)$ values. Two points coincide in both values when $C_1$ is sufficiently large. Their difference gives a small form killing the entire plane, already discarded. For $\Delta>B^{0.62}$ the box contains at most $O(1+B+B^2/\Delta)=O(B^{1.38})$ points of the plane lattice by the same basis and angle bound.

Multiplying the three bounds, the number of tuples with two independent short frequencies outside the discarded sets is at most
$$
O\left(B^{4\cdot0.018+5\cdot0.502+1.38}\right)=O(B^{3.962}).
$$
This proves the assertion about a single line of frequencies.

## A single frequency and its exceptional factorizations

Fix $u,t,j$ with $jt\ne0$. By (1) the [factorization in Lean](FrequencyRank.lean) gives
$$
(jab-tz^3)(jac-ty^3)
=j^2av^3+ja^2tx^3-3jatvxyz+t^2y^3z^3=:C(v).
\tag{7}
$$
At fixed $v,a$ with $C(v)\ne0$ there are $B^{o(1)}$ pairs $b,c$ by the signed divisor bound. Each signed divisor $P$ must meet both conditions
$$
P\equiv -tz^3\bmod |ja|,\qquad C(v)/P\equiv -ty^3\bmod |ja|.
\tag{8}
$$
These conditions recover $b,c$ uniquely by division. The two size windows on $b,c$ and all original lattice conditions must still be tested.

If $C(v)=0$ at least one factor in (7) is zero. For instance $jab=tz^3$ forces $z\ne0$ and leaves $B^{o(1)}$ choices of $a,b$ since $j,t,z$ are fixed. For each such $a$ the polynomial $C(v)$ is a genuine cubic in $v$ since $j^2a\ne0$. There are at most three choices of $v$ and $O(B)$ choices of $c$. The other factor is handled by exchanging $b,c$ and $y,z$. This bound holds also for the cyclic versions of (7). I discard all these zero products.

For clarity, the following counts are for the union of exceptional tuples. Counting integer solutions of (1) from above is enough. We do not need to recover the lattice uniquely.

* For $t,j$ split the absolute values into dyadic intervals with upper endpoints $T,J$. There are $O(\log^2 B)$ such pairs of intervals, and $TJ\ll B^{0.530}$ by (5). There are $O(B^{1.506})$ choices for $u$. Thus the zero-product cases cost $O(B^{3.036+o(1)})$.
* For the nonzero products our initial bound is $B^{2+1.506+0.530+o(1)}=B^{4.036+o(1)}$. It is too large on its own. A coordinate $x,y,z$ of size at most $B^{0.44}$ saves $0.062$ in the exponent. A coordinate $v,a,b,c$ of size at most $B^{0.94}$ saves $0.06$, choosing the cyclic factorization which first fixes that coordinate along with $v$ or $a$. For $|t|\le B^{0.45}$ the bound $|j|\ll B^{0.018}$ gives total exponent $2+1.506+0.45+0.018=3.974$.
* We may now assume all eight entries are nonzero. For two of $a,b,c$ we can discard all primary tuples with gcd above $B^{0.06}$ by summing over common divisors, at cost $O(B^{3.94})$. For any other pair choose a cyclic factorization that puts both entries among $v,a,x,y,z,t$ after relabeling. In the count before the divisor bound, restricting both to multiples of $k$ saves a factor $k^2$ since zero is excluded. Summing $k^{-2}$ for $k>B^{0.06}$ saves $0.06$ in the exponent.
* Finally suppose $|jab-tz^3|\le B^{1.65}$. The other factor has size $O(B^{2.022})$ from the separate bounds on $j,t,y$. Hence $|C(v)|\ll B^{3.672}$. The leading coefficient has magnitude at least $B^{0.94}$. On factoring the polynomial over $\mathbb C$, $v$ must lie within $O(B^{(3.672-0.94)/3})$ of one of its three roots. This leaves $O(B^{0.911})$ integers $v$ at fixed $a,u,j,t$. It saves at least $0.089$ in the exponent. Permuting covers the other two factors.

All exceptional counts fit within $O(B^{3.980+o(1)})$. The exact zeros were treated separately in (4). Each other exceptional tuple costs $B^{0.005+o(1)}$ there. Together with the large-$e$ estimate this proves (3).

## The surviving term in Poisson summation

Here is one precise way to use the result. Let $J$ be a smooth compactly supported function, allowed to depend on the tuple and the lattice. Assume
$$
|\widehat J(\xi)|\ll_s(1+B^{-0.0002}\|\xi\|_\infty)^{-s}
$$
uniformly for every fixed positive integer $s$, using the Fourier convention in [the earlier summation formula](DualCubicFrequencies.md#from-frequencies-to-integer-counts). Let $1\le K\le B^{0.0002}$ be integral and take any translate $w_0+K\Lambda$. Then
$$
\frac{d^2}{N^3}\sum_{n\in w_0+K\Lambda}J(n/N)
=\frac{\widehat J(0)}{K^3e} + \mathcal R + \mathcal E .
$$
On a nonexceptional tuple with $e\le B^{0.013}$ and $\mathcal U\ne\varnothing$, choose $u_0$ generating $\Gamma\cap\mathbb Q u$ for any $u\in\mathcal U$. This is the shortest vector on that line in $\Gamma$ up to sign. It need not be primitive in $\mathbb Z^3$. Put
$$
\mathcal R=\frac1{K^3e}\sum_{k\in\mathbb Z\setminus\{0\}}
\exp\left(2\pi i\,\frac{k u_0\cdot w_0}{dK}\right)
\widehat J\left(\frac{Nk u_0}{dK}\right).
$$
In all other cases put $\mathcal R=0$. Then $\sum_{q_0,d,\Lambda}K^3|\mathcal E|\ll B^{3.999+o(1)}$. Indeed the Fourier decay at frequencies past $H$ starts with argument at least $B^{0.0006}$. The tail over all integer frequencies decays faster than any power on taking $s$ sufficiently large, since $dK/N$ is polynomial in $B$. The remaining errors follow from (3). This also justifies extending the sum on the one line to all nonzero multiples. Only multiples inside the cutoff are asserted to satisfy (1) and (2).

To proceed one could bound the contribution of (8) averaged over $a,v,x,y,z,t,j$, retaining the short intervals for $b,c$ and the original lattice restrictions. The unrestricted divisor bound has exponent $4.036$ here and cannot establish a power saving. Alternatively a signed estimate for the remaining Fourier sum could exploit its phases. The integer middle coefficients at full determinant support and the general distribution still require further work.

## Finite checks and scope

Run **python -I -B check-frequency-rank.py**. The [program](check-frequency-rank.py) checks the exponent arithmetic with rational numbers and enumerates 66 small lattices. It tests the restriction matrix and all four coefficients directly, verifies (6), tests the nonzero minors and compares the factorization with reconstruction by divisors.

* At height 2 up to sign it found 324 frequencies. Of the 251 nonzero cubic multiples, 39 had zero product. For example $(v,a,b,c)=(1,1,1,6)$, $u=(0,1,-1)$ and $r=5$ give $(t,j)=(1,-1)$ and factors $0,-7$.
* It checked 938 independent pairs with no identically zero coordinate form, including 258 with a proportional pair of forms. Four additional independent pairs had an identically zero form. Each of these fell outside the condition $2H^2<r$, and the remaining minor was divisible by $r$ as predicted.

[Exact output](FrequencyRankCheck.json) · [Lean algebra](FrequencyRank.lean) · [Unposted Activity draft](FrequencyRankActivity.txt)

The Lean results establish polynomial identities. The finite checks cover only their stated boxes and the arithmetic of the exponents. The counting argument, its use of Poisson summation and the analytic estimates await independent review.
