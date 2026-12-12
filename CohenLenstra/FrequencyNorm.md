# Bounding the last direction of short frequencies

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**I obtain a power saving for the full short-frequency count through modulus $B^{2.501}$.** The [single surviving direction](FrequencyRank.md#the-surviving-term-in-poisson-summation) can be counted by fixing a different set of variables. The resulting congruence has a product of three linear forms at every prime of the modulus, after a controlled change. A plane with too many solutions would force a ratio of primary coefficients to be a rational cube.

[Application to the signed count](FrequencyNormCount.md) · [Five Lean identities](FrequencyNorm.lean) · [Exact tests](FrequencyNormCheck.json)

This is a written proof in the setting of [Carlo Pagano's parametrization with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The estimates await independent review.

## Statement

Use the [previous definitions and ranges](FrequencyRank.md#what-the-reduction-says). The primary tuples are $q_0=(v,a,b,c)$ of height at most $CB$, with $vabc m\ne0$ and $m=abc-v^3$. For each squarefree $d\mid |m|$ coprime to 6 choose the allowed direction lattice $\Lambda$ of index $d^2e$. Write $\Gamma=d\Lambda^*$, $r=d/e$, $N=B^2$ and
$$
H=dB^{0.001}/N,\qquad
\mathcal U=\{u\in\Gamma:0<\|u\|_\infty\le H\}.
$$
I claim
$$
\boxed{\displaystyle
\sum_{q_0}\sum_{d\le B^{2.501},\,\Lambda}\frac{\#\mathcal U}{e}
\ll B^{3.999+o(1)}.}
\tag{1}
$$
The smaller sum with $e\le B^{0.013}$ has bound $B^{3.995+o(1)}$. Constants may depend on $C$. The exponents are exact decimals.

In the [previous estimate (3)](FrequencyRank.md#preliminary-estimates), the whole case $e>B^{0.013}$ costs $O(B^{3.999+o(1)})$. For smaller $e$ the excluded tuples cost $O(B^{3.985+o(1)})$ by the exact-zero bound and (4) there. We only need the surviving triples $u=(x,y,z)$ with
$$
t=m/r,\quad 0\ne j=L(u)/r,\quad
L(u)=ax^3+by^3+cz^3-3vxyz,\quad tL(u)=jm.
$$
Recall the [size and gcd restrictions](FrequencyRank.md#what-the-reduction-says)
$$
|x|,|y|,|z|\le B^{0.502},\quad
|t|\ll B^{0.522},\quad |j|\ll B^{0.018},\quad
|tj|\ll B^{0.530}.
$$
All eight entries in $(v,a,b,c,x,y,z,t)$ are nonzero, each pair of positions has gcd at most $B^{0.060}$ and $|a|>B^{0.94}$. The number of nonzero signed pairs $t,j$ is $O(B^{0.530}\log B)$ by the product bound. From now on we can count tuples with a frequency, counting every admissible frequency separately. A fixed $q_0$ has only $B^{o(1)}$ choices of $d,\Lambda$, and $1/e\le1$.

## The modulus and the choice of free variables

Put $P=jab-tz^3$. First discard $|P|\le B^{1.750}$. The [divisor identity and zero-product treatment](FrequencyRank.md#a-single-frequency-and-its-exceptional-factorizations) already allow discarding zero products. For the others
$$
P(jac-ty^3)=C(v)=j^2av^3+ja^2tx^3-3jatvxyz+t^2y^3z^3.
$$
The second factor is $O(B^{2.028})$, by $\max(2+0.018,0.522+3\cdot0.502)=2.028$. Thus $|C(v)|\ll B^{3.778}$. The leading coefficient has size at least $B^{0.94}$. At fixed $a,x,y,z,t,j$, some complex root of $C$ is within $O(B^{0.946})$ of $v$, by factoring the cubic. Each $v$ leaves only $B^{o(1)}$ choices of $b,c$ by the signed divisor bound. The cost is
$$
B^{1+1.506+0.530+0.946+o(1)}=B^{3.982+o(1)}.
$$
We may also omit $a/b$ a rational cube. Write $a=kA_0^3,b=kB_0^3$ with coprime signed $A_0,B_0$ and integral $k\ne0$. At $\max(|A_0|,|B_0|)=s$ there are $O(s)$ pairs and $O(B/s^3)$ choices of $k$. Thus only $O(B^3)$ primary tuples occur including $v,c$. On the remaining support of the previous reduction the exact-zero count is zero, so [the packing bound (4)](FrequencyRank.md#preliminary-estimates) charges just $B^{0.005+o(1)}$ per tuple in (1).

Now fix **$a,b,z,t,j$**. We have $|P|>B^{1.750}$ and $a/b$ is not a rational cube. The equation becomes
$$
P c=G(v,x,y),\qquad
G(v,x,y)=jv^3+ta x^3+tb y^3-3tvxyz.
\tag{2}
$$
A solution has $G\ne0$, and $c$ is determined. The task is to bound solutions of $P\mid G$ in a box with respective radii $CB,B^{0.502},B^{0.502}$. Dropping the size restriction on $c$ is harmless.

## Lattices for a prime power

Let $g=\gcd(a,b)>0$. I cover the solutions by $B^{o(1)}$ full lattices $\Omega\subset\mathbb Z^3$ such that
$$
P\mid gj^2 G(h)\quad(h\in\Omega),\qquad
P\mid 9gj^2tz\,[\mathbb Z^3:\Omega].
\tag{3}
$$
These assertions include primes dividing the coefficients and primes over 2 and 3.

Fix $p^k\parallel P$. Interchange $a,x$ with $b,y$ for this prime if necessary so $s=\nu_p(a)=\nu_p(g)$. Take a splitting field over $\mathbb Q_p$ of $X^3-j^2ta$ and let $\nu$ extend $\nu_p$, normalized by $\nu(p)=1$. This field has degree at most six. The values lie in $\frac1{e_p}\mathbb Z$ on nonzero elements with ramification index $e_p\le6$, by [Andrew Sutherland, Theorem 10.4](https://math.mit.edu/classes/18.785/2021fa/LectureNotes10.pdf#page=1) and the degree bound. Set $\nu(0)=+\infty$. Choose
$$
\alpha^3=j^2ta,\qquad \beta=jtz/\alpha,\qquad a\beta^3=jt^2z^3
$$
and a primitive cube root of unity $\zeta$. The three linear forms are
$$
F_i=jv+\zeta^i\alpha x+\zeta^{-i}\beta y,\qquad i=0,1,2.
$$
The [norm and splitting identities](FrequencyNorm.lean) give
$$
a F_0 F_1 F_2=aj^2G-jtP y^3.
\tag{4}
$$
Thus a solution has $\sum_i\nu(F_i)\ge k-s$. Set $\lambda=\min(\nu(j),\nu(\alpha),\nu(\beta))$. Each value is at least $\lambda$ on integral inputs. Even if $\beta$ is nonintegral we have $3\lambda\ge -s$ from the displayed cubes.

Take all nonnegative integer triples $(h_0,h_1,h_2)$ with
$$
\sum h_i=e_p\max(0,k-s-3\lambda).
$$
For each such triple impose the three inequalities $\nu(F_i)\ge\lambda+h_i/e_p$. These define a subgroup of $\mathbb Z^3$ by the nonarchimedean triangle inequality. They contain $p^k\mathbb Z^3$ since $h_i/e_p\le k$. They cover every solution, since its three nonnegative valuation increments in units of $1/e_p$ can accommodate the displayed total. Every element in each subgroup satisfies the valuation sum lower bound, even when the required total is zero. Equation (4) then gives the first part of (3) at this prime.

Intersect one subgroup for each prime. There are $O((k+1)^2)$ choices at a prime with an absolute implied constant. The product of these numbers is $B^{o(1)}$ since $|P|\ll B^{2.028}$ and the divisor bound applies. Each intersection $\Omega$ contains $P\mathbb Z^3$.

For the second assertion in (3), apply the three forms to the columns of any integral basis matrix of $\Omega$. Every determinant term has valuation at least $k-s$ because it takes one entry from each row. The square of the determinant of the forms themselves is $-27(j\alpha\beta)^2=-27(j^2tz)^2$ by the [determinant identity](FrequencyNorm.lean). Hence
$$
\nu_p([\mathbb Z^3:\Omega])+\nu_p(j^2tz)+\tfrac32\nu_p(3)\ge k-s.
$$
Replacing the last summand by $2\nu_p(3)$ and combining the primes proves (3).

## The box in each lattice

Define the positive integer $P_0=|P|/\gcd(P,gj^2)$. On the entire lattice $P_0\mid G$, and
$$
P_0\gg B^{1.750-0.060-2\cdot0.018}=B^{1.654}.
$$
We also have
$$
\gcd(P,tz)\mid\gcd(jab,tz)
\ \mid\ |j|\gcd(a,t)\gcd(a,z)\gcd(b,t)\gcd(b,z).
$$
The first divisibility uses $tz\mid tz^3$. Hence $\gcd(P,tz)\ll B^{0.258}$. By (3) the index is $\gg B^{1.396}$.

**Three dimensions.** If the box contains three independent vectors of $\Omega$, the number of points is $O(B^{2.004-1.396})=O(B^{0.608})$. Scale each side to unit radius and use [the volume comparison](OutsideSquares.md#summing-the-lattices) with the scaled determinant.

**One dimension.** Take the generator of the intersection of the line with $\Omega$. If $G$ vanishes on the line, (2) has no admissible point there. Otherwise the generator has $|G|\ge P_0$. The box has $|G|\ll B^{3.028}$, and $G$ is homogeneous of degree three. The number of multiples is $O(B^{(3.028-1.654)/3})=O(B^{0.458})$. Dimension zero contributes no admissible point.

**Two dimensions.** Suppose there are more than $B^{0.963}$ lattice points in the box, spanning a plane $W$. Scale the box as before. The area of a fundamental parallelogram for the scaled $\Omega\cap W$ is $O(B^{-0.963})$ by the same volume comparison in that plane using two independent points. Undo the scaling. For an integral basis $h,h'$ of $\Omega\cap W$, write $n=h\times h'=(n_v,n_x,n_y)$. Its coordinates are signed two-by-two minors. Each scaled minor has absolute value at most the scaled area, so
$$
|n_v|\ll B^{1.004-0.963}=B^{0.041},\qquad
|n_x|,|n_y|\ll B^{1.502-0.963}=B^{0.539}.
$$
Do not divide out the gcd of these minors. The vectors $(-n_x,n_v,0)$ and $(-n_y,0,n_v)$ are integral combinations of $h,h'$. Evaluating $G$ on them gives
$$
P_0\mid -j n_x^3+ta n_v^3,\qquad
P_0\mid -j n_y^3+tb n_v^3.
$$
Both values have size at most a constant times
$$
B^{\max(0.018+3\cdot0.539,\ 0.522+1+3\cdot0.041)}=B^{1.645}.
$$
This is strictly below $P_0$ for large $B$. Both values vanish. If $n_v=0$ all three minors would be zero. Otherwise $a/b=(n_x/n_y)^3$, excluded above. This proves the bound $O(B^{0.963})$ in the plane case.

## Summation and checks

There are $O(B^2)$ pairs $a,b$, $O(B^{0.502})$ values of $z$ and $O(B^{0.530}\log B)$ pairs $t,j$. Counting all the lattices and using the worst of the three bounds costs
$$
B^{2+0.502+0.530+0.963+o(1)}=B^{3.995+o(1)}.
$$
All earlier losses for small $e$ are smaller. Adding the large-$e$ part proves (1).

Run **python -I -B check-frequency-norm.py**. The [program](check-frequency-norm.py) compares the cover with direct evaluation on 276,238 residue triples in eight cases modulo the indicated prime powers. It checks that every one of the 18,110 solutions is covered and that every covered point satisfies the weaker divisibility in (3). There are 18,814 covered triples, so equality of the two sets would be false. It checks the index divisibility for all 881 lists of thresholds, including repeated subgroups. It also checks the exponent arithmetic with rational numbers.

For integral $\alpha$ the tests compute the linear forms in the basis $1,\zeta$ after clearing the denominator. At 3 they use half the valuation of the quadratic norm. At inert primes the two coefficients give the minimum valuation, and at 7 the program lifts a root of $\zeta^2+\zeta+1$ to sufficient precision. Two further cases use $\alpha^3=2$. At 2 the three summands have distinct valuation fractions when nonzero, and at 7 the three unit basis elements are independent in the cubic residue field extension because 2 is a noncube. One case with $a=b=64$ at 2 has $\beta=1/2$ and tests the negative lower bound on valuations.

These are finite checks of the covering argument. The [Lean results](FrequencyNorm.lean) verify the algebraic certificates, including the normal evaluation, separately from the written counting proof. [Recorded output](FrequencyNormCheck.json) · [Unposted Activity draft](FrequencyNormActivity.txt) · [Signed-count application](FrequencyNormCount.md)
