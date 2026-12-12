# Bounding the absolute frequency sum before cancellation

I next [removed the coprimality restriction on common divisors](PlaneContent.md), including a correction to the weight in that follow-up.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**At fixed cutoffs, the very short and very long frequencies can both be discarded at small absolute cost.** The remaining problem is to show cancellation where the frequency has size comparable to $B=X^{1/4}$. This includes the [quotient bias](QuotientBias.md#what-to-estimate-next) and every term of the [shorter period sum (6)](ShortPeriods.md#the-new-period).

The argument below is a written proof for independent review. It uses both signs of the second moment bound in Carlo Pagano, with Cogentic and Aletheia 2, Part II, [Theorem 1.1](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=2) and [Corollary 1.2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=3). Only a linear upper bound for each sign is needed. [Eight Lean lemmas](TightLattice.lean) check individual steps. [Activity #2467465](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2464886) records the result under Atlascassiel. The signed limit at 3 and the [full Sylow law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open.

## Two bounds on the same family

Use the maximum norm. Fix positive constants $C,\delta,S$. Include integer tuples
$$
 Q=(v,a,b,c),\quad v>0,\quad abc\ne0,\quad \|Q\|\le CB,
 \qquad \delta B^3\le |m|=|abc-v^3|\le CB^3.
$$
Use the [regularity condition](HesseFrequencies.md#an-estimate-for-exact-zeros) that
$$
 C_Q(x,y,z)=ax^3+by^3+cz^3-3vxyz
$$
has no nonzero integer zero of norm at most $2B^{7/16}$. Choose any product $r$ of distinct primes $p\ge5$ with $p\parallel m$ and $p\nmid v$, subject to $s=|m|/r\le S$. At each such prime choose a line $\ell_p$ spanned by $(1,l,v/(al))$ with $al^3=b$ in the residue field. A pattern consists of $Q,r$ and these actual choices. A prime with no allowed line gives no pattern for that $r$.

For one pattern put
$$
 \Lambda=\{n\in\mathbb Z^3:n\bmod p\in\ell_p\text{ for all }p\mid r\},
 \qquad \Gamma=B^{-2}\Lambda .
$$
Each line imposes two independent linear conditions, so $\Delta=\det\Gamma=r^2/B^6\asymp1$. Here the determinant is the volume of a fundamental cell. Pairing with $r\mathbb Z^3$ and then with the lines gives the dual lattice
$$
 \Gamma^*=\frac{B^2}{r}\{w\in\mathbb Z^3:w\bmod p\perp\ell_p\text{ for all }p\mid r\}.
$$

Write $N(G,t)$ for the number of **nonzero** vectors of a lattice $G$ in the closed cube of radius $t$. Put $M=1+N$. Sum once over each pattern, including repeated lattices. The normalization below is $B^4$, regardless of how many patterns there are. I get
$$
 \boxed{\frac{1}{B^4}\sum N(\Gamma,t)\ll t^3+B^{-1/20},\qquad
 \frac{1}{B^4}\sum N(\Gamma^*,h)\ll h^{3/2}+B^{-1/20}.}
 \tag{1}
$$
This holds uniformly for $0<t,h\le1$ as $B$ grows. The first estimate allows any fixed upper bound on $t$. Constants may depend on that bound and on $C,\delta,S$. It follows that the number of patterns is $O(B^4)$. Indeed a cube of fixed volume larger than every $\Delta$ contains two different points equal modulo $\Gamma$, by integration over a fundamental cell. Their difference lies in a fixed larger cube.

## From a point to three generators

Fix $0\ne n\in\Lambda$ with $\|n\|\le tB^2$. For large $B$ this is less than $r$ since $r\ge\delta B^3/S$. All coordinates are nonzero. If one vanishes, every reduction lies at the origin since all three coordinates of the spanning vectors are units. Then $r$ divides the entire vector.

**Scale first.** Replace $n$ by $(6s)^2 n$ and use $n=(x,y,z)$ for the scaled point in this part of the proof. There are at most $\lfloor S\rfloor$ choices of $s$. For each one the scaling is injective. Write $q=(a,b,c)$ and use cyclic indices $i,j,k$ in $\{1,2,3\}$. Use the [reconstruction formulas](RankTwoReconstruction.md#reconstruct-the-generators) with rows numbered from 1,
$$
\begin{aligned}
 Y_i&=(q_i n_j n_k-v n_i^2)/m,\\
 g&=bcx^3+acy^3+abz^3-3v^2xyz,\\
 D&=\left(g^2-4m\big(c(xy)^3+b(xz)^3+a(yz)^3-3v(xyz)^2\big)\right)/m^4,\\
 U&=(vg-2mxyz)/m^2,\qquad W_i=(q_i g-2mn_i^3)/m^2 .
\end{aligned}
$$
At primes of $r$, [integrality on the lines](ConductorRays.md#integrality-on-the-lines) gives integral $Y_i,D$. At $p\mid6s$, put $e=\nu_p(s)=\nu_p(m)$. Homogeneity gives
$$
 \nu_p(Y_i)\ge4\nu_p(6s)-e,\qquad \nu_p(D)\ge12\nu_p(6s)-4e .
$$
There are no other denominators. In particular $4\mid D$. The following identities show that the rational traces are integral by taking squares,
$$
 W_i^2-Dq_i^2=4Y_i^3,\qquad U^2-Dv^2=4Y_1Y_2Y_3.
$$
Also
$$
 2n_iY_i=vW_i-q_iU,\qquad n_i q_i U=v^2Y_i^2-n_i^2Y_i-q_i^2Y_jY_k .
 \tag{2}
$$
In the quadratic algebra with formal generator $\sqrt D$ we have
$$
 \alpha_i=(W_i+q_i\sqrt D)/2,\qquad \beta=(U+v\sqrt D)/2,\qquad
 \alpha_1\alpha_2\alpha_3=\beta^3 .
 \tag{3}
$$
These are polynomial identities after clearing denominators, so both coefficient identities in (3) survive at $D=0$. The boxes and the determinant lower bound give
$$
 |D|\ll t^6B^4,\qquad |Y_i|\ll t^2B^2,\qquad
 |U|,\ |W_i|\ll t^3B^3 .
 \tag{4}
$$

## Nonzero discriminant and three nonzero norms

Write $D=f^2D_0$, where $f>0$ is the conductor and $D_0$ is fundamental, allowing $D_0=1$ for a square. Work in the maximal ring $\mathcal O$, using $\mathbb Z\times\mathbb Z$ in the square case with $\sqrt{D_0}=(1,-1)$. Write $T_0=|\mathrm{Cl}(\mathcal O)[3]|$ for the number of ideal classes killed by 3, taking $T_0=1$ in the split case. All four elements in (3) are integral by their traces and norms. The estimates at $p\mid6s$ and $\nu_p(D_0)\le3$ imply $p\mid f$ and $\nu_p(f)\ge\nu_p(s)$.

### Local factors and class choices

Here are the changes to the [conductor argument](ConductorRays.md#separate-the-primitive-ideals) needed for a larger region and both signs. If several line choices are possible for the same point at $p\mid r$, its reduction is zero. The degree-six numerator of $D$ then gives $p^2\mid D$ since $p\parallel m$. Thus the multiplicity is at most $3^{\omega(f)}$ with $\omega$ counting distinct primes.

For $p\nmid f$ the [original local proof](ConductorRays.md#at-primes-away-from-the-conductor) applies to signed norms. To check this, suppose $p\mid Y_i$. These primes are odd. If $p\mid v$, then $p\nmid m$ and $q_i$ is a unit. Ramification is impossible since $Dq_i^2+4Y_i^3$ would have valuation one. If $p\nmid v$, the coefficient $fv$ in an integral basis makes $\beta$ primitive at $p$. At a ramified prime its norm has valuation at most one, so $\nu_p(Y_i)=1$. At an unramified prime $p\mid q_i$ would imply $p\mid W_i$, so $p\mid\alpha_i$ and hence $p\mid\beta^3$. Reduction modulo an unramified prime has no nonzero nilpotents, a contradiction. Thus at unramified primes all factors of $(\alpha_i)$ above $p$ occur on one side of a split prime with exponent $3\nu_p(Y_i)$. At ramified primes the exponent is three. In either case the cube root ideal is primitive, meaning no rational prime divides it.

Write
$$
 (\alpha_i)=\mathfrak b_i J_i^3,\qquad
 N(\mathfrak b_i)=K_i^3,\qquad N(J_i)=|Y_i|/K_i ,
 \tag{5}
$$
with $J_i$ primitive integral, $\mathfrak b_i$ supported over $f$, and positive ideal norms. At $p^j\parallel f$ define $c_i$ to be the largest $c$ with $\alpha_i\in p^c\mathcal O$. I claim $c_i\le6j+1$.

* If $\nu_p(v)\le j$, the coefficient $fv$ shows that $\beta$ has content exponent at most $2j$. The minimum prime ideal valuation divided by its ramification index is therefore at most $2j+1/2$. Cubing gives content exponent at most $6j+1$. Apply (3).
* If $\nu_p(v)>j$, then $\nu_p(m)=\nu_p(s)\le j$ because $p$ cannot occur in $r$. Hence $\nu_p(abc)=\nu_p(m)$ and the coefficient $fq_i$ gives $c_i\le2j$.

At a split prime with exponents $A\le A'$ leave $A$ and $A+((A'-A)\bmod3)$ in $\mathfrak b_i$. Put the remaining multiple of three into $J_i^3$. At a nonsplit prime leave both the full local norm and its ideal in $\mathfrak b_i$. This gives (5) with $O(j+1)$ choices per row and
$$
 2c_i\le3\nu_p(K_i)\le2c_i+2 .
$$
For fixed $\mathfrak b_i$ each class $[J_i]$ has at most $T_0$ choices by cubing. The product of the three $\mathfrak b_i$ must be a cube ideal by (3). Its unique ideal cube root times $\prod_i J_i$ equals $(\beta)$. Thus the first two class choices determine the last.

### Directions at the conductor

For one row and fixed class, choose an integral ideal $A$ in the inverse class coprime to $f$ by the [Chinese remainder argument](ConductorRays.md#the-missing-saving-comes-from-directions). Write
$$
 J_i=(\xi)A^{-1},\qquad \alpha_i=\epsilon\eta\xi^3,\qquad
 (\eta)=\mathfrak b_i A^{-3}.
$$
The vector $\xi\in A$ is primitive in a lattice basis of $A$. Fix $\eta$ and a unit representative $\epsilon$ modulo cubes, absorbing a unit cube into $\xi$. There are boundedly many representatives. In the imaginary and split cases there are at most six units. In the real quadratic case the log of the absolute value of the first embedding has discrete image on units, since a bounded interval bounds both embeddings, and kernel $\{\pm1\}$.

If $c_i<j$, the nonconstant coefficient of $\alpha_i$ is divisible by $p^j$, so $\alpha_i/p^{c_i}$ is a scalar unit modulo $p^{j-c_i}$. In particular $J_i$ and $\xi$ are units locally. Ratios of possible $\xi$ have scalar cube modulo that power. This bounds the number of directions, where two units have the same direction if their ratio is a scalar unit.

For $p>3$ put $h=j-c_i$. In the basis $1,\sqrt{D_0}$ the condition on a ratio $x+y\sqrt{D_0}$ is $y(3x^2+D_0y^2)=0\bmod p^h$. If $p\mid y$ then $x$ is a unit and $y=0\bmod p^h$. Otherwise normalize $y=1$ and solve $3x^2=-D_0$. A unit ratio forces $D_0$ and $x$ to be units in this case, so there are at most two roots by simple lifting.

At 2 and 3 first fix the reduction modulo $p$, at most $p^2$ choices. Relative to a reference vector in this class each ratio, up to scalar, is $1+y\theta$ with $p\mid y$ in an integral basis $1,\theta$. If $\theta^2=T\theta-N$, its cube has second coefficient
$$
 y\big(3+3Ty+(T^2-N)y^2\big).
$$
The bracket is a unit at 2 and has valuation one at 3. This gives at most three directions per reduction. Thus all direction costs are bounded by an absolute constant per prime.

Put
$$
 M_i=\prod_{p^j\parallel f}p^{\max(j-c_i,0)},\qquad
 k_3(f)=\prod_{p^j\parallel f}p^{\lfloor j/3\rfloor}.
$$
For each joint direction any two vectors in $A$ have coordinate determinant divisible by $M_i$ since $A$ is coprime to $f$. By **conductor** in Lean, $f/(M_iK_i)\le k_3(f)$.

### The saving from the real or complex embeddings

Map $\xi$ to a planar vector $z$ by multiplying its embedding by a fixed cube root of $\epsilon\eta$ in the complex case, or multiplying each of its two real embeddings by the corresponding real cube root. The two cubes are the embeddings of $\alpha_i$, using conjugation in the complex case. The image lattice of $A$ has covolume comparable to $K_i\sqrt{|D_0|}$, because
$$
 |N(\eta)|^{1/3}=K_i/N(A).
$$
Indeed the covolume before multiplication is $N(A)\sqrt{|D_0|}$ up to a factor of two. Within one joint direction the absolute determinant between two vectors, unless equal up to sign, is therefore at least a fixed constant times
$$
 P=M_iK_i\sqrt{|D_0|}.
$$
Here primitivity excludes other collinear pairs.

Use Euclidean length for this planar argument. By (4), $|z|\ll tB$. The difference of the conjugate cubes has absolute value $|q_i|\sqrt{|D|}\ll B\sqrt{|D|}$. Put $R=(B\sqrt{|D|})^{1/3}$. Inside radius $R$, the determinant bound gives angular separation $\gg P/R^2$ modulo sign for any distinct directions. Thus the count there is $O(1+R^2/P)$.

In a shell $L<|z|\le2L$ with $L\ge R$, the eligible angles occupy a bounded number of arcs of total length $O(R^3/L^3)$.

* For $z=(x,y)$ real use $|x-y|(x^2+y^2)\le2|x^3-y^3|$. The distance to the diagonal is $O(R^3/L^2)$.
* For $z=x+iy$ rotate by a sixth root of unity to within $\pi/6$ of the real axis. This changes the cube only by a sign. Now $3y^2\le x^2$, so $2|y|(x^2+y^2)\le|\operatorname{Im} z^3|$. This gives the same distance bound to one of three lines.

These are **real_width** and **complex_width** in Lean. With angular spacing $\gg P/L^2$, the cost per shell is $O(1+R^3/(LP))$. Sum over doubling radii. Since $|D|\ll B^4$, the cost per row and joint direction is at most
$$
 \ll 1+\log(2+CB/R)+R^2/P
 \ll \left(\frac{B^2}{\sqrt{|D|}}\right)^{1/3} k_3(f).
$$
In fact $B/R=(B^2/\sqrt{|D|})^{1/3}$ and $R^2/P=(B/R) f/(M_iK_i)$. The logarithm costs no extra power.

Given the three $\alpha_i$, the product has at most three cube roots in a quadratic field and a unique real cube root in each split component. Recover $q_i,v$ by coefficients, the $Y_i$ by signed cube roots of norms and $n$ by (2). Thus for fixed nonzero $D$ with all three norms nonzero the count, including multiplicities, is at most
$$
 \ll T_0^2\frac{B^2}{\sqrt{|D|}}
 \prod_{p^j\parallel f} C_1(j+1)^3 p^{3\lfloor j/3\rfloor}.
 \tag{6}
$$
The constant $C_1$ absorbs the bounded local choices. As in the [earlier conductor bound](PrimeProjections.md#a-uniform-conductor-bound), it is important to retain the local product.

By partial summation of the cited upper bounds for the two signs, including the separate split term,
$$
 \sum_{0<|D_0|\le Z}\frac{T_0^2}{\sqrt{|D_0|}}\ll\sqrt Z
$$
over fundamental discriminants and 1. Take $Z=C_2t^6B^4/f^2$ from (4). Summing (6) now costs at most
$$
 \ll t^3 B^4\prod_p\left(1+\sum_{j\ge1}
 C_1(j+1)^3p^{3\lfloor j/3\rfloor-2j}\right)\ll t^3B^4 .
$$
The first local exponent is $-2$ and for $j\ge2$ it is at most $-j$, so the product converges.

## Exceptional points

Two vanishing $Y_i,Y_j$ would give $q_i/q_j=(n_i/n_j)^3$ since every coordinate is nonzero. Reduce this fraction. The numerator and denominator of its cube root have size $O(B^{1/3})$ by the box on $q$. Swapping them and changing one sign gives a forbidden zero of $C_Q$ with the third coordinate zero, for all sufficiently large $B$.

This step needs the earlier strict bound $\|n\|<r$ **before scaling**. For example $Q=(1,1,2,3)$ has $m=r=5$. The point $(-5,0,0)$ is on every required line modulo 5 and has $Y=(-5,0,0)$ before scaling. It reaches the boundary. A first small test that allowed this boundary failed, so the test now caps the unscaled size at $r-1$.

### One zero norm and nonzero discriminant

If $Y_i=0$, the square identity for $W_i$ forces $D=f^2>0$ and $U=\pm vf$. In the split component where $\beta=U$, write $A_j$ for the components of the three $\alpha_j$. All are nonzero and divide $U^3$. Given $v,f$, this costs $B^{o(1)}$ choices by the divisor bound. The opposite component at $i$ vanishes. At each $j\ne i$,
$$
 Y_j^3=A_j(A_j\pm q_j f),\qquad Y_j^3\equiv A_j^2\pmod{|A_j| f},
 \qquad |Y_j|\ll B |A_j|^{1/3}.
$$
The congruence is **split_congruence** in Lean. The size follows from (4) and $f\ll B^2$.

For each prime power $p^e$, solutions of a single cube congruence occupy at most three classes modulo $p^{\lceil e/3\rceil}$. A zero right side gives one class. Otherwise the valuation $c$ of a solution is fixed with $3c<e$. Divide by $p^{3c}$. Unit solutions occupy at most three classes modulo $p^{e-3c}$. For $p\ne3$ this follows by simple lifting. At 3 the ratio of two roots is one modulo 3 and $\nu_3(z^3-1)=1+\nu_3(z-1)$ for $z\equiv1\bmod3$, $z\ne1$, by factorization. Multiplying the roots back fixes classes modulo $p^{e-2c}$, which suffices.

The Chinese remainder theorem gives at most $B^{o(1)}$ classes modulo a divisor of $|A_j| f$ of size at least $(|A_j| f)^{1/3}$. Thus each of the two remaining rows costs $O(B^{1+o(1)} f^{-1/3})$ choices, since $f\ll B^2$. Their other components are determined by the norms. Recover $n_i$ via $n_i U=-q_iY_jY_k$ and the other two coordinates by (2). Even counting all line multiplicities by $3^{\omega(|m|)}=B^{o(1)}$, the cost is
$$
 \ll B^{3+o(1)}\sum_{f\ll B^2}f^{-2/3}\ll B^{11/3+o(1)} .
$$
As a check, $Q=(1,1,2,3)$ and $n=(-2,-1,-4)$ before scaling give $D=9$, $Y=(0,3,-2)$, $U=-3$, $W=(-3,-12,7)$. The nonzero components are $(-3,-9,-1)$, with product $-27$. This example illustrates the identity without a height limit.

### Zero discriminant

If $D=0$ and $Y_i=0$ then $U=0$ and (2) forces another zero norm. Thus all three are nonzero. We have $Y_i=r_i^2$, $W_i=-2r_i^3$ for nonzero integers $r_i=-W_i/(2Y_i)$, since a rational number with integral square is integral. The [tangent point calculation](ExtraDigit.md#recovering-the-tangent-point) gives $U=-2r_1r_2r_3$ and $C_Q(1/r_1,1/r_2,1/r_3)=0$. For example $Q=(1,1,2,6)$, $n=(-2,-3,-5)$ before scaling give $Y=(1,1,1)$, $W=(-2,-2,2)$ and $U=2$. The reciprocal zero $(1,1,-1)$ is short, illustrating why the regularity cut is useful.

Write $r_i=t_0u_i$ with $t_0>0$ and primitive $u$. Let $d,e,g'$ be the positive pairwise gcds for pairs $12,13,23$. They are pairwise coprime. Permute rows so $d\ge e\ge g'$. Then
$$
 u=(de h_1,dg'h_2,eg'h_3),\qquad Z=(g'h_2h_3,e h_1h_3,d h_1h_2)
$$
with $Z$ a primitive integer zero proportional to the reciprocal vector. To see primitivity, at each prime sort the valuations of $u$ as $0,l,h$ with $l\le h$. The corresponding valuations of $Z$ are $h,h-l,0$.

The row of largest valuation in $u$ has coefficient divisible by $p^{\min(3(h-l),2h-l)}$, since its coordinate in $Z$ is a unit and every other term in the equation has that divisibility. The only possible positive valuation among the $h_i$ is $h-l$ in this row. By **excess** in Lean the exponent is at least $2(h-l)$. Thus $q_i=h_i^2 A_i$ for all three rows. By **reduce** in Lean the cubic equation becomes
$$
 A_1(g')^3 h_2h_3+A_2 e^3 h_1h_3+A_3 d^3 h_1h_2=3vdeg'.
$$
This determines $v$. Given $A_2,A_3$ it fixes $A_1$ if soluble modulo $de/\gcd(de,(g')^3 h_2h_3)$. The gcd is at most $|h_2h_3|$. Counting a residue class in $|A_1|\le CB/h_1^2$, and using $de\ll B$ by (4), the number of coefficient tuples for fixed $u$ is at most
$$
 \ll \frac{B^3}{|h_1h_2h_3|^2}
 \min\left(1,\frac{C_3(|h_2h_3|+h_1^2)}{de}\right).
$$
Here the $h_1^2$ term covers rounding and the $A_i$ are all nonzero. The common multiplier has at most $O(B/(de|h_1|))$ choices by (4). Equation (2) recovers $n$.

Use $2B^{7/16}<\|Z\|\le d|h_1h_2h_3|$ to insert the upper factor $(d|h_1h_2h_3|/B^{7/16})^{1/8}$. Bound the minimum by the second entry to the power $3/4$ and split the two numerator terms. In the $|h_2h_3|^{3/4}$ term the denominator exponents in $|h_i|$ are $23/8,9/8,9/8$. In the $|h_1|^{3/2}$ term they are $11/8,15/8,15/8$. All three sums converge. Summing $g'\le e$ leaves
$$
 \sum_{d\ge1}d^{-13/8}\sum_{e\le d} e^{-3/4}<\infty .
$$
The cost including line multiplicities is $O(B^{4-7/128+o(1)})$. Since $7/128>1/20$, the two exceptional estimates together with (6) prove the first half of (1).

## Passing to the dual lattice

For a radius $t$, use the product of the three tent functions $(1-|x_i|/t)_+$. Its Fourier transform at $y$ is $t^3\prod_i (\sin(\pi t y_i)/(\pi t y_i))^2$, with the ratio one at zero. It is nonnegative everywhere and at least $t^3(2/\pi)^6$ in the cube of radius $1/(2t)$. Poisson summation therefore gives
$$
 M(\Gamma^*,1/(2t))\le16\Delta t^{-3} M(\Gamma,t)
$$
since $(\pi/2)^6<16$. Equivalently apply Parseval to the periodization of the indicator of a cube of side $t$. The normalized overlap of two such cubes is the product of tents, so this use requires no smoothness at their faces.

Suppose $ht\le1/4$ and $N(\Gamma^*,h)>0$. Multiply one of these nonzero points by the smallest positive integer bringing its norm to at least $3h$. Its new norm is at most $4h$. Translate the nonzero points by $j$ times this new vector, for $0\le j\le\lfloor1/(16ht)\rfloor$. The copies are disjoint along a coordinate of maximum displacement by **disjoint** in Lean. Each lies within radius $h+1/(4t)\le1/(2t)$. Thus even when the initial set is empty,
$$
 N(\Gamma^*,h)\le256\Delta\,\frac h{t^2}\big(1+N(\Gamma,t)\big).
 \tag{7}
$$
Take $t=C_4\sqrt h$ with $C_4^2\ge512\sup\Delta$. For sufficiently small $h$, we have $t\le1$ and $ht\le1/4$. By integrality and **absorb** in Lean, $N(\Gamma^*,h)\le N(\Gamma,t)$. For the remaining $h\le1$ use the tent bound at $t=1/2$ and the bound on the number of patterns. This proves the second half of (1).

## Consequences for the signed sum

Fix the cutoffs in [the smooth count](HesseFrequencies.md#a-smooth-version-of-the-plane-count) and [the shorter period sum](ShortPeriods.md#the-new-period). In the latter notation $s=kg\le H^2$, so (1) applies. Expand each product of perpendicular line counts as a sum over actual line choices. The number of $d$ choices is bounded at fixed $H$. The normalized local factors and $B^6/r^2$ are bounded. For $\xi=B^2w/r\in\Gamma^*$ the real transform is evaluated at $\xi/K$ with $K\le12H^6$. Uniform smoothness and compact support give, for any $A>0$, a bound per summand of
$$
 C_A B^{-4}(1+\|\xi\|)^{-A},\qquad \|\xi\|\asymp\|w\|/B .
$$
Constants here and below may depend on **all** fixed cutoffs. The same bound applies separately to the two terms of [the quotient decomposition (3)](QuotientBias.md#what-to-estimate-next), including the explicit bias (4), since all extra finite factors are bounded.

By covering a large cube by unit-side cubes and subtracting a point in each occupied cube, $M(\Gamma^*,T)\ll T^3 M(\Gamma^*,1)$ for $T\ge1$. Sum in doubling shells using a decay exponent larger than $A+3$. This and (1) give a **bounded total absolute sum** and an absolute error
$$
 \boxed{O_A\big(h^{3/2}+B^{-1/20}+R^{-A}\big)}
 \tag{8}
$$
from omitting all nonzero frequencies outside $h\le\|w\|/B\le R$, for $0<h\le1\le R$. In particular one can study fixed annuli first, taking $B\to\infty$ before $h\downarrow0,\ R\to\infty$ and before removing the other cutoffs. The bound gives no sign cancellation on an annulus.

### Small sets of patterns and common divisors

For any at most $\theta B^4$ patterns their entire absolute contribution is
$$
 \ll \theta^{1/3}+B^{-1/60}.
 \tag{9}
$$
Indeed the preceding shell estimate and the tent bound reduce the cost per pattern to $O(B^{-4}M(\Gamma,1))$. For $0<t\le1$ we have $M(\Gamma,1)\ll t^{-2}M(\Gamma,t)$. If the unit cube points span a subspace of dimension at most two, cover its section by $O(t^{-2})$ pieces of diameter at most $t$ and take differences. Otherwise three independent points of norm at most one span a sublattice of bounded index, since $\Delta$ is bounded below. Its basis matrix has bounded inverse by the same determinant bound. Each coset therefore has only boundedly many points in the unit cube. Sum over the selected patterns using the first half of (1) to obtain $O(t^{-2}(\theta+t^3+B^{-1/20}))$. Choose $t=(\theta+B^{-1/20})^{1/3}$ if this is at most one, using the total bound otherwise.

For example, discard frequencies with a common coordinate divisor $b_0>Y$ coprime to $r$. Division by $b_0$ preserves all perpendicularity conditions. Within $\|\xi\|\le R$, the affected patterns therefore have a nonzero dual vector of norm at most $R/Y$. For $1\le R\le Y$ use (1) and (9) to bound their cost by
$$
 \ll (R/Y)^{1/2}+B^{-1/60}.
$$
Outside this range of frequencies use the large-radius tail in (8), with the radius expressed in $\xi$. This gives a vanishing cost as $B$ and then $Y$ increase, for example with $R=\sqrt Y$. The coprimality restriction matters. Division by a prime of $r$ can destroy its perpendicularity test.

## Reproduction and limits

[Lean source](TightLattice.lean) · [Activity text](TightLatticeActivity.txt) · [Integer test](check-tight-lattice.py) · [Exact output](TightLatticeCheck.json)

Run `python -I -B check-tight-lattice.py` in this directory with assertions enabled. It uses only the standard library. The point test checks the algebra and exceptional cases on small inputs, excluding rational cube ratios and allowing other short cubic zeros so the zero-discriminant calculation is exercised. It uses $5\le r\le95$, $s\le16$ and unscaled radius $\min(9,r-1)$.

| Check | Observations |
|---|---:|
| Coefficient tuples and patterns | 280 and 180 |
| Positive nonsquare, negative, split with nonzero norms | 2,040, 504, 98 |
| One zero norm, zero discriminant | 616, 120 |
| Lattices and tent inequalities | 87 and 1,698 |
| Transfer inequalities, including nonempty cases | 2,366 total, 1,876 nonempty |
| Points in disjoint translated copies | 176,108 |
| Cube inputs across 39 prime powers | 104,211 |

For the lattice tests the physical radius is an integer $K$ on $\Lambda$ and the dual radius is $a/r$ on $\Lambda^*$. The program checks (7) by cross multiplication and enumerates the translates. The cube tests group the input residues by the value of their cube before counting reduced classes.

The Lean file imports `FormalConjectures.Wikipedia.CohenLenstraHeuristics` and was checked with Lean 4.33.1 at formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It covers the two width inequalities, the split congruence, the square divisor exponent, the reduced cubic identity, the conductor inequality, separation of translates and absorption of the origin. The class-group estimates, counting arguments and limit passages are written mathematics. The finite tests give examples and consistency checks. The outstanding task here is cancellation of the signed weights on the remaining range.
