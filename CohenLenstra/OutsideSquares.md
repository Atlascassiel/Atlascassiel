# Large square divisors outside the determinant

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**For a fixed regular primary tuple the large-prime failures outside the determinant have small total weight, even after imposing a lattice of determinant directions.** The product of the direction modulus and the outside prime may reach $B^{7/3}$. This uses the tangent lines to a plane cubic. It also uses a uniform bound for exact zeros of the discriminant, where counting the prime divisors of a nonzero value would be invalid.

[Application to the weighted count](OutsideSquaresCount.md) · [Lean identities](OutsideSquares.lean) · [Exact tests](OutsideSquaresCheck.json)

## Variables and statement

Use the [seven integers](RankTwoReconstruction.md#the-integer-test) from [Carlo Pagano's parametrization, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). Write $b_0=(v,a,b,c)$, $n=(x,y,z)$, $m=abc-v^3$, $D=F(n)/m^4$, and
$$
L(X,Y,Z)=aX^3+bY^3+cZ^3-3vXYZ.
$$
The $A_i$ are $ayz-vx^2$, $bxz-vy^2$, $cxy-vz^2$. Assume $vabc m\ne0$ and $\|b_0\|_\infty\ll B$. Put
$$
\eta=1/6,\quad \tau=\eta/10000,\quad
N=B^2,\quad D_*=B^{5/2-\eta}=B^{7/3}.
$$
Let $d\mid |m|$ be squarefree, coprime to 6 and at most $D_*$. Let $\Lambda$ be one of the [direction lattices](DualCubicFrequencies.md#the-arithmetic-of-the-frequencies) of index $d^2 e$. At each prime of $d$ we impose a full allowed line or the zero subspace, with $e$ the product of zero-subspace primes. Suppose $e\le B^{20\tau}$ and $b_0$ is regular in the [frequency estimate](DualCubicFrequencies.md#a-lattice-estimate-with-the-zero-subspaces-included), meaning there are no nonzero integer zeros of $L$ of sup norm at most $2B^{1/2-\eta/2}$. Put
$$
\theta=\tau/10,\qquad P=D_*/d.
$$
We estimate the sum, over $B^\tau<p\le P$ with $p\nmid mvabc$, of the counts of $n\in\Lambda$, $\|n\|_\infty\le C N$, for which either
$$
p^2\mid F(n),\qquad\text{or}\qquad
p\mid F(n),\ \ p\mid A_i(n)\ \text{for some }i.
$$
We take **nonzero** $n$. The sum times $d^2/N^3$ is
$$
\ll B^{-\theta+o(1)}.
\tag{1}
$$
## Why the discriminant curve is irreducible

Over an algebraic closure of characteristic zero or characteristic $p>6$ with $p\nmid mvabc$, the cubic $L=0$ is smooth. If its three partial derivatives vanish, a zero coordinate forces all three zero and nonzero coordinates force $abc=v^3$. A smooth plane cubic is irreducible, since any two components would intersect by Bézout.

For the line $xX+yY+zZ=0$ with $z\ne0$, parametrize it by $(zS,zT,-xS-yT)$. Restricting $L$ gives a binary cubic with coefficients
$$
(a z^3-c x^3,\ 3x(vz^2-cxy),\ 3y(vz^2-cxy),\ b z^3-c y^3).
$$
Its discriminant is exactly $-27 z^6 F(x,y,z)$. The [first two Lean identities](OutsideSquares.lean) verify these polynomial equalities. Permuting coordinates covers every other line. A multiple root of the binary cubic is equivalent to tangency. Thus $F=0$ in the dual plane is the image of the smooth cubic under the map taking a point to its tangent line. This is an irreducible set. The polynomial has no repeated factor, by the [separable slice at $y=1,z=0$](LongProductsResidues.md#when-the-determinant-is-a-unit). Hence the sextic $F$ is absolutely irreducible.

Two consequences are useful.

* There are $O(p)$ projective zeros of $F$ modulo $p$, by the polynomial root bound in affine charts. For any fixed nonzero vector $u\bmod p$ the number also satisfying $\nabla F\cdot u=0$ is at most 30. Indeed this polar derivative is a nonzero form of degree five, so apply Bézout. If it were zero identically, change coordinates to make it the last partial derivative. Since $p>6$ the sextic would depend on only two variables and would factor over the algebraic closure. This argument also bounds all singular points. The intersection with any $A_i=0$ has at most 12 points by the same theorem.
* In any integral basis of a full lattice the transformed sextic is irreducible over $\mathbb Q$. By [D. R. Heath-Brown, Theorem 3, equation (1.9)](https://arxiv.org/pdf/math/0405392#page=3), there are $O_\epsilon(H^{1/3+\epsilon})$ primitive integer directions of height at most $H$ on it. The constant is uniform in the coefficients. Summing over integer multiples gives $O(H)$ nonzero solutions of height at most $H$, on choosing $\epsilon<2/3$. Indeed $\sum_{k\le H}(H/k)^{1/3+\epsilon}\ll H$.

## The lattice of one smooth projective zero

For a smooth projective zero choose an integer lift $r$ of a representative. All vectors reducing to its line have the form $n=t r+p u$. Write $F(r)=p f$. The binomial expansion gives
$$
F(t r+p u)\equiv p t^5(t f+\nabla F(r)\cdot u)\pmod{p^2}.
$$
When $p\nmid t$, divisibility by $p^2$ is equivalent to
$$
t f+\nabla F(r)\cdot u=0\bmod p.
\tag{2}
$$
This linear condition defines a sublattice of index $p$ inside the preimage of the line, hence of index $p^3$ in $\mathbb Z^3$. It is independent of the representation since $t$ can change by $p k$ only with a corresponding change $u\mapsto u-k r$, and $\nabla F(r)\cdot r=6F(r)$. It is onto as a functional because the gradient is nonzero. Include all the lattice points even when $p\mid t$ for this upper bound. For a point $n=p u$ membership then requires $\nabla F(r)\cdot u=0\bmod p$.

At singular projective zeros and at the intersections with $A_i=0$ use the entire preimage of the line, of index $p^2$. Also include $p\mathbb Z^3$ for vectors reducing to the origin. Intersect each lattice with $\Lambda$. As $(p,d)=1$, the index of the intersection is $d^2 e$ times the displayed index by the Chinese remainder theorem. Denote the resulting list at $p$ by $\mathcal L_p$. There are $O(p)$ entries of relative index $p^3$ and $O(1)$ of relative index $p^2$. They cover the two events of (1).

## How many short vectors are exact zeros?

Every $n\in\Lambda$ satisfies $d\mid A_i(n)$ for all three rows. This includes the shared-prime chart by direct substitution. Over $\mathbb Z$ a nonzero $n$ cannot have all $A_i=0$. A zero coordinate would force all the others zero and otherwise multiplication gives $abc=v^3$. Thus the Euclidean length $\lambda_1$ of a shortest nonzero vector satisfies
$$
\lambda_1\gg\max(1,\sqrt{d/B}).
$$
A basis of $\Lambda$ can be chosen so that the coefficient vector of each $n$ of length $O(N)$ has height $O(N/\lambda_1)$. Here is a short proof. Take a primitive shortest vector as first basis vector and project the lattice orthogonally along it. Each nonzero projected vector has length at least $\sqrt3\,\lambda_1/2$, since a lift can be reduced to component at most $\lambda_1/2$ along the first vector. Repeat in the projected lattice. Shortest vectors are primitive, so the projected groups are lattices and the chosen vectors lift to a basis. Reduce the lifts successively so that their components along each earlier orthogonal basis direction are at most half its orthogonal length. Then solve for the coefficients in reverse order. The last coefficient is $O(N/\lambda_1)$ and each preceding one is bounded by the same order plus half the sum of the later absolute coefficients.

The uniform plane-curve estimate now gives
$$
\#\{n\in\Lambda:0<\|n\|_\infty\le CN,\ F(n)=0\}
\ll N\min(1,\sqrt{B/d}).
\tag{3}
$$

## Summing the lattices

Use boxes centered at zero. If the points in the box of radius $CN$ of some $\mathcal L\in\mathcal L_p$ span three dimensions, their number is $O_C(N^3/[\mathbb Z^3:\mathcal L])$. Indeed three independent such vectors generate a sublattice whose fundamental parallelepiped fits in a box of radius $3CN$. In each coset translate that parallelepiped by the points in the box, compare volumes and sum over the sublattice index. Summing these full-dimensional estimates with factor $d^2/N^3$ costs $O(\sum_{p>B^\tau}p^{-2})=O(B^{-\tau})$.

For the other lattices set $R=N B^{-\theta}$. The points under consideration lie in a plane or a subspace of smaller dimension. Partition their section of the box into $O_C((N/R)^2)$ sets of diameter at most $R$ by a grid in that subspace. Subtract one point in each occupied cell. The number of points is bounded by
$$
O_C\left(B^{2\theta}\big(1+\#\{w\in\mathcal L:0<\|w\|_\infty\le R\}\big)\right).
$$
There are $O(P^2)$ lattices in all, so the constant terms after normalization cost
$$
\ll B^{2\theta}d^2 P^2/N^3=B^{2\theta-4/3}.
$$

It remains to count incidences of **short nonzero** $w\in\Lambda$ with the lists $\mathcal L_p$. Put $V_\Lambda(R)=\#\{w\in\Lambda:0<\|w\|_\infty\le R\}$. We have
$$
V_\Lambda(R)\ll R^3/(d^2 e).
$$
Indeed the [short generators](DualCubicFrequencies.md#counting-the-next-digit-by-short-translations) for a regular tuple and $e\le B^{20\tau}$ have size $O(N B^{-50\tau})$. They supply three independent vectors of length $O(R)$. Apply the full-dimensional volume comparison at radius $R$.

* If $w\not\equiv0\bmod p$, its line is fixed and it belongs to at most a constant number of the lattices at $p$. Membership forces $p\mid F(w)$. When $F(w)\ne0$ there are $O_\tau(1)$ such primes since $|F(w)|\ll B^{16}$ and $p>B^\tau$. The exact zeros may meet all $P$ candidate primes and we charge them separately using (3).
* If $p\mid w$ coordinatewise but $p^2\nmid w$ coordinatewise, the membership test (2) and the polar derivative bound give at most 30 smooth lattices, in addition to $O(1)$ others at $p$. A nonzero short $w$ has $O_\tau(1)$ prime divisors above $B^\tau$.
* If $p^2\mid w$ coordinatewise, allow all $O(p)$ lattices. Since $p\nmid d$, such vectors are counted by $V_\Lambda(R/p^2)$. On each ray of the lattice the number of nonzero multiples in the smaller box is at most $1/p^2$ times the number in the larger one, by the floor function. Thus the cost here is at most $O(V_\Lambda(R)\sum_{B^\tau<p\le P}1/p)=O_\tau(V_\Lambda(R))$, using the reciprocal prime bound.

The part charged to $V_\Lambda(R)$ therefore costs $O(B^{2\theta} R^3/N^3)=O(B^{-\theta})$ after normalization. The part charged to (3) costs
$$
\ll B^{2\theta}\frac{d^2}{N^3} P N\min(1,\sqrt{B/d})
\le B^{2\theta-7/6}\sqrt d .
$$
If the prime interval is nonempty, $d\le B^{7/3-\tau}$. This last contribution is at most $B^{2\theta-\tau/2}=B^{-3\theta}$. This is why the estimate includes the endpoint $D_*=B^{7/3}$. It completes (1).

## Verification

The [Lean file](OutsideSquares.lean) checks the binary section and its discriminant, the linear factor of the lift and the change of its representative. The incidence argument and the uniform curve estimate are separate from these identities.

Run **python -I -B check-outside-squares.py**. The [program](check-outside-squares.py) generates all tangent lines from projective cubic points and compares them to the projective zeros of the original sextic. At each smooth direction it compares the linear criterion for every unit multiplier and every next digit with direct evaluation modulo $p^2$. It separately counts the zero multipliers in the enlarged lattice. No division by a nonunit is needed.

For $(v,a,b,c)=(2,3,4,1)$ at $7,11,13,17,19$ and $(15,8,8,-20)$ at $11,13,17$, it finds 93 smooth and 18 singular projective directions. All 5,263,152 tested lifts with unit multiplier agree. At 7 in the first example there are three smooth and three singular directions, so treating all directions as smooth would miss part of the problem. [Exact output](OutsideSquaresCheck.json) · [Application](OutsideSquaresCount.md)
