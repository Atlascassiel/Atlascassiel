# Why the width can be fixed

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

This is the detailed written proof of [the two bounds in (1)](FixedWidth.md#from-witnesses-to-distinct-fields). The first part shows there are enough witnesses for the score to work. The second bounds how many there can be. The two bounds serve different purposes. Only the second lets us replace the count by a remainder of controlled size.

I use the coordinates of Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17), [the earlier representative count](RankWindow.md) and [the second cubic direction](RankLift.md). The [Lean results](FixedWidth.lean) and [exact tests](FixedWidthCheck.json) cover the steps specified in [the main note](FixedWidth.md#finite-checks). The estimates here await independent review.

Throughout $X\le d<2X$, $D=-d$ is fundamental and $R$ is an integer in $R_*\le R\le X^{1/7}$ for an absolute sufficiently large $R_*$. We can assume $R\ge7$ and $\sqrt d>4R$. All implied constants below are independent of $R,X$ unless a subscript indicates otherwise.

## Exceptional classes

For each $D$ let $K_D$ count nonidentity classes killed by three that meet either of these conditions.

* The least norm is below $H_0\sqrt d/R$ with $H_0$ the large absolute constant chosen below.
* More than $10^{-6}R$ primitive ideals in the specified norm interval have $p^2\mid Yq$ for some prime $p>R$. Here $Y$ is the norm and $q$ is the coefficient of $\sqrt D/2$ in a generator of the cube.

I claim $\sum_D K_D\ll X/R$. The first part follows from [the short class count](RankWindow.md#the-classes-that-can-cause-errors). I give the details for the second because a bound on the number of prime factors of a typical integer would still require a growing width.

Write $Z=R\sqrt X$ and $Q_*=4 Z^{3/2}/\sqrt X$. We count all the offending ideals over all the classes. Choose the sign of the cube generator so that
$$
 w^2+dq^2=4Y^3,\qquad Z/2\le Y<2Z,\qquad 1\le q\le Q_*.
$$
The last bound follows from $Y<R\sqrt d$. Each $(Y,q,w)$ determines at most one ideal by unique ideal factorization. The [primitive norm calculation](RankWindow.md#the-classes-that-can-cause-errors) bounds the number of possible residues of $w\bmod q^2$ by
$$
 8\,B_q(Y),\qquad B_q(Y)=\prod_{\substack{\ell\mid q\\\ell>2}}
 \left(1+\left(\frac{Y}{\ell}\right)\right),
$$
with $\ell$ prime. This calculation uses primitivity and the cube equation, so applies to the whole annulus here. Each residue contributes $O(1+X/Z^{3/2})=O(X/Z^{3/2})$ integers by the interval for $w$ near $\pm2Y^{3/2}$, since $R\le X^{1/7}$.

The nonnegative $B_q$ has mean one over its period, the odd radical of $q$. This period is at most $Q_*\ll Z$. The total of $B_q(Y)$ over the offending pairs $(Y,q)$ is $O(ZQ_*/R)$, as follows.

1. If $p^2\mid q$, use $O(Z)$ per $q$ and sum $Q_*/p^2$ over $p>R$.
2. If $p\mid Y,q$, the mean of $\mathbf1_{\{p\mid Y\}}B_q(Y)$ is $1/p$ over the same period. The $p$ factor is one at zero. This costs $O(Z/p)$ per such $q$ and the sum is again bounded as claimed.
3. If $p^2\mid Y$ and $p\nmid q$, first take $p\le X^{1/16}$. The enlarged period is at most $p^2 Q_*\ll Z$, since $Q_*/Z\ll X^{-1/4} R^{1/2}$. Its mean with this restriction is $1/p^2$. For the remaining primes $p>\max(R,X^{1/16})=B$, bound $B_q(Y)$ by the divisor count of $q$. Their contribution is
$$
 \ll ZQ_*\log X\sum_{p>B}p^{-2}
 \ll \frac{ZQ_*\log X}{B\log B}\ll ZQ_*/R .
$$
For this last prime sum use doubling intervals. Each $(n,2n]$ contains $O(n/\log n)$ primes by their divisibility into the middle binomial coefficient $\binom{2n}{n}\le4^n$.

Multiplication by $O(X/Z^{3/2})$ gives $O(X)$ offending ideals. Divide by $10^{-6}R$ to prove the claim.

### Enough ordered pairs

For an ordered independent pair $C_1,C_2$ take $C_3=(C_1C_2)^{-1}$ and $C_4=C_2/C_3$. Its contribution to $N_D$ is twice the number of passing triples in the specified classes. In every case this is at most $2(8R)^3=1024R^3$ by [angular separation](RankWindow.md#primitive-rays-at-the-smaller-scale).

If none of the four is exceptional, the contribution is between $0.3R^3$ and $1.8R^3$. Here is how the earlier estimate changes.

* Use the [primitive ray estimate](RankWindow.md#primitive-rays-at-the-smaller-scale) with shortest length times $\sqrt R$ at least $\sqrt{2H_0}$. Impose both old exclusions only up to $R$. The [finite-prime argument](RankWindow.md#enforcing-the-two-gcd-conditions) uses a fixed prime cutoff followed by an arbitrarily large $H_0$. For primes beyond the fixed cutoff up to $R$ the normalized loss is bounded by a constant times the reciprocal cutoff. These estimates do not require $R$ to grow with $X$. The limiting coefficient, including the signs and division by two, is at least $0.343381$ by [the local product bounds](PairRank.md#from-local-bounds-to-the-global-count). Make these approximation losses smaller than $0.03$ in total. The upper bound follows even without prime tests since $(54/\pi^3)<1.8$ and the ray error tends to zero with $H_0$.
* Discard triples with a bad ideal from the second condition defining $K_D$. Including multiplicity this costs at most $2\cdot3\cdot10^{-6}R(8R)^2<0.001R^3$. No list of large prime divisors of an integer built from two different ideals is needed.
* The [angular formula](OneVector.md#removing-small-determinants-without-a-weight) for $m$ shows that failure of its size cutoff implies $|\prod\sin(3\theta_i)-\sin^3(\sum\theta_i)|\le3\tau$. The sublevel argument there gives first-angle length at most $13\cdot6(3\tau)^{1/3}$. Indeed each of the two endpoints of the value range has at most six preimages in a full period. For any subinterval of length $l\le1$ the sine identity there gives $3l^3/(4\pi^3)\le4\cdot3\tau$ by $\sin t\ge2t/\pi$ on $[0,\pi/2]$. No interval can have length one. Failure of the length cutoff for $n$ implies $|\sin(\sum\theta_i-3\theta_1)|\le2\tau$ by the [formula for $n_1$](RankWindow.md#ensuring-recovery-from-the-first-vector). The zeros of $v$ and the individual $n_i$ add boundedly many angles. With $\tau=2^{-120}$ these cuts together cost less than $0.005R^3$ by the same ray estimate and $8R$ bound, taking $H_0$ and then $R_*$ sufficiently large. The fourth class already passes the least-norm test.

For $T=T_D=3^{r_D}$ there are $(T-1)(T-3)$ ordered independent pairs. Each of the four class labels is uniform on nonzero classes as the pair varies. When $100000K_D\le T-1$ the normalized count is therefore between $(T-1)(T-3)/4$ and $2(T-1)(T-3)$, by [the previous mixture calculation](RankWindow.md#charging-the-errors-to-short-classes). In ranks zero and one the count is zero. The same argument gives $|W_D-\max(T_D-3,0)|\le5400000K_D$ for every field. This proves the error half of (1).

## Normalize the four coefficients

The remaining goal is $\sum_D N_D\ll XR^6$. It suffices to upper bound the number of passing integer tuples. The [reconstruction formulas](RankTwoReconstruction.md#reconstruct-the-generators) determine the field and signed inputs uniquely. Write $Q=(v,q_1,q_2,q_3)$,
$$
 t=\gcd(v,q_1,q_2,q_3),\quad Q_0=Q/t=(v_0,a,b,c),\quad
 m_0=abc-v_0^3,\quad M_0=|m_0|,\quad V=3R^{3/2}X^{1/4}.
$$
Then $m=t^3m_0$, $1\le t\le V$ and $\|Q_0\|_\infty\le V/t$. The prime tests make $t$ squarefree, supported on primes greater than $R$. At each such prime all the $Y_i$ are units and $a,b,c$ are units. The identity $v\alpha_i=q_i\beta+Y_i n_i$ gives $t\mid n_i$. Write $n_0=n/t=(x,y,z)$ and $(a_1,a_2,a_3)=(a,b,c)$. For cyclic indices the equations are
$$
 a_i n_{0,j} n_{0,k}-v_0 n_{0,i}^2=m_0Y_i,\qquad
 v_0\alpha_i=a_i\beta+Y_i n_{0,i}.
 \tag{5}
$$
With the [sextic polynomial $F$](RankWindow.md#the-integer-count) in the formula for $D$, homogeneity gives
$$
 F(Q_0,n_0)=m_0^4 t^2D .
 \tag{6}
$$
In particular $F$ vanishes modulo the primes of $t$ that do not divide $M_0$. Keeping this condition will save a power of $t$.

Use the complex linear map $\mathcal A(e)=\sum_i e_i L_i$ from [the ideal calculation](OneVector.md#why-one-vector-suffices). Its kernel is the real line through $n_0$. Put $J_i=I_j\overline I_k$ cyclically and $\mathcal I=L_1 J_1^{-1}$. The columns satisfy
$$
 \mathcal A(\mathbb Z^3)\subseteq\mathcal I,\qquad
 (L_i/L_1)=J_i/J_1,\qquad
 \min_{0\ne z\in\mathcal I}|z|^2=a(C_4)
$$
by [the missing class identity](RankLift.md#why-the-lattice-still-separates-different-inputs). Ideals or local divisibility for this complex lattice can be read after division by $L_1$.

For each $Q_0$ we construct a finite list of full lattices $\Lambda\subseteq\mathbb Z^3$. Every witness belongs to one for which
$$
 [\mathbb Z^3:\Lambda]=M_0^2,\quad
 n_0\text{ is primitive in }\Lambda,\quad
 \mathcal A(\Lambda)\subseteq M_0\mathcal I .
 \tag{7}
$$
The last assertion is relative to the witness. We only need one such witness to bound the total number in its lattice. We use inclusion, since normalization can destroy equality.

## Local lattices

At $p^e\parallel M_0$ we need index $p^{2e}$ and the corresponding local inclusion in (7). The local choices combine by the Chinese remainder theorem. At a prime outside $M_0$ no restriction is needed. There $n_0$ cannot be divisible by $p$ in all three coordinates, since (5) would force $p^2\mid Y_i$ for every $i$ at a large prime, and the old primitivity test excludes it at a small prime.

### A prime dividing the leading coefficient

Suppose $p\mid v_0$. It is larger than $R$, does not divide $t$, and divides at least one of $a,b,c$. Exactly one is divisible by $p$. Indeed if two vanish, their $Y_i$ are units and those two $\alpha_i$ are scalar units modulo $p$. Also $\beta$ is scalar. The identity $\alpha_1\alpha_2\alpha_3=\beta^3$ forces the third $\alpha_i$ to be scalar as well. This contradicts primitivity of $Q_0$.

Relabel so $p\mid a$. Then $p\parallel a$ by the prime-square test and $e=1$. By (5), $p\mid x$ and $p\nmid yz$ since $p\parallel m_0$ and $p\nmid Y_1$. Merely subtracting the two norm equations can leave a factor of $v_0$ to cancel modulo $p$. Instead cancel it first over the integers, using the trace equations in (5),
$$
 2(bz^3-cy^3)=m_0(cw_2-bw_3).
 \tag{8}
$$
This [checked identity](FixedWidth.lean) gives $b(z/y)^3=c\bmod p$. There are at most three lines $(0,1,l)$. The inverse image of each line has index $p^2$. For the line of our witness every vector is a multiple of $n_0$ plus an element of $p\mathbb Z_p^3$. This proves the inclusion and primitivity locally.

### Unit leading coefficient

Suppose $p\nmid v_0$. Then $a,b,c$ are all units. If $n_0$ has a unit coordinate, all three are units by (5). We get the ordinary line condition of [the initial test](RankWindow.md#the-integer-count) modulo $p^e$. This is the only possibility for $p\le R$.

Consider now $p\mid n_0$ coordinatewise, so $p>R$. If one $Y_i$ is a nonunit then all three are nonunits since $v_0\alpha_i\equiv a_i\beta\bmod p$. Each $Y_i$ has valuation exactly one. By primitivity the prime cannot be inert, and ramification would force $p\mid q_i$ by [the local cube root criterion](RankTwoReconstruction.md#reconstruct-the-primitive-ideals), contradicting $p^2\nmid Y_iq_i$. So $p$ splits. The three ideals must be divisible by the same prime above $p$ since the $\alpha_i$ reduce to scalar multiples of one another. They have valuations $(1,0)$ after ordering the factors. Each $\alpha_i$ and $\beta$ has valuations $(3,0)$.

In this case $\gamma_i=\beta\overline{\alpha_i}/Y_i$ has valuations $(2,2)$. Hence $p^2\mid n_0$ since $p\nmid t$ here. Equations (5) imply $e\ge3$. Each $J_i$ locally equals $(p)$. Set $r=1$ in this case and $r=0$ otherwise. For either choice write
$$
 N=n_0/p^{2r},\qquad Z_i=Y_i/p^r,\qquad
 m'=m_0/p^{3r},\qquad e'=e-3r,\qquad \mathcal A'=\mathcal A/p^r .
$$
All columns of $\mathcal A'$ belong to $\mathcal I$ locally. The equations become
$$
 a_i N_jN_k-v_0 N_i^2=m'Z_i .
$$
Let $s$ be the minimum of the three valuations of $N$. When $s>0$ all $Z_i$ are units. Thus $2s\le e'$. We describe a local lattice for $N$ of index $p^{2e'}$.

Set $g=p^s$ and $H=p^{e'-2s}$. When $H>1$ the primitive vector $N/g$ modulo $H$ has all coordinates units and generates a line
$$
 (1,l,k),\qquad al^3=b\bmod H,\quad k=v_0/(al)\bmod H .
$$
For $H=1$ take the empty condition. When $s=0$ this suffices. Otherwise one more congruence is needed. Here is why [the lifting argument](RankLift.md#why-the-second-row-has-full-precision) still applies in the presence of $t$ and $r$.

* Modulo $p^s$, the ratios $\alpha_i/\beta$ are scalars $a_i/v_0$. Indeed the error in $v_0\alpha_i/\beta$ is $Y_i n_{0,i}/\beta$. For $r=0$ the denominator is a unit. For $r=1$ the numerator is divisible by $p^{s+3}$ and the denominator has valuations $(3,0)$.
* The norm ratio is $Z_i^3/(Z_1Z_2Z_3)$. Therefore with $\lambda=Z_1c/(v_0 Z_3)\bmod g$ the relations are $b\lambda^3=a$ and $\mu=a/(v_0\lambda)=Z_1b/(v_0Z_2)\bmod g$. The column ratios $L_2/L_1,L_3/L_1$ reduce to $\lambda,\mu$. These follow from the same [square and product identities](RankLift.lean).
* Lift $\lambda$ uniquely to $L\bmod p^{e'}$ with $bL^3=a$, and set $K=a/(v_0 L)$ there. Then
$$
 N_1+L N_2+K N_3=0\bmod p^{e'}.
$$
Indeed the sum first vanishes modulo $p^{2s}$ by $\mathcal A'(N)=0$. Multiplying by $v_0(N_1-LN_2)$ gives a multiple of $p^{e'+s}$ by the [difference identity](RankLift.md#why-the-second-row-has-full-precision) with $m',Z_i$ in place of $m,Y_i$. The second difference works as well. One difference has valuation $s$ since $p\ne3$. This argument uses no relation between the unit part of $m'$ and the product $abc-v_0^3$ except its divisibility by $p^{e'}$.

Take the lattice $\Lambda'$ of multiples of $g$ whose quotients lie on the line modulo $H$ and which satisfy the extra congruence when $s>0$. The primitive input gives the compatibility condition modulo $H$ when both tests apply. The [triangular basis](RankLift.md#the-expanded-test) gives index $p^{2e'}$. The vector $N$ is primitive in $\Lambda'$ since $N/g$ is primitive at $p$. For $b'\in\Lambda'$ one has
$$
 b'=jN+p^{e'-s}z
$$
for some local scalar $j$ and vector $z$. The last row gives $z_1+Lz_2+Kz_3=0\bmod p^s$ when $s>0$, so $\mathcal A'(z)\in p^s\mathcal I$. For $s=0$ this follows directly from the columns. Thus $\mathcal A'(\Lambda')\subseteq p^{e'}\mathcal I$. The desired lattice for $n_0$ is $p^{2r}\Lambda'$, of index $p^{6r+2e'}=p^{2e}$. Its image under $\mathcal A$ is contained in $p^{3r+e'}\mathcal I=p^e\mathcal I$. This proves (7), including the case $e'=0$ where $\Lambda'$ is the full local lattice.

### How many labels at a prime

Let $\rho_p$ count roots of $al^3=b\bmod p$ in the unit case. For $p>3$ set $f(e)=1+3\lfloor e/2\rfloor$ for nonnegative $e$. At $r=0$ the local choices are at most $\rho_p f(e)$ by simple lifting and inversion of the second cubic. At $r=1$ they are at most $\rho_p f(e-3)$ when $e>3$. At $e=3$ the rescaled modulus is one and this branch costs **one even if $\rho_p=0$**. We can therefore use
$$
 \rho_p\left(f(e)+\mathbf1_{\{e\ge3\}} f(e-3)\right)+\mathbf1_{\{e=3\}},
 \tag{9}
$$
omitting the out-of-range term. This is at most $4^e$, grows at most linearly in $e$ and equals $\rho_p$ at $e=1$. At 2 and 3 only the ordinary line is used, with at most three roots at the whole prime power by [the unit calculation](RankWindow.md#how-many-roots-are-tested). At primes dividing $v_0$ and $M_0$, use weight three once, even if we ignore further restrictions for an upper bound.

Write $\mathcal W(Q_0)$ for the product of these majorants. It includes at least the number of possible lattices. The case $M_0=1$ uses weight one. For $\|Q_0\|_\infty\le B$ we have $\mathcal W\ll_\epsilon B^\epsilon$ for every $\epsilon>0$, by linear growth of the local factors and $M_0\le 2 B^3$. We also need a bound uniform on average without this power loss.

## How many vectors in a lattice

Fix $t,Q_0$ and one lattice in (7). Let $Z=R^2\sqrt X/t$. Every successful $n_0$ satisfies
$$
 \|n_0\|_2\asymp Z,\qquad M_0\gg R^{9/2}X^{3/4}/t^3 .
$$
The constants may depend on the fixed $\tau$. If there is any assigned witness, choose it and use its map $\mathcal A$. For every lattice vector $b$ nonparallel to $n_0$, (7) and the least-norm test give
$$
 \begin{aligned}
 M_0\sqrt{a(C_4)} &\le |\mathcal A(b)|
 \le\sqrt{3}R\sqrt d\,\mathrm{dist}(b,\mathbb R n_0),\\
 \mathrm{dist}(b,\mathbb R n_0)&\gg R Z/t^2\gg Z/t^2 .
 \end{aligned}
 \tag{10}
$$
A nonzero parallel vector has length at least $\|n_0\|_2\gg Z$ by primitivity. Thus $Z/t^2$ is a common lower bound up to a constant. This estimate uses one successful input and restricts the entire lattice.

Take a ball of radius $C_0 Z$ containing all allowed vectors. If the lattice points in the ball span a line, it contains at most two primitive possibilities. If they span a plane, projection along $n_0$ onto its orthogonal complement in the plane gives points spaced by $\gg Z/t^2$ by (10). On each fiber there are $O(1)$ choices by primitivity and $\|n_0\|\asymp Z$. This gives $O(t^2)$ candidates.

If the span is three-dimensional, use an LLL basis with parameter $3/4$. Its Gram–Schmidt lengths $l_1,l_2,l_3$ satisfy $l_i\le\sqrt2\,l_{i+1}$ and $l_3\le C_0Z$ since the ball spans. Back substitution with size-reduction coefficients at most $1/2$ bounds the integer coordinates by constants times $Z/l_i$. Sort the three bounds as $B_1\ge B_2\ge B_3\ge1$, permuting the basis. Then
$$
 B_1\ll t^2,\qquad B_1 B_2 B_3\ll Z^3/M_0^2 \ll t^3/R^3\le t^3.
 \tag{11}
$$
The first inequality uses $l_1\gg Z/t^2$ from (10) and the adjacent-length bounds. The second follows by multiplying the lengths. Enlarging any bound to one costs only an absolute factor.

### A saving from the common factor

Write $w=\gcd(t,M_0)$, $l=t/w$. Both are squarefree. At $p\mid l$, $a,b,c,m_0$ are units and $p>6$. The basis is invertible modulo $p$ since its determinant is $\pm M_0^2$. Equation (6) requires $F(Q_0,n_0)=0\bmod p$.

This sextic does not vanish identically on any plane through the origin over the algebraic closure. To see this use [the binary cubic discriminant identity](OutsideSquares.md#why-the-discriminant-curve-is-irreducible). The zeros in the projective dual plane are the tangent lines of
$$
 a U^3+b V^3+c W^3-3v_0 U V W=0 .
$$
The cubic is smooth since $abc$ is a unit and $abc\ne v_0^3$. This includes $v_0=0\bmod p$. The same binary discriminant identity holds in that case by its polynomial proof. A line in the dual curve would be the whole curve by irreducibility of the smooth cubic and its image. Then all tangents would go through a fixed point. The corresponding linear combination of the three first partial derivatives would vanish on the cubic, impossible for a nonzero quadratic. It is nonzero by the three pure square coefficients. This proves the assertion.

Fix the third lattice coordinate. As a polynomial in the first two, $F$ has nonzero homogeneous part of degree six modulo each $p\mid l$, by the plane assertion. For all but at most six residues of the second coordinate it is a nonzero polynomial in the first coordinate. At those ordinary residues at most six first coordinates work. For each pair let $e\mid l$ be the product of the primes where the second coordinate is exceptional. Count the second coordinate first modulo $e$, then the first modulo $l/e$ for each actual second coordinate. By the Chinese remainder theorem there are at most
$$
 \ll 6^{\omega(l)}
 \sum_{e\mid l}(1+B_2/e)(1+B_1/(l/e))
 \ll_\epsilon t^\epsilon(B_1B_2/l+B_1)
$$
such pairs. The term $B_1$ includes the boundary errors. Since $(B_1B_3)^2\le B_1(B_1B_2B_3)\ll t^5$, multiplication by $O(B_3)$ gives the upper bound
$$
 \boxed{\displaystyle \ll_\epsilon t^\epsilon(t^{5/2}+t^2\gcd(t,M_0))}
 \tag{12}
$$
per lattice in every dimension. Without (6) the volume bound alone could cost $t^3$, which would leave a harmonic sum.

## Average number of local choices

For $1\le w\le B$ squarefree with primes greater than 6 I obtain
$$
 \sum_{\substack{\|Q_0\|_\infty\le B,\ m_0\ne0\\
 w\mid m_0,\ \gcd(w,v_0)=1}}\mathcal W(Q_0)
 \ll B^4 w^{-1/2}.
 \tag{13}
$$
The sum may be restricted to the nonzero primary entries of interest. For $w>B^{1/32}$ fix $v_0,a,b$. The fourth coordinate $c$ lies in one class modulo $w$ because the three fixed entries must be units there. This gives $O(B^4/w)$ tuples. Apply $\mathcal W\ll B^{1/64}$ to prove (13). It remains to handle $w\le B^{1/32}$. We can assume $B$ sufficiently large.

Here are the changes needed in [the box sieve](RankWindow.md#a-finite-sieve-bound) and [its prime-power extension](RankLift.md#counting-the-expanded-search). Ignore 2 and 3 at constant cost. Call a prime a hit when it divides $m_0$. At a unit hit, $p\nmid v_0$, and $a,b,c$ are units. At a nonunit hit $p\mid v_0$ and $p\mid abc$.

* A unit hit has density $g(p)=(p-1)^3/p^4$. Its weight $\rho_p$ has the same complete-period mean after multiplication by the indicator of this hit. Indeed choose $v_0,a,b$ among units and force $c$. Summing the number of roots over $b$ gives $p-1$ at fixed $a$. Prescribing $p^e\mid m_0$ instead costs a factor $p^{1-e}$ since the extra digits of $c$ are forced. Thus summing (9) for these divisibility conditions over $e\ge1$ gives total mean $g(p)(1+O(1/p))$. We select the actual exponent before majorizing its count by divisibility.
* A nonunit hit has density at most $3/p^2$, by imposing $p\mid v_0$ and $p$ dividing one of the other entries. Its full local weight is at most three. Use modulus $p$ only. Thus at a selected hit outside $w$, after summing both types, the total mean is at most $g(p)+O(1/p^2)$.
* A prime of $w$ must give a unit hit. It will be prescribed separately. At a prime we wish to avoid it suffices for an upper bound to exclude just the unit hit, with factor $1-g(p)$.

Put $y_0=B^{1/64}$. Discard tuples for which the product of $p^{e-1}$ over unit hits $p\le y_0$ with $p^e\parallel m_0$ exceeds $B^{1/8}$. For each such tuple we can select $B^{1/16}<d_0\le B^{5/64}$ with $d_0^2\mid m_0$ from these prime powers. Indeed $\lfloor e/2\rfloor\ge(e-1)/2$, and we can stop after the first factor crossing $B^{1/16}$. These are unit primes, so fixing $v_0,a,b$ forces $c\bmod d_0^2$. Summing $O(B^4/d_0^2)$ and using the pointwise estimate with exponent $1/64$ gives $O(B^{4-3/64})$. This already fits (13).

For the remaining tuples prescribe the primes of $w$, and a selected subset of the hits outside $w$ up to $y_0$ of distinct product at most $B^{1/4}$. At the selected unit hits through $y_0$, including the ones in $w$, prescribe their powers as above. For primes of $w$ beyond $y_0$ prescribe only divisibility by $p$ and the unit condition. The total exponent beyond $y_0$ is at most 256 since $|m_0|\le B^4$, so charging their weights by a constant is harmless. The combined modulus $t_0$ of the prescribed conditions is at most $B^{1/32+1/4+1/8}=B^{13/32}$.

For any $1\le y\le y_0$, the total prescribed weight subject also to avoiding unit hits through $y$ outside the prescribed primes is at most a constant times
$$
 B^4 \cdot\text{(complete-period mean of the prescription)}
 \prod_{\substack{3<p\le y\\ p\nmid t_0}} (1-g(p)).
$$
For completeness the [block argument](RankWindow.md#a-finite-sieve-bound) majorizes the avoidance indicator in block $y^{1/2^{j+1}}<p\le y^{1/2^j}$ by the even inclusion-exclusion sum through $2j+2$. Each expansion term has an extra squarefree modulus $l\le y^8$ and unsigned complete mean equal to the prescribed mean times $\prod_{p\mid l}g(p)$. Counting residues incurs relative error $O(t_0 l/B)$ in that term. Since $l\prod_{p\mid l}g(p)\le1$, their aggregate error relative to the prescribed mean is $O(t_0 y^8/B)$. The avoidance product is at least $1/\lfloor y\rfloor$ so this suffices. For the complete means the sum of event probabilities in each block is absolutely bounded. The relative error per block is at most a constant times $C^{2j+3}/(2j+3)!$ by the binomial remainder, hence their product is bounded as in the cited proof. This applies to any nonnegative periodic prescribed weight, including the prime powers and the extra factor $w$ here.

On summing prescribed powers, the factors from $w$ together cost at most
$$
 \prod_{p\mid w}g(p)(1+O(1/p))\ll w^{-1/2}.
$$
This bound follows prime by prime for all sufficiently large primes, absorbing finitely many small primes in the constant.

If the product of all distinct hits outside $w$ through $y_0$ is at most $B^{1/4}$, select them all and sieve through $y_0$. Summing the products of selected and avoided factors costs $O(1)$ since their sum at each prime is at most $1+O(1/p^2)$.

Otherwise multiply those distinct primes in increasing order and stop just before the first crossing of $B^{1/4}$. Their selected product $s$ satisfies $s>B^{15/64}$. For $y_j=B^{1/(64\cdot2^j)}$ take the crossing prime in $(y_{j+1},y_j]$. Sieve through $y_{j+1}$. The unselected hit weights cost at most $4^{512\cdot2^j}$ including multiplicities. This bound can also absorb the costs of the primes beyond $y_0$.

As in [the earlier tail estimate](RankWindow.md#large-multiplicities), insert $s^\theta B^{-15\theta/64}$ with $\theta=64/\log y_j$ on this range. The selected factors gain $p^\theta$. The product for the selected and avoided factors remains bounded. Indeed $p^\theta\le e^{64}$, $p^\theta-1\le e^{64}\theta\log p$, and $\sum_{p\le u}(\log p)/p\le2\log u$ by comparison with the logarithm of a factorial. The primes between $\sqrt{y_j}$ and $y_j$ have bounded sum of reciprocals. The changes costing $O(p^{-2})$ remain summable. The gain $B^{-15\theta/64}=\exp(-960\cdot2^j)$ outweighs the remaining cost because $512\log4<960$. Summing over $j$ proves (13).

## Summing the multiplicities

Split $t$ into dyadic blocks $T\le t<2T$ and put $B=V/T$. By (12) and (13) with $w=1$ the contribution of the $t^{5/2+\epsilon}$ term is
$$
 \ll_\epsilon T^{7/2+\epsilon}B^4=V^4 T^{-1/2+\epsilon}.
$$
For the $t^{2+\epsilon}\gcd(t,M_0)$ term use
$$
 \gcd(t,M_0)\le\sum_{w\mid t,\ w\mid M_0}w .
$$
Such $w$ are squarefree with primes greater than 6. For actual inputs they are coprime to $v_0$ because $a,b,c$ are units there. For $w\le B$ use (13) and at most $2T/w$ values of $t$ per $w$. This costs
$$
 \ll_\epsilon T^{2+\epsilon} B^4
 \sum_{w\le \min(B,2T)} w\frac{2T}{w}w^{-1/2}
 \ll_\epsilon V^4 T^{-1/2+\epsilon}.
$$

For $w>B$ fix $Q_0$ first. There are $O_\epsilon(B^\epsilon)$ divisors of $M_0$, by the usual divisor bound or the same prime-power argument used for $\mathcal W$. For each divisor the factor $w$ cancels the $1/w$ in $2T/w$. This range costs
$$
 \ll_\epsilon T^{3+\epsilon}B^{4+2\epsilon}
 \ll_\epsilon V^4 T^{-1+3\epsilon},
$$
since now $B<2T$. Choose $\epsilon=1/16$ and sum the dyadic blocks. This proves $\sum_D N_D\ll V^4\ll XR^6$ and completes [the count and its error estimate](FixedWidth.md#from-witnesses-to-distinct-fields).

## A consequence for high ranks

For $U\ge9$ the preceding pair lower bound and class charge give [the same field inequality](RankTail.md#fields-with-many-classes-killed-by-three)
$$
 4UT_D\le27N_D/R^3+450000\,U K_D\qquad(T_D\ge U).
$$
Summing yields $O(X(R^3/U+1/R))$ for $\sum_{T_D\ge U}T_D$. Take $R=\lfloor U^{1/4}\rfloor$ as soon as this is at least $R_*$. A nonempty sum has $U\le X^{4/7}$ for large $X$ by the elementary class-number bound in the cited argument. For the bounded remaining $U$ use the first moment. Thus
$$
 \sum_{T_D\ge U}T_D\ll X U^{-1/4},\qquad
 \#\{D:T_D\ge U\}\ll X U^{-5/4}\qquad(U\ge1).
$$
In particular for each fixed $0<\epsilon<1/4$, summing over dyadic $U$ gives $\sum_D T_D^{5/4-\epsilon}\ll_\epsilon X$. The point here is that the lower cutoff on $U$ is independent of $X$. These estimates are weaker than what the linear second moment bound stated by [Pagano and collaborators, Part II, Theorem 1.1](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=2) would imply. They supply a separate argument for the first-moment tail, leaving the distribution problem [in (4)](FixedWidth.md#the-open-estimate) open.
