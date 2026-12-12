# Reading the 3-rank from cubic roots and short vectors

For the 3-rank alone I next [removed step 4 and the shortest-vector search](PairRank.md). The signed count below still gives the more precise comparison for the second moment.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For every sufficiently large negative fundamental discriminant, a test with cubic congruences and shortest vectors detects whether 3 divides the class number.** The test needs only the first three steps below. Each congruence root needs one shortest vector up to sign. The fundamental discriminant forces its residue to generate the whole line. It also forces the three ideal tests from the [earlier reconstruction](RankTwoReconstruction.md#reconstruct-the-primitive-ideals) under the coprimality restriction below.

One extra step gives a count from which one can read the entire 3-rank, the dimension of the subgroup killed by 3 over the field of three elements. This is a uniform comparison for individual fields. It gives a specific density problem for the [original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) with $p=3$ and trivial target. **I have not determined that density.** The method makes no claim of computational speed or of an explicit threshold.

[Integer test](#the-integer-test) · [Comparison](#the-comparison) · [Proof](#why-the-residue-generates) · [Worked example](#worked-example-and-checks) · [Lean lemmas](UnitLines.lean) · [Exact tests](check-unit-lines.py) · [Results](UnitLinesCheck.json)

This is written mathematics for independent review. I use coordinates from Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17), the [shortest-vector separation argument](OneVector.md#why-one-vector-suffices) and the [count of candidate subgroups](SubgroupCount.md). Here we can discard all but the lines with unit coordinates at the full modulus. To justify that restriction we must keep enough representatives in **each** class triple. The proof below gives a bound uniform in the field and the classes.

## The integer test

Take $B$ large and real. For a given $D=-d$ with $B^4\le d<2B^4$, run these steps. One may set $B=d^{1/4}$ for a single field. All discriminants under consideration are negative and fundamental.

1. Take all integer $Q=(v,a,b,c)$ with $v>0$, $abc\ne0$, $\gcd(v,abc)=1$, and
$$
  \|Q\|_\infty\le3B^{5/2}, \qquad m=abc-v^3,\qquad M=|m|>15 B^7.
$$
The maximum norm is the largest absolute coordinate.

2. For each root $l\bmod M$ of $a l^3=b\bmod M$, put $k=v/(al)\bmod M$. All of $v,a,b,c,l,k$ are units modulo $M$. Use any integer lifts of $l,k$. Find a shortest **nonzero** vector $n=(x,y,z)$ in maximum norm in
$$
 \Lambda=\{(x,lx+ms,kx+mt):x,s,t\in\mathbb Z\}.
$$
Require $\|n\|_\infty\le3B^4$. A tie can be resolved arbitrarily. Whenever an answer passes step 3 the shortest vectors are precisely $n,-n$.

3. Write $q=(a,b,c)$ and take $i,j,k$ cyclically in $1,2,3$ in indexed formulas. Compute
$$
\begin{aligned}
 Y_i&=(q_i n_j n_k-vn_i^2)/m,\quad h=xyz,\quad P=Y_1Y_2Y_3,\\
 S&=bcx^3+acy^3+abz^3,\quad T=c(xy)^3+b(xz)^3+a(yz)^3,\\
 F&=(S-3v^2h)^2-4m(T-3vh^2).
\end{aligned}
$$
Keep the pair exactly when
$$
 F=m^4 D,\qquad B\sqrt d/2\le Y_i<B\sqrt d\quad(1\le i\le 3).
 \tag{1}
$$
For the divisibility test ask only whether there is **any** such pair. The tests so far are unchanged on negating $n$.

4. For the rank count, consider the **two signs separately**. For each sign recompute
$$
 u=\frac{vS-(2abc+v^3)h}{m^2},\qquad
 w_i=\frac{2Y_i n_i+u q_i}{v},\qquad
 \alpha_i=\frac{w_i+q_i\sqrt D}{2},\quad \beta=\frac{u+v\sqrt D}{2}.
$$
Use the [residue rule](#a-rule-with-the-same-count-in-every-class) on $(\alpha_1,\alpha_2,\alpha_3,\beta)$ at every prime $p\le Z=\lfloor\sqrt B\rfloor$. Count this sign once if every prime accepts it. Let $S_D(B)$ be the total over $Q,l$ and signs. The rule uses the elements just displayed. It needs no ideal class labels.

## The comparison

Set $T_D=|\mathrm{Cl}(D)[3]|=3^{r_D}$, where $r_D$ is the 3-rank. For primes $p$ put
$$
 b_p=\begin{cases}
 18 & p=2,\\
 37 & p=3,\\
 24p-43 & p\ge5,\ p\equiv1\bmod3,\\
 9\lceil(16p-11)/9\rceil & p\ge5,\ p\equiv2\bmod3.
 \end{cases}
 \qquad
 \mathcal C_Z=\prod_{p\le Z}\left(1-\frac{b_p}{(p+1)^3}\right).
$$
The infinite product $\mathcal C$ is positive since each fraction is below one and $b_p\le24p$. For every $\eta>0$, uniformly in the fields in this interval, I obtain
$$
 \boxed{\displaystyle
 S_D(B)=\frac{108}{\pi^3} B^3(T_D-1)(T_D-2)
 \left(\mathcal C_Z+O_\eta(B^{-1/6+\eta})\right).}
 \tag{2}
$$
One may replace $\mathcal C_Z$ by $\mathcal C$ since the tail costs $O(1/Z)$.

**Zero count.** For sufficiently large $B$, the following are equivalent.

* There is no pair in steps 1–3.
* $S_D(B)=0$.
* The 3-Sylow subgroup of $\mathrm{Cl}(D)$ is trivial.

Indeed any pair reconstructs a nonidentity class killed by three. Conversely a nontrivial 3-Sylow subgroup gives $T_D\ge3$ by Cauchy's theorem. Equation (2), with $\eta<1/6$, then gives at least one retained sign. This direction includes rank one. It depends on allowing the three classes to be equal.

**Reading the rank.** For positive count put $L=\pi^3 S_D(B)/(108\mathcal C_Z B^3)$. For all sufficiently large $B$ the true $r_D$ is the unique $r\ge1$ for which
$$
 \tfrac12(3^r-1)(3^r-2)\le L\le\tfrac32(3^r-1)(3^r-2).
$$
The centers increase by a factor greater than nine. Uniformity in (2) gives one threshold for all ranks. For example the first two intervals are $[1,3]$ and $[28,84]$. Rank alone cannot distinguish a cyclic group of order three from one of order nine.

**Two open estimates.** The exact trivial-target assertion at 3 is equivalent to
$$
 \frac{\#\{D:B^4\le |D|<2B^4,\ \text{no pair in steps 1–3}\}}
 {\#\{D:B^4\le |D|<2B^4\}}
 \ \longrightarrow\ \prod_{j\ge1}(1-3^{-j}).
 \tag{3}
$$
The original statement counts negative squarefree radicands by absolute fundamental discriminant. These correspond one-to-one to our $D$. The number in this window is asymptotic to $3B^4/\pi^2$ by [squarefree counting](OneVector.md#normalization-and-remaining-problem). Differencing the cumulative count gives the window limit. Conversely sum over successive half-size windows and bound the remaining initial segment by its length. Endpoint changes cost at most one field per endpoint. This equivalence requires no unbounded-moment assumption.

The separate prediction that the mean of $T_D^2$ tends to six in these windows is equivalent to
$$
 B^{-7}\sum_{B^4\le|D|<2B^4} S_D(B)
 \ \longrightarrow\ \frac{648\,\mathcal C}{\pi^5}.
 \tag{4}
$$
Indeed the [Davenport–Heilbronn mean, Theorem 1(a) here](https://arxiv.org/pdf/1401.5875#page=1) gives mean $T_D$ tending to two. Expand $(T_D-1)(T_D-2)$ and use (2). Its error is relative to this nonnegative factor, so the reverse implication needs no prior upper bound for the second moment. Equation (4) concerns both signs counted individually. It is a different count from [the count of all subgroups up to sign](OneVector.md#what-remains-to-be-estimated).

## Why the residue generates

For any vector in $\Lambda$ the three $Y_i$ are integral. In fact let $A_0,B_0,C_0$ be their values at $(1,l,k)$. They are integers because $alk\equiv v$, $bk\equiv vl^2$ and $cl\equiv vk^2\bmod M$. Write $U=vS-(2abc+v^3)h$. The identity
$$
 aU(1,l,k)=v^2(alk-v)^2-m(alk-v)-a^2(bk-vl^2)(cl-vk^2)
$$
gives $U_0=U(1,l,k)/m^2\in\mathbb Z$ since $a$ is a unit modulo $M$. On putting $y=lx+ms$ and $z=kx+mt$ we get
$$
\begin{aligned}
 u={}&x^3U_0+x^2((k-3acB_0)s+(l-3abC_0)t)\\
     &+x(3v(acl s^2+abk t^2)-(2abc+v^3)st)+mv(ac s^3+ab t^3).
\end{aligned}
$$
Thus $u$ is integral too. Each of $u,Y_1,Y_2,Y_3$ is divisible by $g_0=\gcd(x,M)$. For the norms this follows by expanding the numerators, for example $Y_1=x^2A_0+a(x(sk+tl)+mst)$. The other two expansions and the trace identity are in [Lean](UnitLines.lean).

The identity $u^2-4P=v^2 F/m^4$ follows by expansion. In fact $F/m^4$ is always integral because $v$ is coprime to $m$. It is a square modulo four, using this identity for odd $v$ or the displayed formula for $F$ for odd $m$.

Now suppose (1) holds. Every prime $p\mid g_0$ would give $p^2\mid D$ since $p\nmid v$. No odd prime can do this. If $2\mid g_0$, then $v$ is odd, $16\mid4P$ and $D$ must be $8$ or $12\bmod16$ by fundamentality. Neither residue can give $v^2 D\equiv u^2\bmod16$. Hence $g_0=1$. In fact all three coordinates are units modulo $M$ and none is zero. Their common divisor $g$ is one too. Otherwise a prime dividing $g$ is coprime to $M$ and its sixth power divides $F=m^4D$, which is impossible.

## Why the ideal tests follow

The [trace identities](RankTwoReconstruction.md#reconstruct-the-generators) now give the integral generators in step 4, with norms $Y_i^3,P$ respectively, and
$$
 \alpha_1\alpha_2\alpha_3=\beta^3.
$$
This part of the reconstruction precedes any ideal tests. Fix $p\mid Y_i$. Modulo $p$, the coefficient $q_i$ vanishes exactly when $\alpha_i$ vanishes, since a scalar of norm zero in the residue algebra is zero. If this happens then $p\nmid v$ by the coprimality condition on $Q$.

* For unramified $p$, the algebra is a field or a product of fields. If $\alpha_i$ vanished then $\beta^3$ and hence $\beta$ would vanish, contradicting $p\nmid v$. Therefore $p\nmid q_i$.
* For ramified $p$, the unique prime ideal over $p$ occurs to exponent $3\nu_p(Y_i)\ge3$ in $(\alpha_i)$. Its square is $(p)$, so $p\mid q_i$ and $p\nmid v$. Hence $\beta$ is not a multiple of $p$, and the exponent of this prime ideal in $(\beta)$ is at most one. Thus $\nu_p(P)=1$ and $\nu_p(Y_i)=1$.

These are precisely the [conditions for unique primitive ideals](RankTwoReconstruction.md#reconstruct-the-primitive-ideals) $I_i$ with $I_i^3=(\alpha_i)$. They include $p=2$. Also $I_1I_2I_3=(\beta)$ by unique ideal factorization. None is principal for large $B$, because $1<Y_i<d/4$, a nonreal generator has norm at least $d/4$ and a primitive rational generator has norm one. A primitive ideal means one divisible by no integer larger than one.

Since $n$ generates the residue line, $\Lambda=\mathbb Z n+M\mathbb Z^3$. We have $3\max Y_i\,\|n\|_\infty\le9\sqrt2 B^7<M$. The [separation proof](OneVector.md#why-one-vector-suffices) therefore gives exactly the pair $n,-n$. This works for any vector passing steps 1–3 with the length bound, before minimizing.

Conversely take an ordered triple of nonidentity classes killed by three with product one. Choose primitive ideals in their respective classes with the norms in (1). Use the [forward formulas](OneVector.md#how-the-count-records-ideal-classes) for their generators. In particular
$$
 \gamma_i=\beta\overline{\alpha_i}/Y_i,\qquad
 n_i=(vw_i-uq_i)/(2Y_i)
$$
is the coefficient of $\sqrt D/2$ in the integral element $\gamma_i$. The norm bounds give the two size bounds in the test. Each $q_i$ is nonzero since a rational cube generator would make the ideal equal to its conjugate, impossible in a class of order three.

Discard $v=0$, zero coordinates $n_i$ and $M\le15B^7$. Choose $v>0$. Impose
$$
 \gcd(v,abc)=1,\qquad \gcd(n_1,n_2,n_3)=1.
 \tag{5}
$$
For $p\mid M$ the norm congruences and (5) force all three $n_i$ to be units at $p$. If one vanished, the equations would force all to vanish. Dividing by $x$ now recovers a unique $l=y/x$ and $k=z/x$ modulo $M$. They solve the congruences of step 2. This gives inverse constructions, with the generators included. For each triple of ideals there are four compatible choices of signs of the $\alpha_i$ after fixing $\beta$. These choices give distinct $Q$ and have the same residue decisions. We still have to prove that enough triples satisfy (5).

## What the residue rule sees

For each class take an integral ideal $J_i$ in the inverse class. Write $I_i=(\xi_i)J_i^{-1}$ with $\xi_i\in J_i$ primitive up to sign. This means $\xi_i\notin pJ_i$ for every prime $p$. The correspondence is bijective since the only global units here are the two signs. For a prime $p$, set
$$
 \delta=d\bmod2,\qquad \tau=(\delta+\sqrt D)/2,\qquad
 E=\mathcal O_D/p\mathcal O_D=\mathbb F_p[t]/(t^2-\delta t+(d+\delta)/4),
$$
using $t$ for the image of $\tau$. Compute the integer constant term before reducing. A direction is a nonzero pair in the basis $(1,t)$ modulo nonzero scalar multiplication. Normalize its first nonzero entry to one, with coordinates in $0,\ldots,p-1$. Retain the zero pair separately. Write $1=(1,0)$ for the scalar direction. A scalar element may also be zero.

The directions of units form a cyclic group $G$ of size $U_p$. Put $r=p+1-U_p$ and $\kappa=\gcd(3,U_p)$. There are $r$ nonunit directions.

| Algebra | Group | $U_p$ | $r$ |
|---|---|---:|---:|
| Split | Ratio of the two nonzero components | $p-1$ | 2 |
| Ramified | Additive group of the coefficient in $1+s\epsilon$ with $\epsilon^2=0$ | $p$ | 1 |
| Inert | Multiplicative group of the quadratic field modulo base scalars | $p+1$ | 0 |

Choose a generator $j_i$ of $J_i$ over $\mathcal O_D\otimes\mathbb Z_p$. Let $x_i$ be the direction of $\xi_i/j_i$ modulo $p$. The $x_i$ can have any of the $p+1$ directions. Denote the normalized outputs of $\alpha_i,\beta$ by $z_i,w$, allowing zero. For constants $A_i,L\in G$ fixed by the ideals and local bases we have
$$
 z_i=A_i x_i^3,\qquad w=Lx_1x_2x_3,\qquad A_1A_2A_3=L^3.
 \tag{6}
$$
Indeed use compatible fixed generators of $J_i^{-3}$ and $(\prod J_i)^{-1}$, multiplied by $j_i^3$ and $\prod j_i$ respectively. The local products are units. The direction or zero of $\gamma_i$ is
$$
 (L/A_i)x_j x_k\overline{x_i}^{\,2}.
 \tag{7}
$$
To see this, $Y_i$ is $N(\xi_i/j_i)$ times the rational $p$-adic unit $N(j_i)/N(J_i)$. Cancel that local norm in $\beta\overline{\alpha_i}/Y_i$ **before** reducing. This handles nonunits as well. Conjugation of a unit gives its inverse up to a scalar.

Condition (5) fails at $p$ exactly if $w$ and some $z_i$ are scalar, or if all three outputs in (7) are scalar. If exactly one $x_i$ is a nonunit, $w$ is nonzero nonscalar and (7) for either other index is nonzero nonscalar. If all are units the forbidden events reduce to
$$
 z_1=z_2=z_3=w,\qquad\text{or}\qquad w=1\ \text{and some }z_i=1 .
 \tag{8}
$$

## A rule with the same count in every class

Here is the reason for an extra rule. Simply deleting the forbidden events can keep different fractions of the representatives in different classes. We can instead retain exactly $(p+1)^3-b_p$ input triples at each prime using only their observable outputs.

**All inputs units.** Write $U=U_p$ in this section. Let $k_i$ be the number of cube roots of $1/A_i$ in $G$, and $k_{12}$ the number of cube roots of $A_1/A_2$. The number of forbidden unit inputs is
$$
 H=U(k_{12}+k_1+k_2+k_3)-3 k_1 k_2 .
 \tag{9}
$$
For the first event in (8), choose $x_1$ freely, take $x_2/x_1$ a cube root of $A_1/A_2$, then force $x_3$ by $w=z_1$. The product relation gives $z_3=w$. For $w=z_i=1$ choose $x_i$ in $k_i$ ways, one other freely and force the last one. Any two of the four events imply all four, with $k_1k_2$ common inputs. This proves (9).

If $\kappa=1$ then $H=4U-3$. If $\kappa=3$, the cosets $A_iG^3$ have product one in a group of order three, so they are all equal or all distinct. If all are trivial then $H=12U-27$. In every other case $H=3U$.

We can recover the cosets as $z_iG^3$. Form the list of tuples
$$
 (z'_1,z'_2,z'_3,w'),\qquad z'_i\in z_i G^3,\quad w'\in G,\quad (w')^3=z'_1 z'_2 z'_3,
$$
excluding (8). Sort by the four normalized pairs in lexicographic order. Each output arises from $\kappa^2$ triples of directions. Indeed the first two coordinates can be lifted independently in $\kappa$ ways each, then $w'$ determines the third lift. Its cube relation follows from (6). Thus the list can be formed without knowing the constants $A_i,L$.

**Odd primes.** If exactly one of the $z_i$ is a nonunit, including zero, accept. If at least two are nonunits, reject. The nonunit indices of $z_i$ and $x_i$ agree because taking a cube preserves being a unit. For three units accept exactly the first
$$
 K=\frac{(p+1)^3-b_p-3rU^2}{\kappa^2}
 \tag{10}
$$
outputs on the sorted list.

To verify that the list is long enough, the number of inputs with at least two nonunits is $J=3r^2U+r^3$. We need $H\le b_p-J\le U^3$ and $\kappa^2\mid b_p-J$. For $p=3$, the split, ramified and inert values of $(U,J,H)$ are $(2,32,5),(3,10,9),(4,0,13)$ respectively. These give $K=3,0,27$.

For $p\ge5$ the following table gives $J$ and the largest $H$.

| Case | $J$ | Largest $H$ |
|---|---:|---:|
| Split, $p\equiv1\bmod3$ | $12p-4$ | $12p-39$ |
| Split, $p\equiv2\bmod3$ | $12p-4$ | $4p-7$ |
| Ramified | $3p+1$ | $4p-3$ |
| Inert, $p\equiv1\bmod3$ | $0$ | $4p+1$ |
| Inert, $p\equiv2\bmod3$ | $0$ | $12p-15$ |

The first row has $b_p-J=12(p-1)-27$, a multiple of nine. In the last row $b_p$ is a multiple of nine by construction. Elsewhere $\kappa=1$. The largest sum $J+H$ is $24p-43$ or $16p-11$ according to $p\bmod3$. For the upper bound, $24p\le(p-1)^3$ for $p\ge7$, and at 5 the three values of $b_p-J$ are $16,56,72$. Thus (10) is valid. The $3rU^2$ inputs with exactly one nonunit supply the rest.

**Prime 2.** Accept nine inputs out of 27 in each case.

* Inert. All inputs are units. The first good output has nine lifts since $U=\kappa=3$ and $H=9$.
* Ramified. Keep all three good unit inputs. For exactly one nonunit at index $i$, require $z_{i+1}=1$ with indices read cyclically. There are six such inputs because cubing permutes the two units. Reject the rest.
* Split. Accept the six inputs with exactly one nonunit. Also accept three nonunits when $z_1$ is the smaller of the two nonunit directions in lexicographic order and at least one other $z_i$ is the opposite direction. This adds three inputs. All $z_i$ are then nonzero nonscalars. At the index on the side occurring only once, (7) is nonzero on the opposite side. Thus (5) holds at 2 even though $w=0$. Reject the rest.

In particular this rule does not require independence assumptions about cube classes. It deliberately excludes some admissible triples. No assertion of optimality is needed.

## Counting the representatives

Fix one ordered class triple throughout. First count representatives up to sign for **one** of its three classes. After rescaling $J_i$ to covolume one in $\mathbb C$, the annulus is $B\le |z|^2<2B$. Its shortest lattice length satisfies $\lambda\gg B^{-1/3}$, since the cube of any represented ideal has a nonreal generator and $Y_i^3\ge d/4$. Also $\lambda\ll1$ by area.

Let $h$ be squarefree. Fix one input direction at each prime dividing $h$. The number of primitive rays in the annulus with those directions is
$$
 \frac{3B}{\pi\prod_{p\mid h}(p+1)}
   +O(B^{5/6}\log B),\qquad
 \text{and is also }O(1+B/h).
 \tag{11}
$$
Both bounds are uniform in the directions, $h$, the classes and the field.

For the first bound, impose the directions as linear conditions allowing zero, then remove nonprimitive elements by Möbius inversion. A primitive element cannot reduce to zero. On writing the element as $k$ times a lattice vector, the linear conditions specify a sublattice of index $h/(k,h)$ by the Chinese remainder theorem. In a half-annulus for signs at scale $s=\sqrt B/k$, the count is area divided by index with error $O(1+s/\lambda)$ **uniformly in the index**. Indeed let $a$ be the shortest length in this sublattice. Extend a shortest vector to a basis and reduce the parallel projection of the second vector to at most $a/2$. Its height $b$ is at least $\sqrt3 a/2$, and $ab$ is the index. If $s<b$, boundedly many rows meet the region and both count and normalized area are $O(1+s/a)$. If $s\ge b$, boundary cells lie in a strip of area $O(sb+b^2)$, giving the same bound. Use $a\ge\lambda$.

Sum to $k\le\sqrt{2B}/\lambda$, beyond which no nonzero vector contributes. Extending the area series costs $O(\sqrt B\,\lambda)$ and the total error is $O(B^{5/6}\log B)$. The density factor is
$$
 \sum_{k\ge1}\frac{\mu(k)(k,h)}{k^2h}
 =\frac1{\zeta(2)}\prod_{p\mid h}\frac1{p+1}.
$$
The half-annulus has area $\pi B/2$. For the second bound in (11), two distinct primitive rays have determinant at least $h$ in absolute value, since their reductions are dependent at every prime dividing $h$. Their lengths are below $\sqrt{2B}$, so their angular separation modulo $\pi$ is at least $h/(2B)$ if there are two. This proves the bound even for large $h$.

### Apply the rules at small primes

For squarefree $h\le B$ count the triples that fail the rule at every prime dividing $h$. There are $\prod_{p\mid h} b_p\le24^{\omega(h)}h$ choices of direction triples, where $\omega(h)$ counts distinct prime factors. Each row count and its main term in (11) are $O(B/h)$. Telescoping the product of the three row counts gives
$$
 (3B/\pi)^3\prod_{p\mid h}\frac{b_p}{(p+1)^3}
  +O\left(\frac{24^{\omega(h)}}h B^{3-1/6}\log B\right).
 \tag{12}
$$
Independently the entire count is $O(24^{\omega(h)} B^3/h^2)$ by the second bound in (11).

Expand the product of the acceptance indicators over $p\le Z$ using one minus the failure indicator. Stop each term when its product $h$ of chosen primes first exceeds $Z$. This means expanding successively in increasing prime order, leaving the unexpanded factors of a stopped term intact. Those factors have absolute value at most one. Each stopped product occurs at most once by unique factorization and satisfies $Z<h\le Z^2\le B$. Therefore the stopped terms total $O_\eta(B^3 Z^{-1+\eta})$ by the independent bound above and $24^{\omega(h)}\ll_\eta h^\eta$. The latter follows by absorbing the finitely many primes with $p^\eta<24$ in the constant.

The remaining terms have $h\le Z$ and sign $\mu(h)$. Their main terms complete to $(3B/\pi)^3\mathcal C_Z$ with the same tail bound. Summing the errors in (12) with a smaller positive exponent to absorb the logarithm gives $O_\eta(B^{3-1/6+\eta})$. Thus the desired count per class triple holds for the small primes.

### Remove the remaining exceptions

By [the angular estimate and determinant cut](OneVector.md#removing-small-determinants-without-a-weight), the cases $v=0$, any $n_i=0$ or $M\le15 B^7$ cost $O(B^{3-1/6}\log B)$ per class triple. This is an upper bound before any residue conditions, so it remains valid here. In that estimate $X=B^4$, $R=B$ and $\varepsilon=B^{-1/6}$. In particular the determinant cut removes angles on intervals of total length $O(B^{-1/6})$ in the first variable uniformly in the other two.

For primes $p>Z$ we impose only (5). For $Z<p\le B$, a failure of (5) is among the $b_p$ rejected triples. Sum the second bound after (12) with $h=p$ to obtain $O(B^3/Z)$.

For $p>B$, a fixed direction gives $O(1)$ choices by (11). Every nonzero integer of size at most a fixed power of $B$ has only boundedly many prime divisors this large. Use these facts as follows.

1. If at least two inputs are nonunits, fix the first such ideal. The prime divides its norm $Y_i\ll B^3$, giving boundedly many possibilities. The second nonunit has at most two directions and the third ideal has $O(B)$ choices. This costs $O(B^2)$, summing over the index pairs. Exactly one nonunit cannot violate (5).
2. With all inputs units, for $p\mid v,q_i$ fix $I_i$. Its nonzero $q_i$ of size $O(B^{5/2})$ gives boundedly many primes. Fix one other ideal arbitrarily. The condition $w=1$ in (6) forces the remaining direction. This costs $O(B^2)$.
3. With all inputs units, for $p\mid n_1,n_2,n_3$ fix the first two ideals. Equality $z_1=z_2$ implies that $p$ divides the integer
$$
 \frac{q_1w_2-q_2w_1}{2},
$$
the coefficient of $\tau$ in $\alpha_1\overline{\alpha_2}$. Its size is $O(B^7)$. If it is zero, $\alpha_1/\alpha_2$ is rational. Hence $(I_1/I_2)^3$ is a rational principal ideal. Comparing prime ideal exponents shows $I_1/I_2$ is also a rational principal ideal. In detail, at split primes the two exponents must agree, and at ramified primes the exponent must be even because its triple is even. At inert primes there is no restriction. Primitivity then gives $I_1=I_2$, so the diagonal costs $O(B^2)$ including the third row. Otherwise there are boundedly many primes, and $w=z_1$ forces the last direction. This again costs $O(B^2)$.

The resulting number of triples of ideals per ordered class triple is $(3B/\pi)^3\mathcal C_Z+O_\eta(B^{3-1/6+\eta})$. There are $(T_D-1)(T_D-2)$ such class triples. Choose the first nonidentity class freely, exclude the identity and the inverse of the first when choosing the second, and force the third by the product. Multiply by the four compatible generator signs. The inverse constructions already count every accepted signed vector once. This proves (2).

## Worked example and checks

For $B=7$, take
$$
 D=-3299,\quad Q=(217,-157,145,125),\quad M=13063938,
 \quad l=7218221,\quad k=8374219 .
$$
The shortest pair is $\pm(-3379,3487,3707)$. Both signs give $Y=(345,341,341)$. Only 2 enters step 4. It is inert, with $t^2=t+1$ in the residue field.

For the displayed sign, $u=-2263$ and the three traces $w_i$ are $-9107,9447,10347$. An element $(s+q\sqrt D)/2$ has pair $((s-q)/2,q)$ before reduction. Thus the three $z_i$ are all $1+t$ and $w=t$. For these cosets the first good choice of $w$ is $t$, so this sign counts. Negating $n$ negates all four traces at fixed $Q$. Now the three $z_i$ are all $t$ and $w=1+t$. The first good choice would be $1$, so this sign fails. Simply doubling the answer for one sign would give the wrong result.

Run `python -I -B check-unit-lines.py` in this directory with the adjacent arithmetic files. [The exact report](UnitLinesCheck.json) contains three independent checks of different parts of the argument.

* Over split, ramified and inert algebras at $2,3,5,7,11,13,19$, the script tested 471,324 direction triples in 656 models covering 77 patterns of cube classes. It considered every compatible choice of constants through 5 and representatives of the cosets for the larger primes. Exactly 409,491 inputs passed. Each passed both conditions in (5) at its prime.
* It tested 77,425 vectors on 254 lines. All 22,875 nongenerators gave the square obstruction, including 13,875 with an even common factor. For example $Q=(3,1,1,1)$ and $n=(2,-24,6)$ give $Y=(6,66,6)$ and $D=-800$, which is not fundamental. All 606 cases in the fundamental-discriminant check passed the generation and ideal tests.
* It constructed 56,303 ideal triples using eight representative ordered class triples in each of six fields. For each of the 1,112 cases passing the preliminary cuts and (5), it gave only $M$ and $(1,l,k)$ to an [exact lattice solver](check-one-vector.py). Every shortest pair agreed. Neither sign survived in 681 cases, one in 144, and both in 287. The sample uses one choice of generator signs and representatives under permutation and inversion. The residue rule need not preserve those symmetries. These test cases cannot give field totals or estimates of (3) or (4).

[Eleven Lean theorems](UnitLines.lean) check the base and lifted identities, the square obstruction, the prime 2 argument, a conditional generation criterion and the group identities used in (9). They use Lean 4.33.1 with the original import at formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The ideal arguments, the uniform count and the density equivalences are written proofs. No density limit or full conjecture is claimed.
