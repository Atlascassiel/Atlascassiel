# A power saving for sparse primary tuples in the actual rank-two field count

The [seven-integer test](RankTwoReconstruction.md) now gives a converse and an exact multiplicity. The sparse-set estimate below also helps bound the [real boundary for actual planes](RankTwoMass.md#the-real-boundary-for-actual-planes).

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

Let $X=B^4$ and count pairs $(D,H)$ with $D$ a negative fundamental discriminant in $[X,2X)$ in absolute value and $H$ a subgroup of its ideal class group isomorphic to $C_3^2$. In Carlo Pagano's nondegenerate parametrization, the four primary integers are $z=(v,q_2,q_3,q_4)$. If at least one witness of a pair has its primary tuple in a given set $E$, count that pair once in $N_B(E)$. I obtain
$$
\boxed{\quad N_B(E)\ll_\epsilon B^{4+\epsilon}
 \left(\frac{|E|}{B^4}\right)^{1/49}\quad}
$$
for every nonempty finite $E$ in the primary box. The constant is independent of $E$. The empty set contributes zero. The statement concerns actual fields and subgroups, including the auxiliary lattice and the local integrality conditions. It uses the estimates in Pagano's manuscript as inputs. [Pagano, Part II, Lemma 6.5 and proof of Proposition 7.1](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf)

For example, across all three pairs of marked coordinates, requiring $q_k/q_j$ to be a rational cube costs at most $O_\epsilon(X^{1-1/196+\epsilon})$ field–subgroup pairs. Thus this part can be removed in an asymptotic of order $X$. The predicted surviving-plane coefficient $1/(16\pi^2)$ remains open. [Surviving-plane target](ResidualPlanes.md) · [Cancellation for primary and auxiliary congruences](CubicResidueFourier.md)

## Proof of the sparse-set estimate

Choose one nondegenerate witness with $z\in E$ for each counted pair. The seven integers of a witness determine the pair by Pagano's Lemma 3.4. Write $v=v_1$ and $m=q_2q_3q_4-v^3\ne0$. In one of the paper's dyadic boxes, $V$ is the lower scale for $v$ and $M$ the lower scale for $|m|$. Thus $VM\ll B^4$. Put $L=B^4$. Write $K=A_0M_{\rm bad}$ for the product used to distinguish large bad-prime contributions in the paper. All powers $B^\epsilon$ below can absorb the $O((\log B)^{12})$ boxes, the finitely many coordinate orderings and fixed powers of divisor functions. [Definitions, pp. 55–60](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf)

In a single dyadic box write $H=VM$, $\Delta=\max(1,L/H)$, and $\mathcal A=L\Delta^{-1/14}$. Lemma 6.5 bounds the two lattice amplitudes by $O(L\Delta^{-1/2})$ and $O(\mathcal A)$, respectively. Also $H\ll\mathcal A$, since $H\ll L$ throughout. For every threshold $T\ge1$ the following bounds hold in that box, up to an $O_\epsilon(B^\epsilon)$ factor.

| Part counted | Upper bound |
|---|---|
| $K>T$, two- and three-dimensional lattice terms | $\mathcal A T^{-1/48}$ |
| $K>T$, zero-dimensional term | $H T^{-1/8}$ |
| $K\le T$, all terms with primary in $E$ | $\min(\lvert E\rvert,H)\,[1+(\mathcal A/H)T]$ |

**Large bad-prime contribution.** In Step 2 of the proof of Proposition 7.1, replace the numerical cutoff $B^{10^{-6}}$ by $T$. For the two- and three-dimensional lattice terms the proof inserts the majorant $(K/T)^{1/48}$ on $K>T$. The tuple count at fixed $A_0,M_{\rm bad}$ is $O_\epsilon(B^\epsilon H/(A_0M_{\rm bad}))$. It cancels the factor $A_0M_{\rm bad}/H$ in (7.2). The resulting local sums contain $p^{(e_p+a_p)/48}$, independent of $T$, and both Euler products converge. The geometric amplitudes are fixed in this box. Retaining them at the point where the manuscript bounds them by $O(L)$ gives the first row. For the zero-dimensional term that proof uses $(K/T)^{1/8}$. Its convergent Euler product multiplies the tuple bound with numerator $H$. Keep this numerator in place of the coarser $O(L)$ there to obtain the second row. These Rankin factors are the only uses of the numerical cutoff in Step 2. [Equation (7.2), p. 60, and Step 2, pp. 62–63](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf)

**A fixed remaining tuple.** Use (7.2) with the allowed choice $Q=1$. For $\nu=2,3$ the bad-prime factor is bounded by $M_{\rm bad}\prod p^{a_p}=K$, since $s_\nu(\tau_p)\ge0$ and $g_0\ge1$. The local direction multiplier is at most $3^{\omega(|m|)}$. The number of compatible specifications for fixed primary integers is $O_\epsilon(B^\epsilon)$ by the divisor estimate on p. 60. Therefore one tuple with $K\le T$ contributes $O_\epsilon(B^\epsilon[1+(\mathcal A/H)T])$. At most $O_\epsilon(B^\epsilon H)$ primary tuples can occur in the entire box. Fix $v,m$ and factor the nonzero integer $m+v^3$ into three signed factors. Intersecting with $E$ proves the third row. [Tuple count and fibre estimate, pp. 59–61](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf)

**Optimize in the box.** Set $\lambda=\min(1,|E|/H)$ and choose $T=\lambda^{-48/49}$. Because $H\ll\mathcal A$, the first two rows together cost $O_\epsilon(B^\epsilon\mathcal A T^{-1/48})$, and the third costs $O_\epsilon(B^\epsilon\mathcal A\lambda T)$. Both are $O_\epsilon(B^\epsilon\mathcal A\lambda^{1/49})$. Now $\lambda\le (|E|/L)\Delta$, including when $H>L$. Hence
$$
\mathcal A\lambda^{1/49}\le L(|E|/L)^{1/49}\Delta^{1/49-1/14}
\le L(|E|/L)^{1/49}.
$$
Summing the dyadic boxes proves the result. Applying the same estimate with just one witness assigned to each pair gives a useful tail bound. The number of primary tuples assigned at least $t$ distinct pairs is $O_\epsilon(B^{4+\epsilon} t^{-49/48})$, by applying the bound to that set itself.

## A growing collection of cubic ratios

A rational cube class consists of the numbers obtained from a given nonzero rational by multiplying by rational cubes. Every such class has a unique positive cube-free integer representative. Signs cause no extra class since $-1$ is a cube. For $1\le a\le H$, let $F(g)$ count the integers in class $g$. If $u$ is its cube-free representative, then $F(g)=\lfloor(H/u)^{1/3}\rfloor$ for $u\le H$, and $F(g)=0$ otherwise. Hence
$$
\sum_g F(g)^2\le H^{2/3}\sum_{u\le H}u^{-2/3}\ll H.
$$
For each fixed class $r$, the number of ordered pairs with $b/a$ in $r$ is $\sum_g F(g)F(rg)\le\sum_g F(g)^2$ by Cauchy–Schwarz, uniformly in $r$. Allowing signs multiplies the upper bound by four. The finite permutation inequality is also checked in Lean. One may restrict multiplication by $r$ to the union of the support and its first two translates, since $r^3=1$ in the group of cube classes. [Lean proof](CubicRatioExceptions.lean)

Fix $0<\theta\le1$. For each $v$ and unpaired coordinate $q_\ell$, prescribe **any** set of at most $B^{1-\theta}$ cube classes for $q_k/q_j$. There are $O(B^2)$ choices for $(v,q_\ell)$ and $O(B^{2-\theta})$ eligible ordered pairs $(q_j,q_k)$ for each, since all primary coordinates have size $O(B)$. Thus $|E|\ll B^{4-\theta}$. The sparse-set bound gives
$$
N_B(E)\ll_\epsilon B^{4-\theta/49+\epsilon}
             \ll_\epsilon X^{1-\theta/196+\epsilon}.
$$
Taking the union over the three index pairs only changes the constant. This includes any one fixed cube class. It also permits $B^{19/20}=X^{19/80}$ classes, with bound $O_\epsilon(X^{1-1/3920+\epsilon})$.

The same transfer applies to large square divisors. If $k^2\mid m$ for some $k>R\ge1$ and $m\ne0$, fixing $v,k$ leaves $O(B^3/k^2)$ possible nonzero integers $m/k^2$. Factoring $m+v^3=q_2q_3q_4\ne0$ then gives $|E|\ll_\epsilon B^{4+\epsilon}/R$. Consequently these **actual** field–subgroup pairs contribute $\ll_\epsilon B^{4+\epsilon}R^{-1/49}$. [Primary-variable square-divisor calculation](CubicResidueFourier.md)

The transfer also catches a whole set of small good primes in genuine field data. Fix $A>0$ and $0<\eta<1$, and take $Y=(\log B)^A$, $D_0=B^{2-\eta}$. Suppose the product of the distinct good primes $p\le Y$ exceeds $D_0$. Then $|m|$ has a squarefree divisor $d>D_0$ with largest prime factor at most $Y$. At any fixed $d$ the factorization argument just used gives $O_\epsilon(B^{4+\epsilon}/d)$ possible primary tuples. With $\sigma=1/(2(A+1))$,
$$
\sum_{\substack{d>D_0,\ d\ {\rm squarefree}\\P^+(d)\le Y}}\frac1d
 \le D_0^{-\sigma}\prod_{p\le Y}(1+p^{-1+\sigma})
 \le D_0^{-\sigma}\exp\big(O_A(Y^\sigma)\big).
$$
Here $Y^\sigma=o(\log B)$. The sparse-set inequality therefore bounds the exceptional field–subgroup pairs by
$$
\ll_{\epsilon,\eta,A} B^{4-(2-\eta)/(98(A+1))+\epsilon}.
$$
For $D_0=B^{3/2}$ this is $O_{\epsilon,A}(X^{1-3/(784(A+1))+\epsilon})$. Outside that exceptional set, the **entire** product of good primes up to $(\log B)^A$ lies inside the preceding congruence calculation's divisor range. The other primes and the exact field-count weights are still needed.

## How many primary tuples can pass the local tests?

All actual nondegenerate field witnesses together use at most $O(B^4/(\log B)^{1/3})$ different primary tuples. This upper bound counts tuples. The sparse-set theorem bounds field–subgroup pairs once the tuple set is smaller by a power of $B$. Its $B^\epsilon$ loss prevents substituting a logarithmic saving to deduce a sublinear total field count.

For $p\equiv1\bmod3$, exclude the unit tuples modulo $p^2$ where $p\parallel m$ and $q_3/q_2$ is a noncube. They cannot supply a projective direction. Of the $(p-1)^3$ unit determinant-zero tuples modulo $p$, exactly two thirds have a noncube ratio. Each has $p^4-p^3$ lifts with valuation exactly one. Thus the excluded density is
$$
g(p)=\frac{2}{3p}(1-1/p)^4.
$$
For instance at 7 this excludes exactly 296,352 residues modulo 49 out of $49^4$. For squarefree $\ell$ formed from these primes the Chinese remainder theorem gives the intersection density $g(\ell)=\prod_{p\mid\ell}g(p)\le1/\ell$.

Enclose the primary region in a box of side $O(B)$. For $\ell^2\le B$, count the excluded residue classes modulo $\ell^2$ in each coordinate. The count is $V_{\rm box}g(\ell)+O(B^3\ell^2g(\ell))$, where $V_{\rm box}$ is the box volume. Put $R=B^{1/8}$ and take squarefree divisors $d\le R$ supported on primes $1\bmod3$. The square of the sum of weights $\lambda_d$ over intersections containing a tuple majorizes its survival indicator when $\lambda_1=1$ since on a surviving tuple the sum is exactly one.

For completeness, let $h(p)=g(p)/(1-g(p))$, extend multiplicatively to squarefree integers and put $G(R)=\sum_{d\le R}h(d)$ over the allowed divisors. The main quadratic form is $\sum_{d,e}\lambda_d\lambda_e g([d,e])=\sum_k Y_k^2/h(k)$ with $Y_k=\sum_{k\mid d}\lambda_d g(d)$. This follows by expanding $1/g((d,e))=\sum_{k\mid(d,e)}1/h(k)$. Take $Y_k=\mu(k)h(k)/G(R)$ and invert the finite divisor sums. Then $\lambda_1=1$, the main form is $1/G(R)$, and $|\lambda_d|\le h(d)/g(d)\ll_\epsilon d^\epsilon$. Here $h(1)=g(1)=1$. For $\ell=[d,e]\le R^2$ there are at most $3^{\omega(\ell)}$ pairs. The total box error is $O_\epsilon(B^3 R^{4+\epsilon})$.

To lower-bound $G(R)$, first use all eligible primes up to $R^\alpha$, with a sufficiently small fixed $\alpha>0$. In the normalized product measure proportional to $h(d)$, a prime is included with probability $g(p)$. Hence the expected $\log d$ is $O(\log R^\alpha)$ by the elementary prime bound $\sum_{p\le z}(\log p)/p\ll\log z$. At least half the product mass has $d\le R$ if $\alpha$ is small enough. Mertens' theorem in the progression $1\bmod3$ gives $\prod_{p\le R^\alpha,\ p\equiv1(3)}(1-g(p))^{-1}\asymp(\log R)^{1/3}$. This proves the claim. If the predicted linear count is true, its fields must therefore share these available primary tuples with growing average multiplicity. [Williams, Mertens’ theorem for arithmetic progressions](https://www.sciencedirect.com/science/article/pii/0022314X74900328)

## A nonzero norm forced by distinct ideal classes

For distinct $j,k\in\{2,3,4\}$, let $\ell$ be the third index. Write
$$
E_{jk}=q_j n_k^3-q_k n_j^3 .
$$
Pagano's equation (3.5) implies
$$
n_\ell E_{jk}=m(y_j n_k^2-y_k n_j^2).
$$
In every nondegenerate field datum, $E_{jk}\ne0$. Indeed if it vanished, put $t=n_k/n_j\in\mathbb Q^\times$. Then $q_k=t^3q_j$ and the identity gives $y_k=t^2y_j$. Equation (3.3) gives $v w_i=2y_i n_i+u_1q_i$ for $i=j,k$, whence $w_k=t^3 w_j$. The cube generators $\alpha_i=(w_i+q_i\sqrt D)/2$ would satisfy $\alpha_k=t^3\alpha_j$. As fractional ideals, $\mathfrak a_k^3=(t)^3\mathfrak a_j^3$ forces $\mathfrak a_k=(t)\mathfrak a_j$ by unique ideal factorization. The defining four marked lines are distinct, which rules this out. [Part II, Definition 3.1 and equations (3.3), (3.5)](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf) · [Algebraic elimination and alignment in Lean](CubicRatioExceptions.lean)

There are two consequences for large good primes. If $q_k/q_j=(s/r)^3$ in lowest terms, the integer $r n_k-s n_j$ is nonzero. Every good prime at which the local root equals $s/r$ divides that integer. This includes every good prime $p\equiv2\bmod3$. Writing $q_j=d r^3$ and $q_k=d s^3$ gives $|r|,|s|\ll B^{1/3}$. Since $|n_i|\ll B^2$, the product of these distinct primes is $O(B^{7/3})$.

If $q_k/q_j$ is not a rational cube, put $\alpha^3=q_j^2q_k$ and $K=\mathbb Q(\alpha)$. Then the nonzero integer $q_j^2 E_{jk}$ is the norm of $q_j n_k-\alpha n_j$. At each good $p>3$, $p\nmid3q_jq_k$, so the polynomial discriminant is a unit. The root $\alpha\equiv q_j n_k/n_j\bmod p$ picks a degree-one prime of $K$ dividing this principal ideal. Their product over the good primes divides a nonzero ideal. This gives a constraint on the large-divisor range where the preceding seven-coordinate Fourier estimate stops.

## A worked field

At $D=-45131$ the marked reduced ideal norms are $69,87,93,111$. The fourth value is the largest and gives $y_1=111$. In the coordinate order $2,3,4$, one nondegenerate choice is
$$
(y_j)=(69,87,93),\quad (w_j)=(-431,-1609,-1003),\quad (q_j)=(5,-1,-7),
\quad (u_1,v)=(780,6),\quad (n_j)=(-47,-51,-3).
$$
Here $m=-181$ and $(E_{23},E_{24},E_{34})=(-767078,-726896,-928530)$. All three integers are nonzero and divisible by 181. The reproduction checks the cube generators as ideals, their product, the fourth reduced line, the nonzero norm factors and all three equations (3.5). It also tests the collision inequality for every cube class represented by pairs up to a finite size. [Arithmetic checker](check-cubic-ratio-exceptions.py) · [Exact outputs](CubicRatioExceptionsCheck.json) · [Earlier PARI-checked field census](ResidualPlaneCheck.json)

These estimates remove sparse primary sets from a possible linear main term. The positive density and the coefficient for the remaining primary tuples still require proof. The full odd-prime Sylow distribution also remains open. Pagano, Cogentic and Google DeepMind supplied the parametrization and the local and geometric field-count estimates. Syxtek with Codex derived the restricted count, the cubic-ratio bounds and the nonzero norm constraint here. [Primary manuscripts and author credits](https://github.com/google-deepmind/superhuman/tree/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra) · [Registered conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
