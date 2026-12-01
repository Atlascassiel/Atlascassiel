# Four cubic fields with first inert primes 2, 2, 2 and 5

For all sufficiently large $X$, at least $cX^{1/3}$ distinct negative fundamental discriminants $D$ with $X<|D|\le2X$ have four cubic fields of discriminant $D$ whose first inert primes are $2,2,2,5$. Here $c>0$ is independent of $X$. Each such discriminant contributes at least three unordered pairs of cubics with first inert prime 2. A rational prime is inert in a cubic field when it remains a single unramified prime of residue degree three.

Varying the parameters gives more than every fixed multiple of $X^{1/3}$ for all sufficiently large $X$. At $D=-275511$, these are all four cubic fields and the full 3-primary class group is $C_3\times C_3$. The construction also produces larger 3-primary groups. On this family one finite sum of quadratic characters separates the exact elementary group from every larger possibility. Counting its residues remains open. [Exact Cohen–Lenstra question](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier cyclic family at the same prime](FirstPrimeTwo.md) · [The pair count on the order-nine slice](FirstInertPrimes.md)

## Two cubics with the same field discriminant

Take positive odd integers $s,v$ with $1\le s/v\le12/5$, $3\mid v$, $3\nmid s$, $5\mid s+v$ and $5\nmid v$. Keep parameters for which
$$d=F(s,v)=s^6-56s^3v^3+676v^6$$
is squarefree. The polynomial $F(t,1)$ is $(t^3-28-6\sqrt3)(t^3-28+6\sqrt3)$, which is positive on this interval and has six distinct complex roots. We have $d\equiv5\bmod8$ and $d\equiv1\bmod3$. Thus $D=-3d$ is fundamental, 2 splits in the quadratic field, and 3 ramifies.

Use the two polynomials $f_i(z)=z^3-3a_i z-b_i$ with
$$(a_1,b_1)=(sv,s^3-26v^3),\qquad(a_2,b_2)=(3sv,s^3+26v^3).$$
The two expressions $b_i^2-4a_i^3$ equal $d$. Both cubics are irreducible modulo 2, where they reduce to $z^3+z+1$. Both polynomial discriminants are $-27d=9D$. The identities come from the Craig norm construction with its three parameters set to $s,v,3v$. Here the positive value of $d$ yields imaginary quadratic resolvent of discriminant $-3d$. [Craig's construction and references](CraigConductorTriples.md)

The index of each power basis is exactly three. Indeed $f_1(s+v)=(3v)^3$ and $f_2(s+3v)=v^3$, both divisible by 27. In either case let $r$ be the corresponding argument and $k=f_i(r)/27$. If $\theta$ is a root of $f_i$, then $\beta=(\theta-r)^2/3$ satisfies the monic integral polynomial
$$z^3-(r^2+2a_i)z^2+\big((r^2-a_i)^2-18rk\big)z-27k^2.$$
This follows by multiplying the two translated cubic expressions in the checked identity. The coefficient of $\theta^2$ in $\beta$ is $1/3$, so $\beta$ lies outside the power basis and $3\beta$ lies inside it. Hence 3 divides the index. Since $d$ is squarefree and coprime to 3, no larger index can have its square dividing $27d$. Both **field** discriminants are therefore $D$. [Polynomial identities in Lean](FirstPrimeTwoPairs.lean)

Modulo 5 the pair $(s,v)$ is a nonzero scalar multiple of $(1,-1)$. Changing the variable by the same scalar gives $z^3+3z+3$ and $z^3-z$ up to nonzero factors. The first has no root in $\mathbf F_5$. The second has the three distinct roots $0,1,-1$. Both primes 2 and 5 avoid the power-basis index. Consequently the cubic fields are distinct, both are inert at 2, and only the first is inert at 5.

## The four first inert primes

By Hasse's correspondence the two fields determine different lines in the space of unramified cubic characters of the quadratic class group. Choose representatives $\chi_1,\chi_2$. Their span has four lines, represented by $\chi_1,\chi_2,\chi_1+\chi_2,\chi_1-\chi_2$. At a split rational prime, a nonzero character value on one prime above it means that the cubic is inert there. Choosing the other prime changes the sign. [Klagsbrun, Proposition 2.1](https://arxiv.org/pdf/1701.02834)

At 2 the two values are both nonzero in $\mathbf F_3$. Exactly one of their sum and difference vanishes. Hence three lines are already detected at 2. At 5 the values are nonzero and zero, respectively, so both the sum and the difference are nonzero. The fourth cubic ramifies at 3 because its discriminant is $D$. Its first inert prime is therefore 5. Larger class groups can supply additional cubics outside this plane.

## Counting distinct discriminants

Put $B=X^{1/6}$. The chosen sector with $X<3F(s,v)\le2X$ is a dilation by $B$ of a bounded region with positive area and piecewise smooth boundary. It suffices to restrict to $s\equiv7,\ v\equiv3\bmod30$. In this class $F$ is nonzero at the primes 2, 3 and 5. For every prime $\ell>5$ the pair $(1,0)\bmod\ell^2$ gives $F=1$ and is compatible with the required class modulo 30. There is no local square obstruction.

The squarefree-value theorem for binary forms applies because $F$ has degree six and nonzero discriminant. To localize it, sieve finitely many prime squares on the chosen lattice class in the sector. The number surviving is given by the area and the finite local factors. The loss from larger prime squares is bounded by the same loss in an enclosing positive box. The full squarefree theorem on that box makes its upper density tend to zero as the cutoff grows. The local product is positive, since at good primes the probability of a square divisor is $O(\ell^{-2})$. This gives $\gg B^2$ squarefree parameter pairs. [Xiao, Theorem 1.1, incorporating the Greaves and Helfgott squarefree estimates](https://arxiv.org/html/1505.05587)

To bound repeated values, consider the projective surface $F(s,v)=F(s',v')$. It is smooth because a binary form with distinct roots has no common nonzero zero of its two partial derivatives. Each solution with squarefree value has primitive parameter pairs, so each positive quadruple gives a distinct rational projective point of height $O(B)$. On its finitely many lines the surface contributes $O(B^2)$ such points. Away from the lines the bound is $O_\epsilon(B^{3/\sqrt6+\epsilon}+B^{1+\epsilon})$. Thus the sum of the squared multiplicities of represented values is $O(B^2)$. Cauchy–Schwarz gives $\gg B^2$ distinct values, proving the stated lower bound. [Salberger's estimate in Stewart and Xiao, equation (2.5)](https://arxiv.org/html/1605.03427)

## Increasing the fixed-slope lower bound

In fact, the number of discriminants with this four-cubic pattern in $(X,2X]$ **divided by $X^{1/3}$ tends to infinity**, with the interval referring to absolute discriminants. To see this, take every odd $n\ge101$ coprime to 5 and put $m=3n+10$. Then $(m,n)=1$ and $3<m/n<3.1$. Set $y=nv,\ z=mv$ and use the pairs
$$(a_1,b_1)=(sy,s^3+y^3-z^3),\qquad (a_2,b_2)=(sz,s^3-y^3+z^3).$$
The common form is
$$F_{m,n}(s,v)=s^6-2(n^3+m^3)s^3v^3+(n^3-m^3)^2v^6.$$
Restrict to $1\le s/y\le12/5$, $v\equiv3\bmod30$, $s\equiv1\bmod6$ and $s\equiv-nv\bmod5$. The mirror discriminant is positive with uniform margins on this compact sector, since $(12/5)^3<(3^{3/2}-1)^2$. The identities $f_1(s+y)=z^3$ and $f_2(s+z)=y^3$ give the same index argument. Modulo 5 the triple $(s,y,z)$ is proportional to $(1,-1,-3)$. All four first-prime labels persist.

For each fixed slope the squarefree parameter count is asymptotic to $c_{m,n}X^{1/3}$. Changing from $y$ to $v=y/n$ costs a factor $1/n$ in area. The real area in $(s,y)$ has a uniform positive lower bound. The residue restrictions at 2, 3 and 5 cost a fixed factor. At other primes use the squarefree local factors of $F_{m,n}$. If $\ell\nmid R=30mn(m^3-n^3)$, smooth lifting gives a lost fraction at most $7/\ell^2$. For $\ell\mid R$ the loss is at most $7/\ell$ since the sextic is monic in $s$. At bounded primes outside 2, 3 and 5 the permitted pair $(1,0)\bmod\ell^2$ supplies a fixed positive factor. Splitting the sum of $1/\ell$ over bad primes at $\log(3R)$ and applying Mertens' estimate below that point gives
$$c_{m,n}\gg\frac{1}{n(\log\log(100n))^A}$$
for a fixed $A$. These lower bounds have divergent sum over the selected $n$.

It remains to exclude counting the same fields at different slopes. For the sextic set $u=((m^3+n^3)/(m^3-n^3))^2$. The invariant obtained by taking the fifth power of the degree-two binary-form invariant and dividing by the sextic discriminant is a fixed nonzero constant times $(10-u)^5/(u-1)^3$. This is strictly decreasing for $u>1$, and $u$ is strictly decreasing with $m/n>1$. Different slopes therefore give inequivalent forms even over the algebraic closure. On a surface equating two such forms any line of nonzero common value would give a linear equivalence by projecting to the two coordinate pairs. Thus distinct slopes have only $o(X^{1/3})$ parameter collisions per fixed pair. For a single slope at most $6\cdot6!$ linear automorphisms can match each point, since they permute six distinct roots and each projective map has at most six scalar lifts. The smooth-surface bound above handles all remaining matches. Apply this argument to an arbitrary **fixed finite** list of slopes first. The limit inferior of the distinct count divided by $X^{1/3}$ is at least the sum of their constants divided by $6\cdot6!$. Divergence proves the claim. The argument gives no fixed improvement in the exponent. [Calculation of the invariant, discriminant and collision estimates](CraigConductorTriples.md#why-slopes-count-different-fields) · [Stewart and Xiao](https://arxiv.org/html/1605.03427)

## A finite test for the exact elementary group

Let $\chi_d(m)=(d/m)$ be the primitive quadratic character. For these parameters put
$$S(d)=\sum_{1\le m\le d/3}\chi_d(m).$$
Then $h(-3d)=2S(d)$. To see this, use the finite Dirichlet class-number formula $h(D)=-|D|^{-1}\sum_{a=1}^{|D|}a\chi_D(a)$. Write $a=t+rd$ with $1\le t\le d$, $0\le r\le2$, and $\chi_D=\chi_{-3}\chi_d$. Since $d\equiv1\bmod3$, summing in $r$ yields $-d,-d,2d$ according as $t$ is $0,1,2\bmod3$. The character $\chi_d$ has mean zero, so $h(-3d)=-\sum_{t\equiv2\bmod3}\chi_d(t)$. Evenness of $\chi_d$ pairs the classes 0 and 1 under $t\mapsto d-t$ (the endpoint has value zero). The class 0 contributes $\chi_d(3) S(d)=S(d)$, proving the formula. [Dirichlet class numbers and short character sums](https://www.jstage.jst.go.jp/article/kyushujm/71/1/71_197/_pdf)

The two independent cubic characters force 3-rank at least two. Thus the full 3-primary group is $C_3\times C_3$ **if and only if** $S(d)\equiv9$ or $18\bmod27$. Two fields demonstrate what the common congruence conditions leave open.

| $(s,v)$ | $D$ | Full class group | 3-primary group |
|---|---:|---|---|
| $(7,3)$ | −275,511 | $C_{156}\times C_3$ | $C_3\times C_3$ |
| $(37,33)$ | −2,320,980,987,711 | $C_{51012}\times C_6\times C_2\times C_2$ | $C_9\times C_3$ |

Both parameter pairs are $(7,3)\bmod30$. For the first, $d=91837$ and summing the character gives $234\equiv18\bmod27$. Its polynomials are $z^3-63z+359$ and $z^3-189z-1045$. For the second, the class number is 1,224,288, divisible by 27. The fixed congruences secure the cubic splitting pattern while permitting both class-number outcomes.

The family establishes growth for same-discriminant cubic pairs before restricting to $9\parallel h(D)$. An estimate for $S(d)\bmod27$ in the family would address that restriction. The original conjecture further requires proportions over all fundamental discriminants, all group types and every odd prime.

## Verification and attribution

Run the accompanying GP file from the CohenLenstra directory with PARI/GP. For $v\le81$ at slope three it checks all 34 squarefree parameter pairs in the sector. Their 34 discriminants are distinct. It computes maximal cubic orders and prime decompositions at 2 and 5, verifies three full class groups with unconditional PARI certificates, enumerates all four cubics at −275,511, and compares the short character sum with seven independent class numbers. Five additional slopes passed the field and splitting checks. Six supporting declarations passed Lean 4.33.1 with the project axiom allowlist. The asymptotic lower bound uses the cited theorems in the written argument. [GP verifier](check-first-prime-two-pairs.gp) · [Lean declarations](FirstPrimeTwoPairs.lean) · [Draft for the problem Activity](FirstPrimeTwoPairsActivity.txt)

Syxtek (GitHub **Atlascassiel**) with Codex. The construction draws on Craig, Hasse, Dirichlet, Greaves, Helfgott, Salberger, Stewart and Xiao. Lee, Lee and Yoo proved a larger lower bound for the general family of imaginary quadratic fields of 3-rank at least two. Here the additional conclusions specify the two cubics, their first inert primes and the exact group test. [Lee, Lee and Yoo](https://doi.org/10.1142/S1793042123500306) · [Problem Activity and other contributors](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
