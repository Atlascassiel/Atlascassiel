# Counting unramified planes that contain the real unit

There are two infinite families in which the real fundamental unit passes the local test at three. One family gives genuine unramified $C_3\times C_3$ extensions of imaginary quadratic fields. In the other family, an ideal class makes the same unit-only test give a false positive for the jump in 3-rank. In both families three is inert in the real quadratic field.

Order the imaginary quadratic fields by the absolute value of their fundamental discriminant $D$. The following bounds hold for every $\epsilon>0$ and all sufficiently large $X$.

| Objects with $\lvert D\rvert\le X$ | Lower bound |
|---|---|
| Distinct unramified $C_3\times C_3$ extensions whose two-dimensional space of Kummer classes contains the real unit line | $\gg_\epsilon X^{1/3-\epsilon}$ |
| Distinct totally real cubic fields of the paired discriminants for which the unit passes and an ideal class obstructs the jump | $\gg_\epsilon X^{1/3-\epsilon}$ |
| Distinct imaginary quadratic base fields in each family separately | $\gg X^{1/4}$ |

Here $\gg_\epsilon$ allows a positive constant depending on $\epsilon$. The first two counts allow distinct objects over a common quadratic discriminant. The third counts each discriminant once. Neither bound supplies the linear main term of the first open two-generator moment. Quantitative results already give stronger bounds for imaginary quadratic fields of rank at least two when the unit-line and local restrictions are dropped. [Earlier bounds and attribution](NonicSecondMoment.md#bounds-and-numerical-checks)

## Which planes contribute

Let $K=\mathbf Q(\sqrt D)$ and let $R=\mathbf Q(\sqrt{-3D})$ be its real mirror. Exclude $D=-3$. Let $s$ and $r$ be the 3-ranks of the class groups of $R$ and $K$, respectively. The 3-rank is the dimension of the subgroup killed by three over $\mathbf F_3$. In $R$, take the classes of elements $\alpha$ for which $(\alpha)$ is the cube of a fractional ideal, identifying elements that differ by a cube. These classes form a vector space $V$. Its one-dimensional subspace $L$ comes from ordinary units. The map $[\alpha]\mapsto[I]$, where $(\alpha)=I^3$, identifies $V/L$ with $A=\mathrm{Cl}(R)[3]$. The subspace $W$ satisfying the local unramified condition at three has dimension $r$. By Kummer descent its planes classify the unramified $C_3\times C_3$ extensions of $K$. The local map on $V$ has rank at most one. [Descent and local criteria](MirrorCupFibers.md#the-same-open-count-from-totally-real-cubic-fields)

Put $e=\dim(W\cap L)$ and let $j=\dim\operatorname{im}(W\to A)=r-e$. The total plane count splits as

$$
e\,\frac{3^j-1}{2}+
3^{2e}\frac{(3^j-1)(3^j-3)}{48}.
$$

If $L\subset W$, each line in the image gives one plane through $L$ by taking its inverse image. Every plane disjoint from $L$ projects isomorphically onto a plane in the image. After choosing one lift, the others are graphs of linear maps from that plane to $W\cap L$. There are $3^{2e}$ choices. Counting ordered independent pairs and dividing by $|\mathrm{GL}_2(\mathbf F_3)|=48$ gives the formula. In particular the number through $L$ is at most $(3^s-1)/2$, the number of totally real cubic fields of discriminant $\operatorname{disc}(R)$ by Hasse's correspondence. Summing over the paired discriminants gives an $O(X)$ upper bound for this part alone. The same upper bound applies to the false-positive cubic fields in the table. [Paired cubic count and its asymptotic](MirrorCupFibers.md#the-same-open-count-from-totally-real-cubic-fields) · [Checked plane-count identity](RealUnitPlanes.lean)

## Two classes with a prescribed local behavior

Choose $k=1$ for the false positives and $k=3$ for the genuine planes. Let $q$ be a prime with $q\equiv7\pmod{15}$ and $t>1$ odd. Require $q\mid t^2+t+1$ and $\gcd(t,q^2-k^2)=1$. Use the additional congruences in the table.

| $k$ | Conditions on $t$ | Additional condition on $q$ |
|---|---|---|
| $1$ | $t\equiv4\pmod9$, $t\equiv2\pmod5$ | none |
| $3$ | $t\equiv1\pmod{27}$, $t\equiv3\pmod5$, $t\equiv8\pmod{31}$ | $q\equiv7\pmod{31}$ |

Set

$$
b=\frac{q(t-1)}k,\qquad g=\frac{k(t^2+t+1)}q,\qquad B=g-b.
$$

Take $B>2$ and put $R=\mathbf Q(\sqrt{B^2-4})$, $u=(B+\sqrt{B^2-4})/2$ and $\alpha=u+b$. The integer $B^2-4$ lies strictly between $(B-1)^2$ and $B^2$. Thus $R$ is quadratic. We have $u\bar u=1$, $bg=t^3-1$, $N\alpha=1+bB+b^2=t^3$, and $\operatorname{Tr}\alpha=B+2b=g+b$.

Every prime dividing the ideals of both $\alpha$ and $\bar\alpha$ would lie over some $p\mid t$ and would divide $g+b$. But $kq(g+b)\equiv k^2-q^2\pmod p$, nonzero by construction. Thus the conjugate ideals are coprime. Their product is $(t)^3$, so each is a cube ideal. In particular $[\alpha]\in V$.

Both rows give $B\equiv4\pmod5$ and $B\equiv0\pmod9$. The unit $u$ is not a global cube. Otherwise $u=v^3$ for an integral unit of norm one. If $w=\operatorname{Tr}v$, then $B=w^3-3w$. Modulo five this expression only takes the values $0,2,3$. Thus $[u]$ spans $L$.

Three is inert in $R$ because $B^2-4$ is a nonsquare modulo three. Write $d=\operatorname{disc}(R)$, so that the imaginary mirror has fundamental discriminant $D=-3d$. Here the local test on a 3-adic unit $z$ is $z^8\equiv1\pmod{9\mathcal O_R}$. We have $u^2\equiv-1\pmod9$. Consequently $u$ passes, and the spanning property shows that a fundamental unit also passes. If $k=1$, we have $b\equiv3\pmod9$. Expansion gives $(u+b)^8=1-8ub\pmod9$, which differs from one since $u$ is a unit and $3\nmid8$. Thus $[\alpha]$ is outside the unit line, the local map is nonzero, and $r=s\ge1$. Every one of the $(3^s-1)/2$ paired real cubic fields exhibits the false positive.

If $k=3$ we have $9\mid b$, so $\alpha$ also passes. Independence follows from a separate test at 31. Here $B\equiv12$ and $b\equiv6\pmod{31}$. The polynomial $z^2-Bz+1$ has the simple root $4$ modulo 31. The order generated by $u$ is maximal at 31 because its discriminant is nonzero modulo 31. Reduction at the corresponding degree-one prime sends $u$ to the cube $4$ and $\alpha$ to the nonzero noncube $10$. A relation $\alpha=u^a v^3$ would force $v$ to be a unit locally at this prime and would make $10$ a cube. Thus $[u]$ and $[\alpha]$ span a plane in $W$. Other real ideal classes may still affect $r-s$. [Seven checked algebraic identities and finite-field tests](RealUnitPlanes.lean)

## Counting parameters and distinct fields

First fix $q=7$. Valid $t$ occupy a full arithmetic progression in each row. The values $t=67$ and $t=163$ meet the respective conditions, and the conditions persist modulo a common multiple of the fixed moduli, $q$, and $q^2-k^2$. For $T\le t\le2T$, $B$ increases strictly for large $T$ and $B\asymp T^2$. Hence $|D|\le3(B^2-4)\ll T^4$. For a fixed real quadratic field, the possible $u>1$ in this interval of traces have bounded multiplicity. Indeed the quotient of two distinct ordered totally positive norm-one units is at least $(3+\sqrt5)/2$, since its integral trace is at least three. The endpoints of the interval of possible $u$ have bounded ratio. This proves the lower bound $\gg X^{1/4}$ for distinct fundamental discriminants in each row. No squarefree-values assertion is required.

For the stronger marked counts take $T\le t\le2T$ and $\sqrt T/4\le q\le\sqrt T/3$ in the specified fixed prime progression. Then $B\asymp T^{3/2}$ and $|D|\ll T^3$. There are $\gg\sqrt T/\log T$ eligible primes by the prime number theorem for a fixed arithmetic progression. For each sufficiently large such $q$ choose one nontrivial cube root of unity modulo $q$ as the residue of $t$. This enforces $q\mid t^2+t+1$. Let $m$ be the fixed modulus for the other conditions on $t$ in the row. Its specified residue is coprime to $m$. Inclusion and exclusion at the other primes dividing $q^2-k^2$ gives the number of eligible $t$ as

$$
\frac{T}{mq}\prod_{\substack{p\mid q^2-k^2\\p\nmid m}}(1-1/p)
+O\!\left(2^{\omega(q^2-k^2)}\right).
$$

The product is $\gg1/\log\log T$ by the standard lower bound for $\varphi(n)/n$. The error is $O_\eta(T^\eta)$ for every $\eta>0$, by the divisor bound. Thus there are $\gg T/(\log T\log\log T)$ parameter pairs in each row.

To control repeated representations, fix $R$, one of its admissible $u$, and one nonzero cube class $[\alpha_0]$ arising from the construction. Write $(\alpha_0)=I_0^3$. Any other integral representative of this class is $\alpha=\alpha_0 z^3$ with $z\in I_0^{-1}$. Choose a $\mathbf Z$-basis $(v_1,v_2)$ of $I_0^{-1}$ and an integral basis $(1,\omega)$ of $\mathcal O_R$. The coefficient of $\omega$ in $\alpha_0(xv_1+yv_2)^3$ defines an integral binary cubic $F(x,y)$. Every coefficient is integral since $\alpha_0 I_0^{-3}=\mathcal O_R$.

This cubic is irreducible over $\mathbf Q$. A rational projective root would give a nonzero $z$ such that $\alpha_0z^3$ is rational. Its norm is a rational cube, since $N\alpha_0$ is a cube. A rational number whose square is a rational cube is itself a rational cube, by prime valuations and the sign. This would make $[\alpha_0]=0$. A reducible rational binary cubic always has a rational projective root.

Since $\alpha=u+b$ with rational integral $b$, the equation for $(x,y)$ is $F(x,y)=h$, where $h$ is the $\omega$-coefficient of $u$. Its absolute value is $[\mathcal O_R:\mathbf Z[u]]=\sqrt{(B^2-4)/d}\ll T^{3/2}$ and is nonzero. The solution is primitive. If $p$ divided both coordinates, then $\alpha\in p^3\mathcal O_R$, contrary to coprimality with its conjugate. The uniform Bombieri–Schmidt bound for primitive Thue equations gives $O(3^{1+\omega(|h|)})=O_\eta(T^\eta)$ such pairs, independently of the coefficients of $F$. If $F$ has content larger than one, divide it and the soluble right side by the content. Each solution determines $\alpha$, $t=\sqrt[3]{N\alpha}$, $b=\alpha-u$, and $q=kb/(t-1)$. [Bombieri and Schmidt, *On Thue's equation*](https://doi.org/10.1007/BF01405092) · [Akhtari, precise uniform bound on page 2](https://pure.mpg.de/rest/items/item_3122079_1/component/file_3122080/content#page=2)

There are $O(1)$ possible $u$ per field in the dyadic range, by the unit-spacing argument above. For $k=3$, each constructed plane has exactly six vectors outside $L$. It therefore accounts for $O_\eta(T^\eta)$ parameter pairs. For $k=1$, a field with $S=3^s\ge3$ has $3S$ virtual cube classes and $(S-1)/2$ paired cubic fields. The ratio $3S/((S-1)/2)$ is at most nine. Thus the total number of parameter pairs is at most $O_\eta(T^\eta)$ times the total number of distinct false-positive cubic fields. Taking $T$ a sufficiently small constant times $X^{1/3}$ proves both marked bounds in the table.

One can keep the regulators small as well. For any fixed $0<\theta<1/3$, the bounds above still hold with exponent $1/3-\epsilon$ and the additional restriction $X^\theta<|D|\le X$. Indeed the contribution below $X^\theta$ is $O(X^\theta)$ in each count. Apply the proved lower bound with a smaller $\epsilon$ if necessary. The regulator of $R$ is at most $\log u=O_\theta(\log |D|)$ on the retained fields.

## How much small fundamental units can contribute

Write $\operatorname{Reg}(R)=\log\varepsilon_R$, where $\varepsilon_R>1$ is the smallest unit greater than one in a fixed real embedding. For every fixed $c<11/9$, the fields with $\operatorname{Reg}(R)\le c\log d$ contribute **$o(X)$** to the planes through the unit line. Their false-positive real cubic count is also $o(X)$. Thus this entire range can be omitted from the first summand in the plane formula at the scale of the missing main term. The second summand, including its contribution on this range, still requires an estimate.

To prove this, take $Y<d\le2Y$ with $c>0$. Write $a=|\operatorname{Tr}\varepsilon_R|$, $\sigma=N\varepsilon_R\in\{1,-1\}$ and $v=[\mathcal O_R:\mathbf Z[\varepsilon_R]]$. The identity $a^2-dv^2=4\sigma$ gives $1\le v\ll_c Y^{c-1/2}$ and $a\ll v\sqrt Y$. For each $v$, the number of allowed classes $a\bmod v^2$ is $O_\eta(v^\eta)$ for every $\eta>0$. There are at most two roots at each odd prime power. At powers of two, writing an even root as $2w$ reduces to the roots of $w^2\equiv\pm1$ and gives an absolute bound. Counting integers in the allowed classes and summing over $v$ bounds the number of such fields by

$$
O_{c,\eta}(Y^{A+\eta}),\qquad A=\max(1/2,c-1/2).
$$

In this interval each field contributes at most $(3^s-1)/2$ to either marked count. Heath-Brown and Pierce bound the unrestricted sum of $(3^s)^4$ by $O_\eta(Y^{11/6+\eta})$. Hölder's inequality now bounds each marked count by $O_{c,\eta}(Y^{3A/4+11/24+\eta})$. The exponent before $\eta$ is below one when $A<13/18$, exactly the required strict upper range for $c$. Summing dyadic intervals up to $3X$ proves the claim. For $c\le1$, the pointwise estimate $3^s\ll d^{0.3194}$ of Chan and Koymans gives the stronger bound $O_\eta(X^{0.8194+\eta})$. These arguments allow both signs of the unit norm and all splitting types of three. [Heath-Brown and Pierce, Corollary 1.3](https://arxiv.org/pdf/1409.3177#page=4) · [Chan and Koymans, Theorem 1.1](https://arxiv.org/pdf/2505.00611#page=1)

## Two certified examples

Across **30,391 imaginary quadratic fields** through absolute discriminant 100,000, excluding $D=-3$, there are **214** unramified planes. Of these, **207 contain the real unit line** and **seven require two independent projected ideal classes**. The 2,714 fields with $\operatorname{Reg}(R)\le\log d$ account for 44 and four planes respectively. They account for 164 of the 761 false-positive real cubic fields. The program checks the regulator cutoff both from a certified fundamental unit and by enumerating integer solutions of the two signed Pell equations. [Census and complete checks](check-real-unit-planes.gp)

| $k,q,t$ | $B$ | Real $d$ | Imaginary $D$ | Real and imaginary 3-ranks | Class of $\alpha$ at three |
|---|---:|---:|---:|---|---|
| $1,7,67$ | 189 | 35,717 | $-107,151$ | $1,1$ | fails |
| $3,7,163$ | 11,079 | 122,744,237 | $-368,232,711$ | $1,2$ | passes |

PARI certified the class groups on both sides and verified that the ideal cube root of $(\alpha)$ is nonprincipal in both examples. It also checked the ordinary fundamental unit and $\alpha$ in the full local residue group. The two cubic polynomials $x^3-3x-B$ and $x^3-3tx-(B+2b)$ have the same *polynomial* discriminant. In the first row their *field* discriminants are $D$ and $9D$. In the second they are distinct cubic fields of the same fundamental discriminant $D$. Their normal closures give two independent unramified cubic extensions over the imaginary quadratic field. The compositum of the two cubic fields has degree nine and discriminant $D^4$. It is the reflection-fixed subfield in the degree-18 closure. The degree-nine fields in the earlier $9T12$ count have discriminant $D^3$ and a degree-54 closure. [Reproduce the certified computations](check-real-unit-planes.gp) · [The degree-54 correspondence](NonicSecondMoment.md)

As a separate parameter check, enumerating the prescribed progressions with $10^{10}\le t\le2\cdot10^{10}$ and $25{,}000\le q\le33{,}333$ gave 717,551 qualifying pairs across 104 primes for $k=1$ and 305 pairs across four primes for $k=3$. The program verified the norm and local congruences on every pair. These are parameter totals. The multiplicity argument above is what converts parameter counts into field counts. [Reproduce the congruence sieve](check-real-unit-planes.gp)

## A shorter-discriminant specialization that loses independence

Taking $b=3(t-1)$ and $g=(t^2+t+1)/3$ leads to $t=3h+4$ and $B=3h^2-2$. Now $B^2-4=h^2(9h^2-12)$, which looks promising for counting many discriminants. But if $w=(3h+\sqrt{9h^2-12})/2$, then $w\bar w=3$ and $u=w^2/3$ for $h>0$. Expanding gives $(1+w)^3/u=9h+9+\bar u$. Conjugating yields $\alpha=u(1+\bar w)^3$. The two classes coincide for every parameter. This explains why the shorter discriminant fails to produce a plane.

Syxtek (GitHub **Atlascassiel**), working with Codex. The earlier Activity observation by **perturbedmuffin** distinguished the first moment from the missing higher moments. **xor2k** holds the earlier R3.H3 submission. Hasse's correspondence, Kummer reflection and the Bombieri–Schmidt theorem supply the cited arithmetic inputs. The full $C_3^2$ count divided by the number of imaginary quadratic fields still needs a limit of $1/48$ on this route. The original problem also asks for every odd prime and finite abelian target group. [Exact problem and contributor Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
