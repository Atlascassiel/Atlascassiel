# Cancellation in the cubic-residue factor for two independent 3-classes

A further bound now transfers a power saving in the number of primary tuples to a power saving for genuine field–subgroup pairs. It applies to rational cube ratios and large square divisors. [Actual field count and worked example](CubicRatioExceptions.md)

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

Carlo Pagano's parametrization describes two independent order-three ideal classes using four primary integers and three auxiliary integers. I computed the exact finite Fourier transform of the centered number of local directions in the three auxiliary coordinates. It gives a power saving when the four primary integers vary together in a smooth box, even after requiring each selected prime to divide the determinant exactly once. The estimate also holds when the three auxiliary coordinates range over actual integer triples in a smooth weight. The cutoff is on the **product** of the selected primes. [Pagano, Part II, Lemma 3.2 and Proposition 5.9](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf)

For primary scale $B$ and fixed $0<\eta<1$, I obtain a total absolute error $O_{\epsilon,W}(B^{4-\eta/3+\epsilon})$ for squarefree products up to $B^{2-\eta}$. The whole box has order $B^4$. In the field problem $B=X^{1/4}$, where $X$ is the discriminant scale. The determinant can have size $B^3$. Its larger divisors and the actual count of auxiliary lattice points remain open. For the primary coordinates alone, the full product over all good primes up to $B^{1/((A+100)\log\log B)}$ has mean one with error $O_{A,W}((\log B)^{-A})$ after scaling by $B^4$ and taking a weight of integral one. The finite equations and the modulus-seven certificate have Lean proofs. The general Fourier and averaging arguments are written below. [Lean certificates](CubicResidueFourier.lean) · [Exact integer checks](CubicResidueFourierCheck.json)

## What this changes for the conjecture

Write $T_D=|\mathrm{Cl}(D)[3]|$. If $g(D)$ is the number of subgroups isomorphic to $C_3\times C_3$, then $48g(D)=(T_D-1)(T_D-3)$. The first factor chooses a nonzero 3-torsion element. The second chooses one outside its line. Each plane has 48 ordered bases. Davenport–Heilbronn gives mean $T_D\to2$. A mean of **6** for $T_D^2$ would therefore give $1/48$ plane per field on average. The density of negative fundamental discriminants multiplies this by $3/\pi^2$, giving the sought coefficient $1/(16\pi^2)$. The previous pair estimates transfer that coefficient to the surviving count $G_2(X)$ on $X<|D|\le2X$. [Plane count and discarded pairs](ResidualPlanes.md)

Pagano's December 3 manuscript obtains $\sum_{0<-D\le X}T_D^2\ll X$, with the sum over fundamental discriminants. This gives $G_2(X)=O(X)$. Our existing construction supplies $G_2(X)/X^{1/4}\to\infty$. The exact linear coefficient is still unknown. Part I of Pagano's work obtains mean $|\mathrm{Cl}(D)[5]|\to2$. For example, every nontrivial 5-Sylow subgroup contributes at least four nonidentity elements killed by 5. Its upper limiting frequency is therefore at most $1/4$, and the trivial 5-Sylow subgroup has lower limiting frequency at least $3/4$. The exact site problem asks for a limit for every finite abelian group at every odd prime. [Part I, Theorem 1.1](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/average_5_torsion.pdf) · [Part II, Theorem 1.1](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf) · [Growing family of surviving planes](MovingPlaneSieve.md) · [Exact site statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## The local directions

Put $(v,a,b,c)=(v_1,q_2,q_3,q_4)$ and $M=abc-v^3$. At a good prime $p$ in Part II, $p>2$, $p\parallel M$, and $vabc$ is a unit modulo $p$. Here $p\parallel M$ means that $p$ divides $M$ exactly once. A primitive auxiliary vector has three nonzero coordinates modulo $p$. Pagano's equation (3.5), in the projective chart $[1:y:s]$, becomes

$$
ays=v,\qquad bs=vy^2,\qquad cy=vs^2 .
$$

It is equivalent to $y^3=b/a$ and $s=v/(ay)$. This follows by elimination and $abc=v^3$ in the residue field. Thus the exact local multiplicity is $\rho(b/a)$, where $\rho(r)$ counts unit roots of $x^3=r$. It also equals $\rho(ba^2)$ because the two arguments differ by the cube $a^3$. Primes $2\bmod3$ and $p=3$ have one root for every unit. The calculations below concern $p>3$. [Original local calculation, Part II pp. 42–43 and 48](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf) · [Formal elimination in any field](CubicResidueFourier.lean)

Define $f(a,b)=\rho(b/a)-1$ on pairs of units and extend it by zero on the axes. For $p\equiv1\bmod3$, the values on units are $2$ and $-1$, with mean zero. Inversion and multiplication by a cube preserve $\rho$. On $abc=v^3$ with $vabc\ne0$, the three pair weights are equal. Indeed the sum of the three cube classes in the cyclic quotient of order three is zero, so they are either all equal or all distinct. Use the following functions on $\mathbb F_p^4$.

$$
\begin{aligned}
\Delta(v,a,b,c)&=\mathbf1_{vabc\ne0,\ abc=v^3}\,f(a,b),\\
H(v,a,b,c)&=\mathbf1_{v=0}\big(\mathbf1_{c=0}f(a,b)+\mathbf1_{b=0}f(a,c)+\mathbf1_{a=0}f(b,c)\big),\\
F&=\Delta+H,\qquad C(v,a,b,c)=f(a,b)+f(a,c)+f(b,c).
\end{aligned}
$$

The unnormalized finite Fourier transform uses the additive character $e_p(x)=\exp(2\pi i x/p)$ and the ordinary four-coordinate dot product. For $h=(t,u,w,z)$ the identities are

$$
\boxed{\ \widehat F(h)=p^2 F(-t/3,u,w,z),\qquad
\widehat\Delta(h)=p^2 F(-t/3,u,w,z)-p C(h).\ }
$$

For example, at $p=7$ and $u=w=z=1$, the raw transform is $-42$ at $t=0$ and $56$ at $t=-3$. The second frequency lies on the dual cubic $t^3+27uwz=0$. This distinction makes the average estimate possible.

## Proof of the transform

First, $\sum_{a,b}f(a,b)e_p(ua+wb)=p f(u,w)$. Write $b=ra$ and sum over $a\ne0$. This gives $p\mathbf1_{u+wr=0}-1$. The constant term cancels on summing against $\rho(r)-1$. If $u,w$ are units, the surviving ratio is $-u/w$, with the same root count as $w/u$. If either vanishes the result is zero. Applying the identity to the three coordinate planes gives $\widehat H=pC$.

On the support of $\Delta$, write $(v,a,b,c)=v(1,x,y,1/(xy))$. Its weight is $f(x,y)$. Summing over $v\ne0$ and using $\sum_{x,y\ne0} f(x,y)=0$ gives
$$
\widehat\Delta(h)/p=
\sum_{\substack{x,y\ne0\\t+ux+wy+z/(xy)=0}} f(x,y).
$$
For $uwz\ne0$, the right side equals the difference between two torus-point counts. The first counts the Hesse cubic
$$
uX^3+wY^3+zZ^3+tXYZ=0 .
$$
The second counts the Laurent cubic in projective coordinates
$$
uA^2B+wAB^2+tABR+zR^3=0 .
$$
The map is $[X:Y:Z]\mapsto[X^3:Y^3:XYZ]$. On the torus, $x=A/R$, $y=B/R$. Each rational target point has $\rho(y/x)$ rational preimages, as one sees by setting $X=1$. The map has no base point on the source curve since $z\ne0$.

**Smooth case.** Both cubics are smooth when $t^3+27uwz\ne0$. For the Laurent cubic, its points at $R=0$ are $[1:0:0]$, $[0:1:0]$, and $[-w:u:0]$, each smooth. On its torus, vanishing of both derivatives forces $ux=wy=z/(xy)=-t/3$. The Hesse partial derivatives give the same singularity condition. The smooth projective curves have genus one and each has a rational point by the finite-field genus-one bound. Choosing a rational point and its image as origins makes the nonconstant map an isogeny over $\mathbb F_p$. Such curves have equal point counts. To see this, the map commutes with Frobenius $\pi$. Multiplicativity of degrees gives the same degree for $\pi-1$ on the two curves. This separable endomorphism has exactly the rational points as its kernel. The Hesse curve has $\rho(-w/u)+\rho(-z/u)+\rho(-z/w)$ boundary points. The Laurent cubic has three. Subtracting the boundary gives $\widehat\Delta=-pC$. [Frobenius and rational point counting, A. Sutherland](https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf)

**Singular case.** Suppose $t^3=-27uwz$. Write $\alpha^3=w/u$ and choose $\beta=-t/(3u\alpha)$, so $\beta^3=z/u$. After rescaling, the Hesse equation factors as the three lines of $X^3+Y^3+Z^3-3XYZ=0$. If $w/u$ is a cube, the three lines are rational. Their three intersection points are distinct, giving $3p$ projective points. Otherwise Frobenius cycles the three lines, and they have no common point. There are then no rational points. The Laurent cubic has $p$ projective points in both cases. To check this last count, substitute $x=-tA/(3u)$ and $y=-tB/(3w)$. The affine equation is $A^2B+AB^2-3AB+1=0$, with a rational node at $(1,1)$. On the line $(A,B)=(1+s,1+hs)$ its polynomial equals
$$
s^2\big(1+h+h^2+h(1+h)s\big).
$$
The two coefficients have no common root. The vertical line is also not a component. Thus projection from the node parametrizes the curve by its pencil of lines. The two tangent directions are the distinct roots of $1+h+h^2$ in $\mathbb F_p$. Each of the other $p-1$ directions supplies one rational point away from the node, including points at infinity. Adding the node gives $p$. Subtracting the same boundary counts as above now yields $\widehat\Delta=p(p-3) f(u,w)$.

**Coordinate planes.** With exactly two nonzero spatial frequencies, take $u,w\ne0,z=0$ by symmetry. If $t=0$, the ratio $y/x$ is fixed at $-u/w$ for $p-1$ values of $x$. If $t\ne0$, it takes each nonzero value except $-u/w$ exactly once. The two answers for $\widehat\Delta$ are $p(p-1)f(u,w)$ and $-p f(u,w)$. With zero or one nonzero spatial frequency the sum vanishes, by symmetry and the zero mean of $f$. These cases give the displayed formula on all frequencies. For $p\equiv2\bmod3$ both sides vanish identically.

## Cancellation for squarefree moduli

For squarefree $d>1$ coprime to 6 let $\Delta_d=\prod_{p\mid d}\Delta_p$ evaluated at the same integer tuple. Let $W$ be a fixed smooth compactly supported function on $\mathbb R^4$. With $T\ge1$, write $S_d(T)=\sum_m W((m-m_0)/T)\Delta_d(m)$, where $m\in\mathbb Z^4$ and $m_0\in\mathbb R^4$. All estimates below are uniform in the center $m_0$. In particular,
$$
|S_d(T)|\ll_{\epsilon,W} T^{2+\epsilon}\qquad (1<d\le T^2).
$$

The Chinese remainder theorem factors the Fourier transform prime by prime. The unit frequency scaling from the Chinese remainder theorem leaves every local weight invariant. The $p^2$ term in the local transform is supported on $t^3+27uwz=0\bmod p$, including the coordinate-plane contribution. The other term has size at most $6p$. Hence for an absolute $K$,
$$
|\widehat{\Delta_d}(h)|\le K^{\omega(d)} d\sum_{e\mid d} e\,\mathbf1_{e\mid t^3+27uwz}.
$$
Here $\omega(d)$ counts distinct prime divisors. Also $\widehat{\Delta_d}(0)=0$. For $1<d\le T$, Poisson summation and rapid decay of the Fourier transform of $W$ give $|S_d(T)|\ll_A T^4d^{-2+\epsilon}(d/T)^A\ll d^{2+\epsilon}$ with $A>4$.

For $d\ge T$ the effective frequency scale is $J=d/T\ge1$. In a box $\|h\|_\infty\le L$, $L\ge1$, the number satisfying the congruence for a fixed $e\mid d$ is at most
$$
O_\epsilon\big(L^{1+\epsilon}(1+L^3/e)+L^2(1+L/e)\big).
$$
When $uwz\ne0$ as an integer, fix $t$ and write $27uwz=ke-t^3$. There are $O(1+L^3/e)$ possible $k$ and $O_\epsilon(L^\epsilon)$ signed factorizations of each nonzero value. This is the ordinary ternary divisor bound. When a spatial coordinate is zero, squarefreeness gives $e\mid t$ and two spatial coordinates are free. This proves the estimate, including the integer cubic $t^3+27uwz=0$.

Poisson summation contributes the factor $T^4/d^4$. Insert the congruence count at $L=J,2J,4J,\ldots$. The Fourier transform of $W$ decays faster than any power across these boxes. Use $\sum_{e\mid d}e\ll_\epsilon d^{1+\epsilon}$ and the divisor bound. The resulting terms are $\ll_{\epsilon,W}T^\epsilon(d+T^3/d+T^2+T)$ for $T\le d\le T^2$, after adjusting $\epsilon$. This proves the bound. Translating $W$ changes only the phase in Poisson summation.

## Requiring the prime to divide exactly once

For $M\ne0$, define
$$
\Delta_d^{(1)}(m)=\Delta_d(m)\prod_{p\mid d}\mathbf1_{p^2\nmid M(m)} .
$$
Set it equal to zero on $M=0$. Define $S_d^{(1)}(B)=\sum_{m\in\mathbb Z^4}W(m/B)\Delta_d^{(1)}(m)$. For every $0<\eta<1$ and $\epsilon>0$,
$$
\boxed{\ \sum_{\substack{1<d\le B^{2-\eta}\\d\ {\rm squarefree},\ (d,6)=1}}
 |S_d^{(1)}(B)|\ll_{\eta,\epsilon,W} B^{4-\eta/3+\epsilon}.\ }
$$
Thus bounded coefficients depending on $d$ may be inserted. On adding the $d=1$ term, the truncated expansion of the product of the actual good-prime multiplicities has the same main term as weight one. This is an average over all four primary integers in the smooth box.

Write $D_0=B^{2-\eta}$ and $R=B^{\eta/3}$. Expand the last product by inclusion and exclusion as $\sum_{k\mid d,\ k^2\mid M}\mu(k)$. First bound the terms with $k>R$ in absolute value. On their support $d\mid M$, so the number of possible $d$ at a fixed tuple, including their weights, is $O_\epsilon(B^\epsilon)$ by the divisor bound and $|M|\ll_W B^3$. The spatial product $abc$ is nonzero. For fixed $v,k$ write $M=k^2j\ne0$. There are $O_W(B^3/k^2)$ possible nonzero $j$, and $abc=v^3+k^2j\ne0$ has $O_{\epsilon,W}(B^\epsilon)$ signed factorizations. Summing over $O_W(B)$ values of $v$ and all $k>R$ gives $O_{\epsilon,W}(B^{4+\epsilon}/R)$.

For $k\le R$, put $d=km$, with $(k,m)=1$. The local factor at $k$ is periodic modulo $k^2$. It is supported on at most $k^6$ residue classes of the four coordinates. For unit $v,a,b$ modulo $k^2$, the equation determines $c\bmod k^2$. Each weight is $O_\epsilon(k^\epsilon)$. In one class the four-coordinate box has scale $T=B/k^2$. When $m>1$, multiplication by $k^2$ is invertible modulo $m$ and $\Delta_m$ is homogeneous of degree zero under common unit scaling. Translating the summation variables therefore reduces this class to the preceding $S_m(T)$ bound. Indeed $m\le D_0/k\le T^2$ follows from $k^3\le B^\eta$. Summing the class bounds over $m$ and $k$ gives
$$
\ll B^\epsilon \sum_{k\le R} k^6(D_0/k)(B/k^2)^2
\ll B^{2+\epsilon}D_0 R^2 .
$$
For $m=1$, $k=d>1$. The complete weight modulo $k^2$ has mean zero. Every unit solution modulo $p\mid k$ has $p^3$ lifts satisfying $p^2\mid M$, with the same weight. Thus Poisson summation at period $k^2\le B^{2/3}$ makes this contribution negligible, by choosing a sufficiently large decay exponent. Removing the temporary contributions from $M=0$ costs $O_\epsilon(B^{1+\epsilon}D_0^{1+\epsilon})$. For each nonzero $v$ the equation $abc=v^3$ has $O_\epsilon(B^\epsilon)$ solutions, and the number and weight of divisors $k\mid d$ cost $O_\epsilon(d^\epsilon)$. A zero coordinate contributes nothing for $d>1$. The choices of $D_0$ and $R$ give the claimed saving.

## The full multiplicity from a growing set of primes

One can include **every** good prime up to $Y$, with every product of those primes, in the primary average. Fix $A>0$ and take
$$
Y=B^{1/((A+100)\log\log B)}
$$
for sufficiently large $B$. For $x=(v,a,b,c)$ and $M=abc-v^3\ne0$, write $\mathcal G_Y(x)$ for the primes $3<p\le Y$ such that $p\parallel M$ and $p\nmid vabc$. Then
$$
\sum_{\substack{x\in\mathbb Z^4\\M(x)\ne0}} W(x/B)
     \prod_{p\in\mathcal G_Y(x)}\rho_p(b/a)
=B^4\int_{\mathbb R^4}W(z)\,dz+
 O_{A,W}\!\left(\frac{B^4}{(\log B)^A}\right).
$$
The integral is the main term for weight one. The product here is the actual local direction multiplicity for this set of primes. The cutoff eventually exceeds every fixed power of $\log B$.

Expand each local factor as $1+f_p(a,b)$. The sum over products $d\le D_0=B^{3/2}$ follows from the exactly-once theorem with $\eta=1/2$ and coefficients $\mathbf1_{P^+(d)\le Y}$, where $P^+(d)$ is the largest prime factor. Its error is $O_{\epsilon,W}(B^{4-1/6+\epsilon})$. In the $d=1$ term, removing $M=0$ costs $O_\epsilon(B^{2+\epsilon})$. For $v\ne0$ this follows by factoring $v^3$. For $v=0$ one spatial coordinate must also vanish.

For the remaining products put
$$
T(m)=\sum_{\substack{d\mid m,\ d>D_0,\ d\ {\rm squarefree}\\ P^+(d)\le Y}}2^{\omega(d)} .
$$
Assume $3\le Y\le B$ and set $\sigma=1/\log Y$. Let $L=C_W B^3$, with the constant large enough for all determinant and spatial products in the box. Fix $v$. A nonzero $abc=v^3+M$ has at most $4\tau_3(|v^3+M|)$ ordered signed factorizations, where $\tau_3$ counts positive ordered triples. Absolute values of all the terms with $d>D_0$ are therefore bounded by a constant times
$$
\sum_{|v|\ll_W B}
\sum_{\substack{0<|M|\le L\\0<|v^3+M|\le L}}
\tau_3(|v^3+M|)\,T(|M|).
$$
The first factor has second moment $\ll L(1+\log L)^8$, uniformly after the shift by $v^3$. Indeed $\tau_3(n)^2\le\tau_9(n)$. At each prime, two factorizations specify row and column sums of a nonnegative $3\times3$ integer matrix with the same total. Such a matrix exists by successively allocating the smaller first remaining row or column sum. Its margins recover the pair. The nine-fold divisor bound then follows by summing eight harmonic sums.

For the second factor, insert $(d/D_0)^\sigma$ as an upper bound for one on every retained divisor. On expanding the square count multiples of the least common multiple of the two divisors. This gives
$$
\sum_{m\le L}T(m)^2\le L D_0^{-2\sigma}
 \prod_{p\le Y}\left(1+\frac{4p^\sigma+4p^{2\sigma}}p\right).
$$
Here $p^\sigma\le e$. The elementary bound $\sum_{p\le Y}1/p\le e\log\zeta(1+1/\log Y)\le e\log(1+\log Y)$ follows from the Euler product and the integral bound for the zeta series. Cauchy–Schwarz in $M$ therefore bounds the whole tail by
$$
\ll_W B^4(1+\log B)^{60}
  \exp\!\left(-\frac{3\log B}{2\log Y}\right).
$$
The exponent 60 exceeds $4+2e^2+2e^3$. Substituting the stated $Y$ proves the result. This tail estimate concerns the four primary coordinates. In the seven-coordinate count each direction also carries a lattice-point count, whose variation for $d>B^{2-\eta}$ still matters.

## Including the three auxiliary integers

The same saving holds for a smoothed count of **seven actual integer coordinates** subject to the selected good-prime equations. Take $N=B^2$ and a fixed $V\in C_c^\infty(\mathbb R^4\times\mathbb R^3)$. For a primary tuple $x=(v,a,b,c)$ and an auxiliary triple $n=(n_2,n_3,n_4)$, let $I_p(x,n)$ be the indicator that $p\nmid n_2$ and all three equations $q_j n_k n_\ell=v n_j^2$ hold modulo $p$. Set
$$
\Gamma_p(x,n)=\mathbf1_{vabc\ne0\bmod p,\ p\parallel M}
\left(\frac{p^3}{p-1} I_p(x,n)-1\right),\qquad
\Gamma_d=\prod_{p\mid d}\Gamma_p .
$$
For $M=0$ set the good-prime indicator to zero. Then
$$
\sum_{\substack{1<d\le B^{2-\eta}\\d\ {\rm squarefree},\ (d,6)=1}}
\left|N^{-3}\!\sum_{x\in\mathbb Z^4,\ n\in\mathbb Z^3}
 V(x/B,n/N)\Gamma_d(x,n)\right|
 \ll_{\eta,\epsilon,V}B^{4-\eta/3+\epsilon}.
$$
This allows a smooth weight coupling all seven coordinates. It measures the product of the centered local congruence counts.

To see the normalization, a good prime gives exactly $(p-1)\rho(b/a)$ congruence classes of triples modulo $p$: choose a direction and any nonzero $n_2$. Thus the **mean** of $\Gamma_p$ over $n\bmod p$ is the local factor $\Delta_p^{(1)}$. Its mean absolute value is at most $\rho(b/a)+1\le4$. The Chinese remainder theorem gives mean $\Delta_d^{(1)}(x)$ and mean absolute value at most $4^{\omega(d)}$ on the supporting primary tuples.

Fix a primary tuple and write $U(y)=V(x/B,y)$. Poisson summation on the triples in each residue class gives
$$
N^{-3}\sum_n U(n/N)\Gamma_d(x,n)
=\Delta_d^{(1)}(x)\int_{\mathbb R^3}U(y)\,dy
+O_{A,V}\big(4^{\omega(d)}(d/N)^A\big)
$$
on that support, uniformly in $x$. Else both sides vanish. The bound follows by estimating every nonzero Fourier coefficient by the mean absolute value and using rapid decay of the transform of $U$. For $d\le B^{2-\eta}$ we have $d/N\le B^{-\eta}$. At fixed $M\ne0$ every supporting $d$ divides $M$, so their total divisor weight is $O_{\epsilon,V}(B^\epsilon)$. Summation over $O_V(B^4)$ primary tuples makes the total error $O_{A,\epsilon,V}(B^{4+\epsilon-A\eta})$. Apply the preceding estimate to $W(z)=\int V(z,y)\,dy$ to finish.

For example, $x=(1,1,1,92)$ has $M=91$. At 7 and 13 each ratio has three cube roots. Exactly $6\cdot12\cdot3^2=648$ auxiliary classes modulo $91$ obey both sets of equations. At $x=(1,1,79,53)$ the same primes divide $M$ exactly once. The ratio at 7 has no cube root, so the count is zero. The check enumerates every auxiliary triple in both examples. The full determinant can exceed the auxiliary side length $N$. This argument leaves that range and the remaining field conditions open.

For a fixed primary tuple, expanding the normalized local conditions gives the exact identity
$$
\prod_{p\in\mathcal G}\frac{p^3}{p-1}I_p
=1+\sum_{1<d\mid\prod_{p\in\mathcal G}p}\Gamma_d ,
$$
for any set $\mathcal G$ of good primes greater than three. Consequently, if $\prod_{p\in\mathcal G}p\le B^{2-\eta}$ for every tuple because $\mathcal G$ consists of all good primes in a fixed prime set with that product bound, the full smoothed seven-coordinate average has main term $B^4\int V$ after division by $N^3$. For the unrestricted good-prime set, the unknown remainder is the signed sum of the terms with $d>B^{2-\eta}$.

## Checks and remaining work

Run `python -I -B check-cubic-residue-fourier.py` from this folder. The program uses integer hyperplane counts for every projective frequency and the origin at $p=5,7,13,19,31,37,43$ (174,427 cases). Direct composite-ring sums test 36 frequencies at each of $91$ and $133$. At modulus $49$, it exhausts all 444,528 unit classes where 7 divides $M$ exactly once and all 74,088 where $49\mid M$. Both centered sums are zero. A separate finite example uses all positive primary coordinates from 1 through 12 and the primes 7, 13, 19 and 31. Over 20,676 nonzero determinants counted with tuple multiplicity, the full multiplicity sum is 21,352. The part through $d\le 12^{3/2}$, including $d=1$, is 20,904 and the remaining signed sum is 448. Two further checks enumerate all 753,571 auxiliary triples modulo 91 for each primary tuple shown above. Lean checks the local-direction equivalence, an explicit bijection with the roots, two polynomial identities and 400 projective frequency classes and the origin modulo 7. The field equivalence and the bijection use only the three standard Lean axioms. Each of the other three proofs uses only `propext`. The full averaging estimate has a written proof and has not been formalized. [Reproducible integer checker](check-cubic-residue-fourier.py) · [Exact outputs](CubicResidueFourierCheck.json) · [Lean source](CubicResidueFourier.lean)

For $|M|\asymp B^3$, the untreated squarefree divisors $d>B^{2-\eta}$ have complementary divisor $|M|/d\ll B^{1+\eta}$. On the unit locus, $\Delta_d$ is the sum of the products of the two nontrivial cubic characters at each $p\mid d$ for $p\equiv1\bmod3$, evaluated at $b/a$. The remaining cancellation must handle the varying conductor $d$, the actual auxiliary lattice, and the nonlinear constraints together. A box average alone does not give the plane coefficient or the full Sylow distribution.

Pagano, Cogentic and the Google DeepMind Superhuman Reasoning team supplied the two external moment results and their parametrization. The authors also describe the use of Aletheia 2. Their pinned public directory contains the two manuscripts and a README announcing forthcoming Lean code. The finite Fourier computation and the estimates in this note are Syxtek's work with Codex. Other contributors to the registered problem include perturbedmuffin and xor2k. [Authors' source and attribution](https://github.com/google-deepmind/superhuman/tree/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra) · [Site activity and reductions](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
