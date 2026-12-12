# Keeping one quadratic equation at each of four primes

I next [kept one quadratic equation at just one prime](OneConic.md#the-statement) and estimated the average over its unit slopes.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I get cancellation for a smaller family of replacement lines in the second moment problem at 3.** At each of four primes I keep one of the quadratic equations of the prescribed direction. The other primes keep their prescribed directions. On each retained conic I can restrict the slope to a progression of length $\lceil p^{249/250}\rceil$ containing the required slope. The estimate is uniform in these progressions. I also get a [single parameter $j$ for all four primes](#one-integer-for-the-two-missing-equations). The two remaining equations have normalized errors $1-j$ and $1-1/j$. I bound each Fourier coefficient of the centered count in this parameter.

The [earlier comparison](OneDirection.md) used all $p^2+p+1$ lines at a single prime. This one changes four primes together. It controls a mean over roughly $t^{249/250}$ choices for a product $t$ of those primes. It leaves a [specific signed comparison](#the-remaining-comparison) with **one** choice. It does not evaluate that choice, prove the second moment 6, or settle the [full Cohen–Lenstra problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

This is a written argument for independent review. It uses the earlier reductions based on [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). [Ten Lean results](ConicDirections.lean) cover algebra and a parity argument. [Exact finite tests](#checks-and-an-example) include a family on which cancellation fails if the repeated-root test is dropped.

## The count and the claim

Keep all the primary cuts, marks and smooth weights in [the smooth sum (5)](HesseFrequencies.md#a-smooth-version-of-the-plane-count). In particular use $B=X^{1/4}$, $N=B^2$, $q=(v,a,b,c)$,
$$
m=abc-v^3=sr,\qquad r\asymp B^3,\quad v>0,\quad abc\ne0.
$$
The parameters $L,u,\delta,H,\psi$ are fixed first. The integer $s$ is bounded and nonzero. The squarefree positive $r$ is coprime to $6sv$ and has primes above $H$. For every $p\mid r$ choose one line spanned by $(1,l,k)$ with
$$
a l^3=b,\qquad a k^3=c,\qquad a l k=v\quad\bmod p .
$$
Call these lines actual. There are $\rho(q)\le3^{\omega(r)}=B^{o(1)}$ patterns of choices. Omit tuples with no pattern. Here $\omega(r)$ counts prime factors.

For a pattern on $d\mid r$ let $\Lambda_d$ consist of integer vectors reducing into those lines, including zero at any prime. Let $\Gamma_d=d\Lambda_d^*$, with star denoting the dual lattice. The latter consists of the integer vectors perpendicular to these lines modulo the respective primes. These lattices have indices $d^2$ and $d$. With $P_q$ the mark of period $K$ coprime to $r$, let
$$
F_q(n)=f_{q/B}(n/N)P_q(n),\qquad
M_q=\frac{N^3}{r^2}\overline P_q\int_{\mathbb R^3}f_{q/B}(z)\,dz
$$
where $\overline P_q$ is the mean over all residues. The weight is nonnegative, of bounded size, supported in $\|n\|\ll N$, and $F_q(0)=0$. We use the maximum norm for boxes and Euclidean length for areas and projections.

Choose four distinct primes of $r$ congruent to 2 modulo 3 by [the selection below](#finding-four-primes). Write $t$ for their product and $d=r/t$. Each has a unique actual line by [the inverse of cubing](OneDirection.md#the-local-experiment). Fix an actual pattern on $d$. For any lines $\mathcal U=(U_p)_{p\mid t}$ at these four primes put
$$
A(\mathcal U)=\sum_{n\in\Lambda_d} F_q(n)\prod_{p\mid t}\mathbf 1_{n\bmod p\in U_p},
\qquad Z_t=\sum_{n\in t\Lambda_d}F_q(n).
$$
Use $\mathcal U^*$ for the actual choices. A nonzero vector modulo any of these primes spans the actual line precisely when it satisfies
$$
a n_2 n_3=v n_1^2,\qquad b n_1 n_3=v n_2^2,\qquad c n_1 n_2=v n_3^2 .
\tag{1}
$$
Indeed these equations force all three entries to be units. Two rows give the cubic relation, for example
$$
v(a n_2^3-b n_1^3)=b n_1(a n_2 n_3-v n_1^2)-a n_2(b n_1 n_3-v n_2^2).
$$
Use the other pair for the second cube. The converse follows by substitution.

At each $p\mid t$ [choose one row](#choosing-the-row) of (1). In cyclic order it reads $n_2 n_3=h n_1^2$, where $h=v/a$ with the coefficients cycled too. Its lines with unit coordinates are spanned by $(1,l,h/l)$. Choose any arithmetic progression $I_p$ of nonzero step modulo $p$, avoiding zero and containing the actual slope $l_p^*$ in these coordinates. Write
$$
p^{249/250}\le H_p=|I_p|\le p-1 .
$$
For example take the multiples of $l_p^*$ by $1,\ldots,\lceil p^{249/250}\rceil$ for large $p$. Choose $l$ uniformly in $I_p$ and independently across these four primes. I get, for every retained good tuple and pattern,
$$
\boxed{\displaystyle \mathbb E A(\mathcal U)=M_q+Z_t+O(t^{-1/1000}).}
\tag{2}
$$
The constants may depend on the fixed parameters and the prime ranges. The term $Z_t$ accounts for points on every line at all four primes. Its total is negligible by a conductor estimate below. No assumption on independence of the primary entries or of the actual lines is needed.

## Finding four primes

Fix $0<\gamma\le1/400$, $\lambda=27/25$, and an integer $J\ge1$. Put $\beta=\gamma\lambda^{-J}$. For each $j=0,\ldots,J-1$ use the interval
$$
\left(B^{\gamma\lambda^{-j-1}}, B^{\gamma\lambda^{-j}}\right].
$$
Use only primes congruent to 2 modulo 3. Take the first interval containing four or more distinct such factors of $r$ and take its four smallest such factors. Then
$$
B^{4\beta}<t\le B^{4\gamma}\le B^{1/100},\qquad
t^{1/5}<p\le t^{27/100}\quad(p\mid t).
\tag{3}
$$
Indeed the four logarithms have ratio of largest to smallest at most $\lambda$. Thus each is between $1/(4\lambda)$ and $\lambda/4$ times their sum.

The omitted tuples have vanishing normalized $\rho$-mass as $B\to\infty$ then $J\to\infty$. To see this use [the initial-product sieve (7)–(8)](HeckeDirections.md#an-upper-bound-with-fixed-directions) with $\alpha=1/2$. Let $a_0$ be the longest initial product of primes of $r$ in increasing order up to $B^\alpha$, $p_*$ the next prime and $k=\lfloor\log B/\log p_*\rfloor$. By (7), $k\ge k_0$ costs $O(e^{-k_0})$ after division by $B^4$. For $k<k_0$, (8) and [the pattern count](HeckeDirections.md#summing-the-products) bound the omitted normalized mass by
$$
\frac{C_{k_0}}{\log B}\sum_{a_0}\frac1{\varphi(a_0)} .
$$
Here $a_0$ is squarefree and itself lacks four eligible factors in every interval. Indeed directions at $a_0$ contribute at most $\prod_{p\mid a_0}(p^2+p+1)$ choices and those beyond $a_0$ at most $3^{4(k+1)}$.

Subdivide each interval into four pieces with ratio $\lambda^{1/4}$ between successive exponents. The omitted products miss at least one piece per interval. Enlarge the sum to all squarefree products of primes up to $B$ with that property. The unrestricted Euler product is $\prod_{p\le B}(1+1/(p-1))\ll\log B$. After normalization this **upper bound** selects primes independently with probability $1/p$. By [the progression formula (1) of Languasco and Zaccagnini](https://arxiv.org/html/0906.2132#S1), the reciprocal sum of eligible primes in each piece tends to $(\log\lambda)/8$. For $B$ large at fixed $J$, each piece has hit probability at least $1-\exp(-(\log\lambda)/16)$. Thus the cost is at most $C'_{k_0}(1-c_0)^J$ where $c_0>0$ is the fourth power of this lower bound. Take $J\to\infty$ and then $k_0\to\infty$. This argument only uses independence under the enlarged Euler product.

## Short vectors to exclude

Fix $\chi=1/10000$. For a retained tuple require, for every actual pattern and every $d'=d$ or $d'=dp$ with $p\mid t$,
$$
\lambda_1(\Gamma_{d'})>B T^{-1/2-\chi},\qquad T=r/d'.
\tag{4}
$$
Here $\lambda_1$ is the least nonzero norm. Call such tuples good. The exceptions cost $O(B^{4-c_1})$ including pattern multiplicities for some $c_1>0$ at fixed $J$.

The [one-prime argument (5)](OneDirection.md#removing-one-prime-leaves-a-lattice-with-no-very-short-frequency) works for these composite $T$. For clarity, any violation gives a short nonzero $w=(x,y,z)$ with
$$
d'\mid G(w)=a x^3+b y^3+c z^3-3vxyz
$$
by [the factorization on each plane](HesseFrequencies.md#count-perpendicular-lines-without-searching-for-roots). [The estimate for exact zeros](HesseFrequencies.md#an-estimate-for-exact-zeros) gives $O(B^{4-1/25})$ for $G=0$ before divisor losses. Otherwise put $j'=G/d'$ and $t'=sT$. Then $j'm=t'G$. Cover $[3\beta,4\gamma]$ by finitely many intervals $[b_0,b_0+e]$ with $b_0\ge3\beta$ and $0<e\le\beta\chi/2$. When $\log_B T$ lies in such an interval take
$$
U_0=B^{1-(1/2+\chi)b_0},\qquad \nu=(1/2-\chi)b_0+e .
$$
Then $0<\nu\le1/100$, $\|w\|\le U_0$, $|t'|\ll B^{1+\nu}/U_0$ and $|j'|\ll BU_0^3 B^{b_0+e-3}=U_0^2B^{\nu-1}$. [The auxiliary count (2)](CubicDescent.md#the-auxiliary-count) costs $B^{2+2\nu+o(1)}U_0^2=B^{4-4\chi b_0+2e+o(1)}$. Pattern and divisor factors are $B^{o(1)}$. This proves the assertion.

## Choosing the row

Fix a good tuple and an actual pattern at $d$. Write $\Gamma=\Gamma_d$. Choose a shortest nonzero Euclidean vector $U$ in $\Gamma$. It is primitive in this lattice, so it starts a basis. Project to $U^\perp$, choose a shortest nonzero vector of the projected lattice and lift it to $V$ with component along $U$ of length at most $|U|/2$. Primitivity in the projection ensures $U,V$ still extend to an integer basis of $\Gamma$. The projected determinant is $d/|U|$. Packing disjoint balls of radius half the shortest length modulo each lattice, and using (4), gives
$$
|U|\ll B t^{-1/3},\qquad
|V|\ll |U|+(d/|U|)^{1/2}\ll B t^{-1/4+\chi/2}.
\tag{5}
$$
The normal $n_0=U\times V$ belongs to $d\Gamma^*=\Lambda_d$ by the determinant pairing. It is nonzero modulo every $p\mid t$ since a basis of $\Gamma$ has determinant $\pm d$, prime to $t$.

* If $|n_0|\ge B^2 t^{-9/10}$, complete the basis by $W$. Reduce its projection in the span of $U,V$ using that pair. Its perpendicular height is $d/|n_0|$, so $|W|\ll B t^{-1/10}$. Use any row at each prime.
* If $|n_0|<B^2 t^{-9/10}$, the normal cannot be on the actual line at **any** $p\mid t$. Otherwise $n_0/(dp)$ is in $\Gamma_{dp}^*$. The rank-two lattice $\Gamma_{dp}\cap n_0^\perp$ then has area at most $|n_0|$. Indeed divide that dual vector by its content in a dual basis, giving a primitive integral functional. The kernel area is the determinant $dp$ times the length of the primitive functional, by adjoining a vector pairing to one. On the other hand disjoint disks and (4) bound its area below by a constant times $B^2(t/p)^{-1-2\chi}\ge B^2 t^{-0.801}$. This contradicts the small area for large $B$. Choose a row failed by $n_0$ at each prime. One exists by (1).

Here is how this choice avoids a repeated root. In the selected cyclic coordinates modulo $p$ put
$$
Q(w)=x^2-4hyz,\quad b(U,w)=u_1x-2h(u_2z+u_3y),\quad
\Delta_U(w)=b(U,w)^2-Q(U)Q(w).
$$
For $n=U\times w$ [the tangent identity](ConicDirections.lean) gives
$$
\Delta_U(w)=4h(hn_1^2-n_2n_3).
\tag{6}
$$
Thus for each $p$ there exists $V_p\in\Gamma$ with $|V_p|\ll Bt^{-1/10}$ and $\Delta_U(V_p)\ne0\bmod p$. In the small-area case take $V$. In the other case $U,V,W$ are a basis modulo $p$. The quadratic form $\Delta_U$ is nonzero. Indeed $Q$ has rank three, and the linear form $b(U,\cdot)$ is nonzero. If $Q(U)=0$ its square is nonzero. Otherwise the rank-three form cannot equal a square of rank one. Also $\Delta_U(w+\tau U)=\Delta_U(w)$ by expansion. So one of $V,W,V+W$ works, by evaluating the binary quadratic in the last two coordinates.

Put
$$
R=B t^\chi,\qquad L_*=t^{1+4\chi},\qquad D=\lfloor t^{1/20}\rfloor .
$$
In any box $\|w\|\le C R$ of fixed multiple radius we have
$$
\#\{w\in\Gamma\}\ll_C L_*,\qquad
\#\{w\in\Gamma:\Delta_U(w)=0\bmod p\}\ll_C L_* t^{-1/20}.
\tag{7}
$$
For the first use [the volume and packing bound (13)](OneDirection.md#counting-pairs-with-the-same-projective-frequency). At radius $R'$ the nonzero count is
$$
\ll (R')^3/d+\big(R'/(B t^{-1/2-\chi})\big)^2.
\tag{8}
$$
For the second send each exceptional $w$ to the $D$ vectors $w+jV_p$, $1\le j\le D$. These lie in a fixed enlarged box. At a given image $w'$ there are at most two predecessors, since $\Delta_U(w'-jV_p)$ is a quadratic in $j$ with nonzero leading term and $D<p$. This proves (7).

## Fourier expansion with the origins included

Write
$$
c(w)=\frac{N^3}{r^2}\widehat f_{q/B}\left(\frac{Nw}{Kr}\right)\mathcal P_{q,r}(w)
$$
with [the mark transform of (7)](HesseFrequencies.md#frequency-formula-including-the-markings). It is periodic in $w$ modulo $K$ in the mark factor only. The remaining smooth factor is bounded with first derivatives $\ll1/B$. For $p\mid t$ let $G_p(w)$ be the probability that the chosen line is perpendicular to $w$ modulo $p$. In the cyclic coordinates
$$
G_p(w)=\frac1{H_p}\#\{l\in I_p:\ y l^2+x l+h z=0\bmod p\}.
$$
In particular $G_p(0)=1$. Poisson summation gives the three identities
$$
\mathbb E A=\sum_{w\in\Gamma}c(w)\prod_{p\mid t}G_p(w),\qquad
c(0)=M_q,\qquad
\frac1t\sum_{w\in\Gamma}c(w)=Z_t .
\tag{9}
$$
For the last, $t\Lambda_d$ has index $t^3d^2=tr^2$, dual $\Gamma/r$, and contains $r\mathbb Z^3$, so it has the same mark transform. In all three identities we may smoothly truncate $c$ at radius $2R$, without change through $R$, with error $O_A(B^{-A})$ for each fixed $A$. Use a smooth box cutoff dilated by $R$. Rapid decay at scale $B$ and $t>B^{4\beta}$ suffice even summing over all integer vectors. The derivative bound persists.

Set $\eta=1/250$ and
$$
F_p(w)=
\begin{cases}
pG_p(w)-1 & w\ne0\bmod p,\\
0 & w=0\bmod p.
\end{cases}
$$
Then $|F_p|\le 3p^\eta$ by the quadratic root bound. This centering deliberately changes the multiplier at zero residues. For nonzero $w$ with $e=\gcd(w_1,w_2,w_3,t)>1$ write $w=e w'$, so $w'\in\Gamma$ as $(d,e)=1$. By (8) at radius $2R/e$ their number for fixed $e$ is $\ll L_*/e^2$. The original product is $\ll (e/t)t^\eta$ and the substitute $t^{-1}\prod_{p\mid t}(1+F_p(w))$ is $\ll t^{-1+\eta}$. The total error from these $w$ is $\ll t^{4\chi+\eta-1/5}$ by (3). At the integer vector $w=0$ add $M_q-M_q/t$ to correct the substitution.

The empty product in the resulting expansion gives $Z_t$ by (9). To prove (2) it remains to show for every nonempty subset $S$ of primes of $t$,
$$
\left|\frac1t\sum_{w\in\Gamma}c(w)\prod_{p\in S} F_p(w)\right|
\ll t^{-1/1000}.
\tag{10}
$$

## Complete sums at the last prime

Write $g_p=F_p/(3p^\eta)$, so $|g_p|\le1$. Fix $P\mid t$ and $w$ with $\Delta_U(w)\ne0\bmod P$. For $1\le m_0\le8$ distinct residues $c_1,\ldots,c_{m_0}\bmod P$ I claim
$$
\left|\frac1P\sum_{T\bmod P}\prod_{i=1}^{m_0}
g_P\big(w+K(T+c_i)U\big)\right|
\ll P^{-1/2}\log^8(2P).
\tag{11}
$$
All coordinates in the proof of (11) refer to the selected row at $P$.

### Independence of the square roots

The polynomial
$$
D_0(T)=Q(w+KTU)=K^2 Q(U)T^2+2K b(U,w)T+Q(w)
$$
has degree one or two and only simple roots because $K$ is a unit and $\Delta_U(w)\ne0$. The translates $D_i(T)=D_0(T+c_i)$ are independent modulo squares over $\overline{\mathbb F}_P(T)$. Indeed a nonempty product must have a root of odd multiplicity. In the linear case its roots are distinct. In the quadratic case let $\alpha,\alpha'$ be the two roots and $E$ the nonempty set of offsets used. Even multiplicity everywhere would give $\alpha-E=\alpha'-E$. This would make $E$ stable under translation by $\alpha'-\alpha\ne0$, impossible because this translation has order $P>|E|$. The [Lean parity argument](ConicDirections.lean) formalizes propagation along an orbit.

Consider the polynomial in $l$
$$
R_T(l)=(y+KT u_2)l^2+(x+KT u_1)l+h(z+KT u_3).
$$
It is never identically zero for any $T$ even over the algebraic closure, since $w,U$ are linearly independent modulo $P$ by the nonzero test. Its leading coefficient is nonzero as a polynomial in $T$, since otherwise $D_0$ would be a square. Its discriminant is $D_0$.

### Progression weights on the curve

Use $W(l)=(P/H_P)\mathbf 1_{l\in I_P}$ on the field, so that
$$
F_P(w+KTU)=\sum_{l:\,R_T(l)=0} W(l)-1 .
$$
The coefficient of frequency zero in its **weight** $W$ is one. For the expansion $W(l)=\sum_{a\bmod P}\widehat W(a)\exp(2\pi i al/P)$ we have
$$
\sum_a|\widehat W(a)|\ll (P/H_P)\log(2P)\le P^\eta O(\log(2P)).
$$
Indeed after permuting frequencies by the nonzero step, bound the geometric sum divided by $H_P$ by $\min(1,P/(2H_P|a|))$ for nonzero least absolute representatives.

Expand the unnormalized product of the $m_0$ factors $F_P$. For the subset $I$ in which the root sums are taken, the term with all Fourier frequencies zero counts tuples of roots of $R_{T+c_i}(l_i)$ for $i\in I$. There are $P+O(\sqrt P)$ such tuples including $T$. Outside at most $m_0$ exceptional leading coefficients at individual $T$, each root count is $1+\chi_P(D_i(T))$ where $\chi_P$ is the quadratic character extended by zero. Expand and use [the Weil estimate as in Heath-Brown and Pierce, Lemma 3.1](https://arxiv.org/pdf/1404.1677#page=12) for each nonempty product by the preceding odd-root property. The excluded fibers each have at most $2^{m_0}$ points. For $I$ empty the count is exactly $P$. The main terms cancel by $\sum_I(-1)^{m_0-|I|}=0$.

If any Fourier frequency $a_i$ is nonzero, use the affine curve in $1+|I|$ variables
$$
R_{T+c_i}(l_i)=0\quad (i\in I),\qquad
\text{phase }\ \sum_{i\in I} a_i l_i .
$$
Over $\overline{\mathbb F}_P(T)$ the generic coordinate algebra is the field obtained by adjoining the independent square roots of the $D_i$. To see this, adjoin the roots in turn. In a tower with all earlier independent sign changes, a nonzero square root of a base-field element would be an eigenvector for every sign change. The products of earlier roots form a basis with distinct signs, so such a vector is a base-field multiple of one product. Independence excludes this for the next $D_i$. This proves the field assertion and the independent sign changes by induction.

There is therefore just one geometric component dominating the $T$-line. Every fiber is finite and there are no isolated components, since $|I|$ equations in $1+|I|$ variables give component dimension at least one. The phase is nonconstant on the component. Changing only the sign at an index with $a_i\ne0$ swaps two distinct generic roots and changes the phase. Apply [Bombieri's bound in the affine form of Dvir, Gabizon and Wigderson, Theorem A.37](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/DGW07/DGW09.pdf#page=44). The phase has degree one, the product of equation degrees is at most $3^8<P$ for large $B$, and the sum over the field is $O(\sqrt P)$.

Sum these errors with the Fourier absolute sums, divide by $P(3P^\eta)^{m_0}$ and obtain (11). The restriction to progressions enters through this Fourier bound.

## Removing the other prime factors

Fix $P\in S$. Write the other primes of $S$ as $p_1,\ldots,p_k$, so $0\le k\le3$. Start with the absolute sum in (10) using $g_p$ in place of $F_p$ and normalizing by $L_*$ in place of $t$. Denote this quantity by $a_0$. I apply Cauchy–Schwarz $k$ times. All factors are bounded by one apart from the smooth weight, which is uniformly bounded. Only a fixed number of factors occur.

At step $i+1$ the summand has a product of translated weights and, for each remaining prime, a product of the $g_p$ at offsets
$$
w+K c U\quad(c\in E_i),\qquad E_0=\{0\}.
$$
Conjugates are allowed. The $g_p$ are real. The offsets in $E_i$ are distinct modulo $P$ and $|E_i|=2^i$. Choose a set $\mathcal J$ of $D$ distinct integers in $[1,100D]$ such that
$$
(j-j')p_{i+1}\notin E_i-E_i\bmod P\quad(j\ne j'\in\mathcal J).
$$
This is possible greedily for large $B$. Before a step $|E_i|\le4$, each earlier choice forbids at most 16 integers as $100D<P$, and $p_{i+1}$ is a unit modulo $P$. The choice may depend on earlier differences.

Average the whole sum over translations $w\mapsto w+Kjp_{i+1}U$ for $j\in\mathcal J$. These preserve $\Gamma$ and the factor for $p_{i+1}$. Each displacement has size at most a constant times
$$
B t^{1/20+27/100-1/3}=B t^{-1/75}
$$
by (3) and (5). Thus all supports fit into a box of fixed multiple radius $R$, with $O(L_*)$ points by (7). Write the invariant product for this prime as $g(w)$ and the rest as $H(w)$. Then
$$
\left|\frac1{L_*}\sum_w g(w)\frac1D\sum_{j\in\mathcal J}H(w+Kjp_{i+1}U)\right|^2
\ll \frac1{L_*}\sum_w \left|\frac1D\sum_{j\in\mathcal J}H(w+Kjp_{i+1}U)\right|^2 .
$$
In the expansion the diagonal costs $O(1/D)$. In each remaining term translate back by the second shift. The new offsets are the disjoint union modulo $P$ of $E_i$ and $E_i+(j-j')p_{i+1}$. This proves at each stage
$$
a_i^2\ll 1/D+\sup a_{i+1}
$$
for the resulting normalized absolute sums, with supremum over these off-diagonal choices.

At the last stage only $P$ remains, with $2^k\le8$ translates. Average the sum over $w\mapsto w+KnU$ for $0\le n<P$. We may freeze the product of smooth weights at its values before this translation. Its periodic factors are unchanged. The error after normalization is $\ll P|U|/B\ll t^{27/100-1/3}$ by (5), the derivative bound and (7). Exceptional $w$ with $\Delta_U(w)=0$ cost $O(t^{-1/20})$ by (7). On all others (11) applies with the final offsets. Since $P>t^{1/5}$ we get
$$
a_k\ll t^{-1/20}+P^{-1/2}\log^8(2P)\ll t^{-1/20},\qquad
a_0\ll t^{-1/160}.
$$
Finally the loss converting back to (10) is at most $3^4t^\eta L_*/t$. The resulting exponent is
$$
4\chi+\eta-1/160=-37/20000<-1/1000.
$$
This proves (10), hence (2). The four primes let a shift by one prime times the short vector stay small at the real place. The cap of three Cauchy–Schwarz steps keeps a positive saving after the progression loss.

## The remaining comparison

For each good tuple with a selected group, sum over the actual patterns on $d$ and define
$$
E(B,J)=\frac1{B^4}\sum_{q}\sum_{\text{patterns at }d}
\big(A(\mathcal U^*)-\mathbb E A(\mathcal U)\big).
\tag{12}
$$
Using the earlier written reductions, the predicted second moment 6 at 3 is equivalent to the following for every smooth test $\psi$ there, with $\gamma$ fixed:
$$
\boxed{\displaystyle
\limsup_{L\to\infty}\limsup_{u\downarrow0}
\limsup_{\delta\downarrow0}\limsup_{H\to\infty}
\limsup_{J\to\infty}\limsup_{B\to\infty}|E(B,J)|=0 .}
\tag{13}
$$
In particular no shrinking exponent of $B$ is used while proving (2).

For this implication the error in (2) is negligible at fixed $J$ by (3) and the [bounded normalized pattern mass](OneDirection.md#how-often-an-eligible-prime-occurs). Every point contributing to $Z_t$ lies on the actual lines at the four primes. At each $p\mid t$ the coordinates of $n$ are divisible by $p$ and $p\parallel m$. The [integer discriminant formula](RankTwoReconstruction.md#the-integer-test) has numerator homogeneous of degree six in $n$ and denominator $m^4$. Thus its nonzero discriminant is divisible by $p^2$. As $p$ is odd, $t$ divides the conductor in the decomposition into a square times a fundamental discriminant. The [fixed-conductor bound and its sum](ConductorRays.md#sum-over-conductors) over conductors above $B^{4\beta}$ give total $O_L(B^{4-2\beta})$, with multiplicities. This controls $Z_t$ in (12).

The tuples omitted before (12) have negligible normalized $\rho$-mass in the stated limits. This suffices for their $M_q$ since it is bounded at fixed cutoffs. For their actual counts use [the bound (9) including the small-norm and conductor errors](OneDirection.md#one-prime-per-tuple). The normalized sum of those errors tends to zero in the outer limits. Thus (12) differs negligibly in the successive limits from $B^{-4}\sum_q(S_q-\rho(q)M_q)$ for the full actual count $S_q$. [Equations (6)–(8) and the smooth-test comparison](HesseFrequencies.md#the-remaining-signed-count) give both implications in (13).

### What the averaging does not give

In (12) one can telescope over the four primes in order. In each difference use progressions at earlier primes, the actual line versus its conic mean at the current prime, and actual lines at later primes. The first difference still tests a single prescribed direction with the other three fixed. In particular a bound for **each** difference would suffice. Cancellation between differences would also suffice.

For the prescribed line the local frequency factor is the indicator of one plane. Replacing a progression by a singleton in the present proof would let $pG_p-1$ have size $p-1$. The $t^{1/160}$ gain cannot pay for that loss, even at the smallest prime in (3). One needs additional cancellation over the primary tuples, or a different way of comparing the actual direction. The [arithmetic restrictions on the actual frequencies](FourProjections.md#what-can-be-removed) remain available. Even a proof of (13) would cover only this moment at 3.

## One integer for the two missing equations

There is a version where the four slopes move **together**. Use the coordinates of the chosen row separately at each prime. Let $j$ run over units modulo $t$. For each $p\mid t$ put
$$
j=\frac{a l^3}{b}=\left(\frac{l}{l_p^*}\right)^3\bmod p,\qquad k=h/l .
\tag{14}
$$
These equations determine the slope because cubing permutes the units. Write $A_j$ for the count at these choices. Thus $A_1=A(\mathcal U^*)$. On a nonzero point $(x,y,z)$ of this line the two unused equations in (1) have normalized errors
$$
\frac{b x z-v y^2}{b x z}=1-j,\qquad
\frac{c x y-v z^2}{c x y}=1-1/j\quad\bmod p .
\tag{15}
$$
Indeed $a y z=v x^2$ turns $v y^2/(b x z)$ into $a y^3/(b x^3)$. The two ratios of the subtracted terms to their denominators have product one by $abc=v^3$. See [row_defect and reciprocal_defects](ConicDirections.lean). A zero residue belongs to every choice, without forming a ratio.

Let $D(j)=A_j-M_q-Z_t$ for units, extended by zero to nonunits. Write $\mathrm e_t(x)=\exp(2\pi i x/t)$. For every residue $a_0\bmod t$, including zero, I get
$$
\boxed{\displaystyle
\left|\widehat D(a_0)\right|=
\left|\frac1t\sum_{j\bmod t}D(j)\mathrm e_t(-a_0j)\right|
\ll t^{-117/20000}.}
\tag{16}
$$
The same result holds for the linear parameter $j=l/l_p^*$ in place of (14). Only the cubic choice has (15).

### Proof of the uniform frequency bound

By the Chinese remainder theorem the phase factors with local frequencies $b_p=-a_0(t/p)^{-1}\bmod p$. Replace the probability weights at each prime by the complex weights $W_p(l)/p$ where
$$
W_p(l)=\mathbf 1_{l\ne0}\mathrm e_p\left(b_p(l/l_p^*)^3\right),
\qquad \mu_p=\frac1p\sum_l W_p(l).
$$
Their product sum is $\prod\mu_p=t^{-1}\sum_{j\text{ unit}}\mathrm e_t(-a_0j)$. Define $G_p$ as the weighted sum over the perpendicular lines. At a nonzero frequency vector modulo $p$ now set $F_p=pG_p-\mu_p$, which has size at most 3. Set $F_p=0$ on the zero vector. In (9) the zero frequency gives $(\prod\mu_p)M_q$. Substitute $t^{-1}\prod(\mu_p+F_p)$ with the same exceptional error $O(t^{4\chi-1/5})$ as before and correct the integer zero by $(1-1/t)(\prod\mu_p)M_q$. The empty product of centered terms gives $(\prod\mu_p)Z_t$. After subtracting the two means in (16) this leaves the nonempty terms, the exceptional error and $O(1/t)$.

Repeat the complete-sum argument for $g_P=F_P/3$, allowing the conjugate at any subset of the offsets. It suffices here to show an $O(P^{-1/2})$ bound in (11). At the last prime, $b_P=0$ gives $\mu_P=1-1/P$. Then the root count over the units differs from the full count at only $O(1)$ values of $T$ per offset. Indeed the constant coefficient of $R_T$ cannot vanish identically because its discriminant would be a square. The same Weil calculation and centering give the desired bound.

For $b_P\ne0$, cubing is bijective and $\mu_P=-1/P$. Terms with a constant factor in the product cost $O(1/P)$ in the average. In the remaining term allow the zero roots back, again at cost $O(1/P)$. On the same irreducible curve as before the phase is now
$$
\frac{b_P}{(l_P^*)^3}\sum_i \epsilon_i l_i^3,\qquad \epsilon_i\in\{1,-1\}.
$$
It is nonconstant. If the two generic roots at index $i$ had equal cubes, their ratio would be a cube root of unity in the algebraically closed constant field. The sign change swapping them fixes this ratio as a constant and also inverts it. Its order would divide both 2 and 3, forcing the two roots equal. This contradicts separability. Hence changing one sign changes the phase. The same affine bound applies as $3\cdot3^8<P$ eventually. For the linear version the sign change argument is immediate.

The translation argument respects conjugates and uses the same offsets. It saves $t^{-1/160}$ with normalization $L_*$. Converting back now costs only $O(t^{4\chi})$, so the bound is $O(t^{-117/20000})$. This proves (16).

### Consequences for the prescribed value

Take any progression $I$ of length $t^{249/250}\le H'\le t$ and step coprime to $t$ containing 1 modulo $t$. The number $H''$ of units in it is $H'(1+O(t^{-1/5}))$ by (3) and the four elementary divisibility counts. The sum of the absolute values of its unnormalized Fourier coefficients is $O(t\log(2t))$ by the geometric series bound. Thus (16) gives
$$
\left|\frac1{H''}\sum_{j\in I,\ (j,t)=1} A_j-M_q-Z_t\right|
\ll t^{-117/20000}\frac{t\log(2t)}{H''}
\ll t^{-1/1000}.
$$
In particular we may use all the integers coprime to $t$ in the interval $[1,\lceil t^{249/250}\rceil]$, discarding its nonunits. This single-parameter average can replace the expectation in (12).

Fourier inversion at 1 gives another precise target. From each sum $\sum_{a_0\bmod t}\widehat D(a_0)\mathrm e_t(a_0)$ we can drop any $\le t^{1/200}$ frequencies, including the lowest frequencies if desired. By (16) this costs $O(t^{-17/20000})$ per pattern. Sum the rest over the actual primary tuples and patterns, divide by $B^4$ and take the same limits as (13). Vanishing of that signed sum is again equivalent to the moment claim. A direct absolute sum of (16) over all $t$ frequencies would lose the saving.

## Checks and an example

Run **python -I -B check-conic-directions.py** in this directory. The [program](check-conic-directions.py) uses integers and exact fractions. [Recorded results](ConicDirectionsCheck.json) include the following.

* For all unit triples $a,b,v$ modulo 5, 11 and 17 with $c=v^3/(ab)$, the three rows select just the prescribed line. The projective spaces over these coefficient tests have 1,392,456 points in total. On ordered pairs of distinct projective directions at 5, 7 and 11 and all nonzero $h$, the common-root and cross-product tests agree in 179,184 simple and 19,248 tangent cases.
* For each of the linear, split quadratic and nonsplit quadratic models, 1,125,347 nonempty sets of at most eight distinct offsets give an odd root. The test covers all such sets modulo 11, 13, 17, 19 and 23. Using all $p$ offsets instead gives an even product for the split model. All 1,728 final difference choices in a three-step example have eight distinct offsets.
* The test compares 480 complete correlations with the expansion over subsets. For example take $h=1$, $K=1$, $I_P=\mathbb F_P^\times$ and $U=(0,1,-1)$. For $w=(-1,1,0)$ the equation is $l(l-1)+T(l^2-1)=0$. The unit root 1 occurs for all $T$. The root $-1$ never occurs, and every other unit occurs once. The mean of $F_P$ is $(P-2)/(P-1)$. With $w=(1,0,0)$ the equation is $l+T(l^2-1)=0$. Neither $1$ nor $-1$ occurs and the mean is $-2/(P-1)$. At $P=107$ these are $105/106$ and $-1/53$. The first pencil has a repeated discriminant root and must be treated separately.
* Direct line membership and finite Fourier inversion agree on 1,028 local test points at 5, 11, 17 and 23. The 256 combined tests keep $(1,1,1)$ at 29. Each window uses the first $(p-1)/2$ positive integers for an identity check. At $(1,1,1)$ in all four factors the probability is $1/880$. For a zero residue the constant part after centering contributes exactly one locally. The program checks that correction separately.

* For 75,792 unit slopes with their coefficient tuples the two normalized errors match (15). In the four-prime example there are 14,080 unit parameters modulo 21,505. For each of the linear and cubic parametrizations the code checks 129,030 phase coefficients as integers by keeping the powers of a formal root of unity separate. For the six test vectors with their indicated multiplicities and the progression starting at 1 of step 29 and length 1,489, the 974 unit entries give means $773/487$ and $778/487$ respectively. The value at 1 is 8 in both examples.

These small tests check finite identities. They cannot validate the asymptotic estimates. The [ten Lean results](ConicDirections.lean) and the [unposted Activity draft](ConicDirectionsActivity.txt) are separate from an official submission.

[Earlier single-prime comparison](OneDirection.md) · [Smooth frequency sum](HesseFrequencies.md)
