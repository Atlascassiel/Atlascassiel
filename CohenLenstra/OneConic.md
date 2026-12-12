# Averaging on one conic at one prime

I next [bounded the error of much shorter progressions starting at the prescribed value](ShortSlopeLists.md#which-list) for most step sizes.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**For the second moment problem at 3, I get down to $p-1$ replacement lines at a single prime.** I keep one of the actual quadratic equations there. Every other prime keeps its actual direction. I obtain a power saving for the difference between the conic mean and its continuous prediction with the origin term included. The slope on that conic is prescribed by one cube. The gap is to evaluate the signed difference between that slope and the conic mean, summed over the primary tuples.

I use a short character sum in three variables. Under a scaled shift only **two** coefficients vary. I count collisions in those two coefficients, then evaluate the complete correlations by pairing the two roots of a quadratic over finite fields. This adapts the idea of Burgess amplification, which averages over small translations before applying a high moment. For background see [Pierce and Xu on character sums at forms](https://arxiv.org/abs/1907.03108). The estimates for the boxes below are derived here.

This is a written argument for independent review, building on the earlier reductions based on [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). [Eight Lean results](OneConic.lean) check algebra. [Exact tests](#finite-checks) compare the two computations of the correlations. The analytic estimates, the second moment 6 and the [full odd-prime problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) have no Lean proof here.

## The statement

Use [the single-prime setup](OneDirection.md#the-local-experiment) with all primary cuts and marks of [the smooth count (5)](HesseFrequencies.md#a-smooth-version-of-the-plane-count). In brief,
$$
B=X^{1/4},\quad N=B^2,\quad q=(v,a,b,c),\quad
m=abc-v^3=sr,\quad r\asymp B^3 .
$$
Here $s$ is nonzero and bounded at fixed $L,u,\delta,H,\psi$. The positive $r$ is squarefree and coprime to $6sv$. At each of its prime factors choose an actual line spanned by $(1,l,k)$ with $al^3=b$, $ak^3=c$, $alk=v$. The total number of patterns is $\rho(q)$. Use only tuples with a pattern. Take
$$
0<\beta<\gamma\le1/100,\qquad B^\beta<p\le B^\gamma,\quad
p\mid r,\quad p\equiv2\bmod 3,\qquad d=r/p .
$$
The actual line at $p$ is unique. Fix an actual pattern at $d$. For $d'=d,r$ let $\Lambda_{d'}$ be the lattice of integer points on the chosen lines, allowing zero at individual primes, and $\Gamma_{d'}=d'\Lambda_{d'}^*$ the lattice of frequencies perpendicular to them. Their indices are $(d')^2,d'$ respectively.

Use $F_q(n)=f_{q/B}(n/N)P_q(n)$, the smooth weight with a mark of period $K$ prime to $r$. Write
$$
A(U)=\sum_{n\in\Lambda_d}F_q(n)\mathbf 1_{n\bmod p\in U},\quad
Z_p=\sum_{n\in p\Lambda_d}F_q(n),\quad
M_q=\frac{N^3}{r^2}\overline P_q\int_{\mathbb R^3} f_{q/B}(z)\,dz .
$$
Here $\overline P_q$ is the mean mark. All three counts are per pattern. Choose one equation from
$$
a n_2 n_3=v n_1^2,\quad b n_1 n_3=v n_2^2,\quad c n_1 n_2=v n_3^2\quad\bmod p
$$
by the [rule below](#the-box-and-the-selected-equation). Cycle the coordinates and coefficients into that order and put $h=v/a$. Let $U_l$ be the line spanned by $(1,l,h/l)$ for $l\in\mathbb F_p^\times$. The actual slope is $l^*=(b/a)^{(2p-1)/3}$. All these lines satisfy the chosen equation.

I claim that outside a set of primary tuples of total pattern weight $O(B^{4-c_0})$ for some $c_0>0$ at fixed $\beta$ and fixed cutoffs, simultaneously for every eligible $p$ and actual pattern at $d$,
$$
\boxed{\displaystyle
\frac1{p-1}\sum_{l\ne0} A(U_l)= M_q+Z_p+O(p^{-1/10000000}).}
\tag{1}
$$
The very small exponent is only for definiteness. The [four-prime method](ConicDirections.md) permits restricted progressions and controls individual Fourier coefficients of a coupled parameter. In (1) the conic uses all its unit slopes at **one** prime. The earlier single-prime mean over all lines involved $p^2+p+1$ choices.

## The box and the selected equation

Use the maximum norm for boxes and Euclidean length for geometric projections. Fix $\epsilon=10^{-10}$. Impose for every pattern and eligible prime
$$
\lambda_1(\Gamma_d)>B p^{-1/2-\epsilon},\qquad
\lambda_1(\Gamma_r)>B p^{-1/100}
\tag{2}
$$
on the smallest nonzero norms. The first condition follows outside the stated exceptional set by [the short-vector estimate (5)](OneDirection.md#removing-one-prime-leaves-a-lattice-with-no-very-short-frequency). For the second, any violation gives a nonzero $w=(x,y,z)$ with norm at most $U=B^{1-\beta/100}$ and
$$
r\mid G(w)=a x^3+b y^3+c z^3-3vxyz.
$$
[Exact zeros are sparse](HesseFrequencies.md#an-estimate-for-exact-zeros). For the rest use $j=G/r$, so $jm=sG$. In [the auxiliary count (2)](CubicDescent.md#the-auxiliary-count) take $\nu=\beta/200$. Indeed $|s|\ll B^{1+\nu}/U$ and $|j|\ll U^3/B^2\le U^2 B^{\nu-1}$. The count is $O(B^{4-\beta/100+o(1)})$. Choices of divisors and patterns cost $B^{o(1)}$. This proves the exception bound for (2).

Form an integer basis $W_1,W_2,W_3$ of $\Gamma_d$ by taking a shortest vector, then a shortest vector after orthogonal projection away from it, then the generator in the last projection. At each step a shortest vector is primitive in the projected lattice, so the choices extend to a basis. Reduce each lift successively along the earlier basis vectors in reverse order. If $D_i$ are the lengths after projection, each component along an earlier orthonormal direction $j$ is at most $D_j/2$ in magnitude. Minimality gives $D_{i+1}\ge\sqrt{3}D_i/2$, by considering a reduced lift in the preceding projection. Thus
$$
D_1D_2D_3=d,\qquad |W_i|\asymp D_i,\qquad
D_1\ll Bp^{-1/3},\qquad D_1>Bp^{-1/2-\epsilon}.
$$
Let $R=Bp^\epsilon$ and $M_i=\max(1,R/D_i,\ldots,R/D_3)$. These are comparable to $\max(1,R/D_i)$. Writing $w=\sum_i x_i W_i$, every box of fixed multiple radius $R$ lies in a coordinate box $|x_i|\le C M_i$ by back substitution. The lengths satisfy
$$
\begin{gathered}
M_1\ge M_2\ge M_3\ge1,\qquad
p\ll V:=M_1M_2M_3\ll p^{1+4\epsilon},\\
M_1\ll p^{1/2+2\epsilon},\quad M_2\gg p^{0.249},\quad M_3\ll p^{0.334}.
\tag{3}
\end{gathered}
$$
For the volume use $R^3/d\asymp p^{1+3\epsilon}$ and the bound on $M_1^2$ if the third side is rounded up to one. Then $M_1M_2^2\ge V$ and $M_3^3\le V$. In particular the two longest sides grow even if the last side stays bounded.

The normal $n_0=W_1\times W_2$ belongs to $d\Gamma_d^*=\Lambda_d$ and is nonzero modulo $p$ since the basis determinant is $\pm d$. Its length is $D_1D_2\ll d^{2/3}\ll B^2p^{-2/3}$. If $n_0$ lay on the actual line at $p$, then $n_0/r$ would be in $\Gamma_r^*$. The area of $\Gamma_r\cap n_0^\perp$ would be at most $|n_0|$. To see this divide $n_0/r$ by its content in a dual basis, then complete a basis of the kernel by a vector pairing to one. The area is the determinant $r$ times the length of the primitive functional. Yet disjoint disks and (2) give area $\gg B^2p^{-2/100}$, a contradiction.

By [the three equations (1)](ConicDirections.md#the-count-and-the-claim) the normal therefore fails at least one equation. **Choose any failed equation.** In the corresponding cyclic order the frequency form is $Q_0(w)=w_1^2-4hw_2w_3$. Its discriminant on $W_1,W_2$ is nonzero by [the cross-product identity (6)](ConicDirections.md#choosing-the-row). Indeed the square of the polar pairing minus the product of the two form values is $4h(h n_{0,1}^2-n_{0,2}n_{0,3})$. Put
$$
Q(x)=Q_0\left(\sum_{i=1}^3 x_i W_i\right),\quad
b(x,y)=\frac{Q(x+y)-Q(x)-Q(y)}2.
$$
Over $\mathbb F_p$ the form $Q$ is nonsingular, since the basis stays invertible. Its restriction to the coordinate plane $\Pi=\langle e_1,e_2\rangle$ is also nonsingular by the choice of row. These two facts will control the collisions.

## How many pairs give the same two coefficients

In this section use only (3), nonsingularity of $Q$ and of its restriction to $\Pi$. Write $b$ for the polar pairing and use $a,a'$ below for integer scale factors. Fix a large box constant $C$ and put
$$
\mathcal B=\{x\in\mathbb Z^3:|x_i|\le C M_i\},\qquad
A=\lceil p^{1/1000}\rceil,\qquad \mathcal A=[A,2A)\cap\mathbb Z .
$$
Consider shifts $u=K u'$ with $u'$ integral, $|u'_i|\le M_i p^{-3/1000}$ and
$$
Q(u)\ne0,\qquad b(u,e_1)\ne0 \quad\bmod p .
$$
The period $K$ is fixed. There are at least a constant times $Vp^{-9/1000}$ such shifts. Rounding a short side down to just the origin preserves this lower bound. For fixed last coordinate the product $Q(u)b(u,e_1)$ is a nonzero polynomial of degree at most three in the first two coordinates by nonsingularity on $\Pi$. Its zero fraction tends to zero, by the one-variable root bound first on a nonzero coefficient and then on the remaining variable. Both sides grow by (3) and are smaller than $p$.

For a fixed shift let $\mu(s,z)$ count pairs $(x,a)\in\mathcal B\times\mathcal A$ with
$$
s=b(u,x)/a,\qquad z=Q(x)/a^2\quad\bmod p .
$$
I claim that **some** allowed shift satisfies
$$
\boxed{\displaystyle \sum_{s,z\bmod p}\mu(s,z)^2\ll AV\log(2A).}
\tag{4}
$$
The sum counts ordered pairs with the same two coefficients. This is the part needed to save a power under amplification.

Fix $a,a'$. For a collision of $(x,a)$ and $(x',a')$ write
$$
y=a'x-a x',\qquad |y_i|\le4CA M_i .
$$
By (3) each of these coordinate ranges has length less than $p$ for large $B$. Equal coefficients imply
$$
b(u,y)=0,\qquad 2a'b(y,x)=Q(y)\quad\bmod p.
\tag{5}
$$
See [same_shift and same_value](OneConic.lean). Also $x'$ is determined by $x,y$ over the integers.

### The normal to the first coordinate plane

Treat first all $y$ perpendicular to $\Pi$ for the pairing $b$, including zero. Put $g=\gcd(a,a')$ and $A'=A/g$. For $y=0$ the first two coordinates of $x$ must be multiples of $a/g$, so the number of pairs is $O(V/(A')^2)$ by (3).

For nonzero such $y$, its last coordinate is a multiple of $g$ with $O(A'M_3)$ choices. It determines $y$ uniquely. Indeed the two equations determine $y_1,y_2$ modulo $p$ by nonsingularity on $\Pi$ and the integer ranges then give uniqueness. In particular $y_3\ne0$. See [normal_coordinates](OneConic.lean). Now $b(y,e_3)\ne0$ by nonsingularity in dimension three. Thus the second equation of (5) fixes $x_3$ modulo $p$, hence as an integer. The congruence $a'x_i\equiv y_i\bmod a$ fixes each of $x_1,x_2$ modulo $a/g$, leaving $O(M_1 M_2/(A')^2)$ possibilities. The combined count for this case is $O(V/A')$.

Summing over the two scales costs $O(AV\log(2A))$ for every shift, since
$$
\sum_{a,a'\in\mathcal A}\gcd(a,a')\le
\sum_{n\le2A}n(2A/n)^2\ll A^2\log(2A).
$$
Also a nonzero $y$ parallel to $e_1$ modulo $p$ is impossible in (5) by the shift condition.

### All other differences

Let $y$ range in the enlarged box above, excluding $y\perp\Pi$ and $y$ parallel to $e_1$ modulo $p$. Let
$$
L(y)=\#\{v\in\mathbb Z^3:|v_i|\le C' M_i,\ b(y,v)=0\bmod p\}
$$
for a sufficiently large fixed $C'$. I will prove
$$
\sum_y L(y)^2\ll p^{1.98}.
\tag{6}
$$
This suffices. For each $y$ the number of allowed shifts in (5) is at most $L(y)$. So is the number of possible $x$, by subtracting a fixed solution of the affine equation there and choosing $C'\ge2C$. Dividing by the number of shifts and summing over $a,a'$ bounds the mean contribution by
$$
\ll A^2p^{1.98+0.009}/V\ll A V.
$$
Together with the normal case, this proves (4) once we have (6).

We use a box fact in dimensions two and three. If the lattice points of a centered box span the whole space, their number is $O(\text{volume}/\text{index})$ for a sublattice of $\mathbb Z^n$. Choose independent vectors from the box. Pack translates of their fundamental parallelepiped in each coset of their span over the integers, then sum the cosets. The determinant of the chosen vectors cancels. See [the volume argument](FourProjections.md#three-independent-directions).

#### Short third side

Suppose $M_3\le p^{1/8}$. Let $L_0(y)$ count solutions in the first two coordinates with $v_3=0$, doubling the fixed box constant. Then $L(y)\ll M_3 L_0(y)$ by differencing in each slice. There are $O(A^3 V)$ possible $y$. Those with $L_0\le p^{0.01}$ contribute
$$
\ll A^3 V M_3^2 p^{0.02}\ll p^{1.28}
$$
to (6).

For larger $L_0$, the planar points span a real line. Indeed the planar congruence is nontrivial as $y\not\perp\Pi$. If the points span the plane, the box fact gives $O(M_1M_2/p)\ll p^{4\epsilon}$. For $T\le L_0<2T$ on a real line, a first nonzero lattice point of that line has coordinates of size $O(M_1/T), O(M_2/T)$. The number of candidate vectors is
$$
\ll M_1 M_2/T^2+M_1/T
$$
including the possibilities on either axis and excluding zero. Each candidate $v$ gives a nontrivial congruence $b(y,v)=0$ in the first two coordinates of $y$ by nonsingularity on $\Pi$. This leaves $O(A^2 M_1 M_3)$ choices of $y$. The contribution for this dyadic range is therefore at most
$$
\ll A^2 M_1 M_3^3(M_1M_2+M_1T)
\ll A^2 M_1^3 M_3^3\ll p^{1.88},
$$
since $T\ll M_1$. Summing the $O(\log p)$ ranges proves (6) in this case.

#### Longer third side

Suppose $M_3>p^{1/8}$. Then $M_1M_2\ll p^{7/8+4\epsilon}$ and $M_2\ll p^{7/16+2\epsilon}$. The portion with $L(y)\le p^{0.47}$ costs $O(A^3 V p^{0.94})\ll p^{1.95}$. For larger $L(y)$ the points cannot span dimension three by the box fact with index $p$.

If they span a line, a first lattice vector has sizes $O(M_i/L(y))$, so it is along $e_1$ as $M_2=o(p^{0.47})$. Then $b(y,e_1)=0$ gives $O(A^2 M_1 M_2)$ choices of $y$ by solving for one coordinate. Their contribution is $O(A^2 M_1^3 M_2)\ll p^{1.88}$.

Suppose they span a real plane, and $T\le L(y)<2T$. Let $n$ be a primitive integral normal to this plane in box coordinates. Every cross product of independent points has entries of size $O(M_1M_2)=o(p)$. Thus two independent points remain independent modulo $p$. It follows that $n\bmod p$ is proportional to the coefficient vector of $b(y,\cdot)$, so $n$ determines the projective direction of $y$ by nonsingularity. In particular $n_1,n_2$ are not both zero. Each direction has $O(A M_2)$ possible $y$, since some coordinate other than the first is nonzero modulo $p$ and its integer value fixes the residue vector.

For $\{i,j,k\}=\{1,2,3\}$ we have $|n_i|\ll M_j M_k/T$. Indeed when $n_i\ne0$ project away coordinate $i$. Projection is injective on the plane. The images lie in the lattice $n_j v_j+n_k v_k=0\bmod |n_i|$ of index $|n_i|$ by primitivity. They span and the two-dimensional box fact applies. Thus there are at most
$$
\ll (1+M_2M_3/T)\,(M_1M_3/T)\,(M_1M_2/T)
$$
normals. Here one must have $M_1M_3/T\gg1$ since $n_1,n_2$ are not both zero. This dyadic contribution to (6) is at most
$$
\ll A M_2 (M_1 V+ V^2/T)\ll p^{1.97}.
$$
Indeed $T\gg p^{0.47}$ and $0.001+7/16+2-0.47=1.9685$. Summing dyadically proves (6) and finishes the proof of (4).

## A complete moment over two coefficients

Use the quadratic character $\chi_p$ extended by zero. For any $q_0\ne0\bmod p$, an integer $J<p$ and a fixed positive integer $m_0$, I get
$$
\sum_{s,z\bmod p}\left|\sum_{k=1}^J
  \chi_p(z+2ks+k^2q_0)\right|^{2m_0}
\ll_{m_0} p^2 J^{m_0}+p J^{2m_0}.
\tag{7}
$$
To prove this expand in ordered tuples $(k_1,\ldots,k_{2m_0})$ and put $F(T)=\prod_i(T-k_i)$. As $s,z$ vary, after dividing by $q_0$ every monic quadratic occurs once. The product of $2m_0$ factors $\chi_p(q_0)$ is one. For this tuple the sum over the two coefficients equals
$$
\frac12\left[
\left(\sum_{u\in\mathbb F_p}\chi_p(F(u))\right)^2+
\sum_{u\in\mathbb F_{p^2}}\chi_{p^2}(F(u))\right].
\tag{8}
$$
Indeed a quadratic with distinct roots $u,v$ in the base field occurs twice in the first ordered-pair sum. Its contribution before multiplicity is $\chi_p(F(u)F(v))$ by factorization. A quadratic with roots $u,u^p$ outside the base field occurs twice in the extension sum since
$$
\chi_p(F(u)F(u^p))=\chi_p(N(F(u)))=\chi_{p^2}(F(u)).
$$
For a double root in the base field the two sums contribute once each, including the case of a zero factor. The character equality uses $(p+1)(p-1)/2=(p^2-1)/2$. See [root_pair, norm_product and norm_character](OneConic.lean).

There are $O_{m_0}(J^{m_0})$ tuples with every multiplicity even, by pairing equal entries. Bound these trivially by $p^2$ each. In every other case $F$ is monic with a root of odd multiplicity over both fields. [The multiplicative Weil bound, Theorem 5 in Bayer, Mészáros, Rónyai and Szabó](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35), bounds the first character sum by $O_{m_0}(\sqrt p)$ and the second by $O_{m_0}(p)$. Thus (8) is $O_{m_0}(p)$, proving (7).

## Applying the shift

In the frequency sum for this pattern put
$$
c(w)=\frac{N^3}{r^2}\widehat f_{q/B}\left(\frac{Nw}{Kr}\right)
          \mathcal P_{q,r}(w).
$$
Here $\mathcal P_{q,r}$ is [the mark transform of (7)](HesseFrequencies.md#frequency-formula-including-the-markings). It is bounded and periodic modulo $K$. The smooth factor is bounded and has first derivatives $O(1/B)$. We can insert a smooth cutoff through radius $R=Bp^\epsilon$ vanishing beyond $2R$. Uniform rapid decay at scale $B$ and $p>B^\beta$ make the sum of absolute tail errors $O_D(B^{-D})$ for each fixed $D>0$. The derivative bound persists.

I claim
$$
\left|\sum_{w\in\Gamma_d} c(w)\chi_p(Q_0(w))\right|
\ll p^{1-1/10000000}.
\tag{9}
$$
Use coordinates $x$ in the chosen basis and write $c_x=c(\sum_i x_i W_i)$ with the cutoff included. In (7) take $J=A=\lceil p^{1/1000}\rceil$ and $m_0=1000$, so $J^{m_0}\ge p$. Choose a shift $u$ satisfying (4). Average over translations $x\mapsto x+aku$ with $a\in\mathcal A$, $1\le k\le J$. The displacement in the original coordinates is $O(Rp^{-1/1000})$. Indeed a nonzero $u_i$ requires $M_i\ge p^{3/1000}$, in which case $M_i|W_i|\ll R$, and $ak\ll p^{2/1000}$. The mark stays unchanged because $K\mid u_i$ for all $i$.

Choose $C$ in the definition of $\mathcal B$ large enough at the outset to cover the original and translated supports. Freezing $c_{x+aku}$ at $c_x$ costs $O(V p^{\epsilon-1/1000})$ after averaging by the derivative bound. The variable character has argument
$$
a^{-2}Q(x+aku)=z+2ks+k^2 Q(u)\quad\bmod p
$$
because of the [scaled shift identity](OneConic.lean). The square factor has character one. Since $|c_x|\ll1$, the absolute value of the frozen average is at most
$$
\ll\frac1{AJ}\sum_{s,z}\mu(s,z)
\left|\sum_{k=1}^J\chi_p(z+2ks+k^2Q(u))\right|.
$$
By Hölder, (4), (7), and $\sum\mu\ll AV$ this is
$$
\begin{aligned}
&\ll (AJ)^{-1}
(AV)^{1-1/m_0}(AV\log(2A))^{1/(2m_0)}
 (pJ^{2m_0})^{1/(2m_0)}\\
&= V\left(\frac{p\log(2A)}{AV}\right)^{1/(2m_0)}.
\end{aligned}
$$
Since $V\gg p$ the factor in parentheses to this power is $O(p^{-1/2000000}(\log(2p))^{1/2000})$. Use $V\ll p^{1+4\epsilon}$ and add back the freezing error. This proves (9).

## From the character sum to the conic

For a frequency $w\ne0\bmod p$, the number of unit slopes with $w\perp U_l$ is
$$
1+\chi_p(Q_0(w))-\mathbf 1_{w_2=0\bmod p}-\mathbf 1_{w_3=0\bmod p}.
\tag{10}
$$
Count the roots of $w_2 l^2+w_1 l+h w_3$ on the projective line. The leading coefficient and the constant coefficient detect the two excluded endpoints. This also covers a double root at an endpoint. At $w=0\bmod p$ the count is $p-1$. In the truncated box that happens only for the integer vector zero since the basis is invertible modulo $p$ and all three coordinate ranges are $o(p)$.

Each endpoint equation cuts out $O(M_1M_3)$ vectors in the coordinate box. Indeed at least one of its first two coefficients in the basis must be nonzero. Otherwise $Q$ on $\Pi$ would be a square of a linear form, contrary to our choice. Fix the other two coordinates and solve for that coordinate. By (3), $M_1M_3\ll p^{0.835}$.

In the full series we have $c(0)=M_q$ and $\sum_{w\in\Gamma_d} c(w)=p Z_p$. For the second identity use Poisson summation on $p\Lambda_d$, which contains $r\mathbb Z^3$, has index $pr^2$ and dual $\Gamma_d/r$. It therefore has the same mark transform. This is the [origin correction (9)](ConicDirections.md#fourier-expansion-with-the-origins-included) at one prime. Also $Z_p\ll V/p\ll p^{4\epsilon}$ by the absolute count and tail bound.

Apply Poisson summation to each line. Use (10) for the nonzero vectors and separate $w=0$. By (9), including the errors from the two endpoints, the conic average is
$$
M_q+\frac{pZ_p-M_q}{p-1}+O(p^{-1/10000000})
=M_q+Z_p+O(p^{-1/10000000}).
$$
This proves (1).

## The remaining single slope

For each good tuple with an eligible prime choose the smallest one. For each actual pattern at $d$ choose a row by the preceding rule. Define
$$
E_{\rm conic}(B,\beta)=
B^{-4}\sum_q\sum_{\text{patterns at }d}
\left(A(U_{l^*})-\frac1{p-1}\sum_{l\ne0} A(U_l)\right).
\tag{11}
$$
Using the earlier written comparisons, the predicted second moment 6 at 3 is equivalent to
$$
\limsup_{L\to\infty}\limsup_{u\downarrow0}
\limsup_{\delta\downarrow0}\limsup_{H\to\infty}
\limsup_{\beta\downarrow0}\limsup_{B\to\infty}
 |E_{\rm conic}(B,\beta)|=0
\tag{12}
$$
for every smooth test there. The same replacement works in [the average over eligible primes (10)](OneDirection.md#one-sum-over-primes), retaining the cutoff on their number.

To verify this, (1) gives negligible normalized error by $p>B^\beta$ and [the bounded normalized pattern mass](OneDirection.md#how-often-an-eligible-prime-occurs). The $Z_p$ sum is negligible by [the conductor bound in the single-prime comparison](OneDirection.md#one-prime-per-tuple). In detail, each point contributes also to the actual count and forces $p$ into the conductor, since the discriminant formula has numerator of degree six in the point and denominator $m^4$ with $p\parallel m$. The total over conductors above $B^\beta$ is $O_L(B^{4-\beta/2})$. The extra exception in (2) has negligible pattern mass, so the same [actual-count bound (9)](OneDirection.md#one-prime-per-tuple) controls the discarded terms along with the earlier exceptions. For the average over primes the total weight per tuple is at most two. Thus the proof of [the equivalence (8)](OneDirection.md#one-prime-per-tuple) applies.

The local gap has a useful second form. On the conic the normalized errors in the other two equations are [exactly $1-j$ and $1-1/j$](ConicDirections.md#one-integer-for-the-two-missing-equations) for $j=a l^3/b$. Since cubing permutes the units, (11) compares the value at $j=1$ with the mean over all nonzero $j$ at **one** prime. For any nonzero residue vector on this conic, its centered indicator is
$$
\mathbf 1_{j=1}-\frac1{p-1}
=\frac1{p-1}\sum_{\substack{\xi\text{ multiplicative}\\\xi\ne1}}\xi(j).
\tag{13}
$$
The zero vector contributes zero to the difference. Formula (13) follows by character orthogonality and shows exactly which terms the conic mean misses.

The shift estimate used the fact that the **number** of roots in (10) depends on the discriminant up to two endpoints. An individual root has additional information. For example the frequency polynomials $l^2-3l+2$ and $l^2-5l+6$ modulo 11 have discriminant one and roots $\{1,2\}$ and $\{2,3\}$. At prescribed slope 1 their indicators differ. Even a bound on each nonprincipal character taken separately would need to survive summing them in (13). The unresolved step is cancellation in (11), with its signs and its original weights. This moment by itself would not establish the full odd-prime law.

## Finite checks

Run **python -I -B check-one-conic.py** in this directory. The [test program](check-one-conic.py) uses only exact integers. The [recorded output](OneConicCheck.json) includes the following comparisons.

* It checks (10) and the origin convention at six primes on 215,736 interior cases, 28,500 endpoint cases and 66 zero vectors with their coefficients.
* It expands fourth and sixth moments modulo 5, 7, 11, 17, 23 and 31. All 594 multisets of shifts agree with (8), including 438 with an odd multiplicity. For $p=31$ the sixth moment at $J=4$ is 497,040. These checks use small moments, while (9) uses a much larger fixed one.
* For boxes at 101, 103 and 211 the direct sum and the grouping by $(s,z)$ agree across 233,808 shifted terms. The example at 103 has just one layer in the third coordinate. The tests of (5) cover 59,548 zero differences, 9,504 nonzero normals to the first plane and 65,600 other pairs.
* The box tests include ranks zero through three. The program checks the coordinate bounds for 2,888 rank-two sections and also checks agreement of the primitive normal with the modular equation in 1,790 cases where the minors are small enough.

The finite computations and [Lean algebra](OneConic.lean) do not check the asymptotic argument. The [Activity draft](OneConicActivity.txt) is unposted.

[Four primes with restricted slopes](ConicDirections.md) · [Earlier one-prime comparison](OneDirection.md)
