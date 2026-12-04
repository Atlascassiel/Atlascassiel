# Four large least norms as the cubic family varies

The five common-factor cases left by this argument are now settled on a congruence class of slopes that retains the growing lower bound. Every sufficiently large specialization at each such fixed slope passes every pair test. [Two-prime proof](MovingPlaneSieve.md)

I proved that allowing a third parameter to vary gives more than any fixed multiple of $X^{1/4}$ distinct imaginary quadratic fields with **all six norm products** above the short-pair cutoff. Each field contains a plane of order-three ideal classes. A plane is a subgroup isomorphic to $C_3\times C_3$. Its eight nonidentity classes give four lines when each class is paired with its inverse. The previous moving-family count controlled the first two lines. The calculation below controls the product and quotient lines as well. [Earlier moving family](CentralCubicPair.md#varying-the-conductor-ratio) · [The six tests](ResidualPlanes.md)

More precisely, fix $\epsilon>0$ and a nonempty open interval $I\subset(17/5,18/5)$. Count the distinct fields produced below with $X<|D|\le2X$, original conductor ratio in $I$, and all four least norms greater than $|D|^{1/2-\epsilon}$. Also require the original pair to pass its complete rank-two test. Write this count as $S_{I,\epsilon}(X)$. Then

$$
\lim_{X\to\infty} \frac{S_{I,\epsilon}(X)}{X^{1/4}}=+\infty,
\qquad S_{I,\epsilon}(X)\ll X^{1/4}\log(2X).
$$

For example, take $\epsilon=1/24$. All six products then exceed $X^{11/12}$ and hence $X^{49/60}$. Five pairs still require bounds on their shared norm factors and cube coordinates to give the same conclusion for the full surviving-plane count. All six complete tests passed in the 125-field calculation below. The fixed-sector family separately has a proved positive constant times $X^{1/4}$ fields satisfying every test. [Fixed-sector theorem](SurvivingOcticPlanes.md) · [Moving-family census](MovingPlaneCheck.json)

## The two known ideals

Use the rational parameter $v=m/n\in(49/100,51/100)$ in lowest terms. Put $\ell=10n^2$ and set

$$
\begin{aligned}
k&=(36/5)(1-8v^2+28v^4),&
B_1&=4(1-v^2),& E_1&=(4v^2-36)/5,\\
B_2&=32v^2-2,&E_2&=(18-32v^2)/5 .
\end{aligned}
$$

Take $x$ positive odd, $y$ positive even, $Y=\ell y$, and $1/20\le x/Y\le1/16$. Write $U_0=x^2+kY^2$, $N_0=x^2-kY^2$, $V=2xY$, $P_0=16(3-v)(1+v)^3/5$ and $Q_0=16(3+v)(1-v)^3/5$. Keep the squarefree values

$$
G=5(U_0^2-P_0V^2)(U_0^2-Q_0V^2),\qquad D=-4G.
$$

These are fundamental discriminants. The two known order-three lines have least norms $a_1=U_0^2-B_1E_1V^2$ and $a_2=N_0^2-B_2E_2V^2$. Their respective form middle coefficients are $b_1=64xY(x^2+kY^2)$ and $b_2=-32xY(x^2-kY^2)$. Their cube conductors are $|E_1V|$ and $|E_2V|$, of ratio $(36-4v^2)/(18-32v^2)$. In this fixed real sector both norms have size comparable to $Y^4$ and $|D|$ to $Y^8$. Define $I_i=(a_i,(-b_i+\sqrt D)/2)$ in the maximal order. These integral ideals have norms $a_i$ and represent independent lines. [Cubic representatives, reduction and squarefree conditions](CentralCubicPair.md#varying-the-conductor-ratio)

Set $A=2k-4B_1E_1$, $C=-2k-4B_2E_2$ and $\Delta=A-C>0$. With $q(B)=x^4+Bx^2Y^2+k^2Y^4$, we have $a_1=q(A)$, $a_2=q(C)$ and $a_1-a_2=\Delta x^2Y^2$. For each fixed $v$ the norm gcd is bounded independently of $x,y$. Indeed squarefree $G$ forces $\gcd(x,y)=1$ by homogeneity in $x,y$. The two quartics in $x,y$ have no common projective root since a common root would have $xY=0$ and each value on either axis is nonzero. Their nonzero integer resultant bounds the common divisor on primitive inputs. [Common-divisor proof](SurvivingOcticPlanes.md#why-all-six-pairs-survive)

## Two elements of each product ideal

Choose $\sigma=1$ for $J=I_1 I_2$ and $\sigma=-1$ for $J=I_1\overline{I_2}$. The second middle coefficient is then $\sigma b_2$. In both cases set

$$
\begin{aligned}
L&=64+32\sigma,& M&=64-32\sigma,\\
P&=Lx^2+MkY^2,& E&=Mx^2+LkY^2,&
U&=(L^2+M^2)k-LMC.
\end{aligned}
$$

Define two pairs of coordinates by

$$
\begin{aligned}
K_0&=\Delta xY,& R_0&=-64\Delta x^2Y^2(x^2+kY^2)+P a_1,\\
K_1&=\Delta E,& R_1&=xY\big[-64\Delta(x^2+kY^2)E+U a_1\big].
\end{aligned}
$$

They satisfy four exact division identities.

$$
\begin{aligned}
R_0+K_0 b_1&=P a_1,& R_0+K_0\sigma b_2&=P a_2,\\
R_1+K_1 b_1&=xYU a_1,& R_1+K_1\sigma b_2&=xY(U-\Delta LM)a_2.
\end{aligned}
$$

The determinant has an especially simple value,

$$
R_0K_1-R_1K_0=\Delta LM\,a_1a_2\ne0.
$$

One way to check the cancellation is to multiply $P$ by $E$. The result is $LM a_2+Ux^2Y^2$. All five identities hold algebraically before specialization. [Lean identities](MovingPlaneSections.lean)

In the quotient by an ideal with middle coefficient $b$, the element $\sqrt D$ reduces to $b$. The four identities thus put both $(R_i+K_i\sqrt D)/2$ into the intersection of the two ideals after clearing denominators. One fixed integer depending only on $v$ clears the coefficients in $R_i/2,K_i$ and in the four displayed quotients divided by two. Multiplying further by $\gcd(a_1,a_2)$ puts the two elements in $J$. To see this, use a Bézout combination of $a_1$ and $a_2$. Either norm times an element of the intersection belongs to the product ideal. The extra multiplier stays bounded for fixed $v$.

Denote the resulting elements of $J$ by $\beta_0,\beta_1$. They are linearly independent over $\mathbb R$ as vectors in the complex plane, by the displayed determinant and $D<0$. Their complex absolute values are $O_v(Y^6)$. Indeed $R_i$ has degree six in $(x,Y)$, $K_i$ has degree two and $|\sqrt D|$ has size $O(Y^4)$.

## Why this bounds the least norm from below

The norm of $J$ is $N=a_1a_2\asymp Y^8$. Its complex lattice has fundamental area $\sqrt{|D|}N/2\asymp Y^{12}$. Given a nonzero $\gamma\in J$, at least one of its parallelograms with $\beta_0,\beta_1$ has nonzero area. In lattice coordinates that area is a positive integer multiple of the fundamental area. It is also at most $|\gamma|\max_i |\beta_i|$. Hence $|\gamma|\gg_v Y^6$. [Lean check of the integer determinant and Euclidean area inequalities](MovingPlaneSections.lean)

Every integral ideal in the inverse class of $J$ is $(\gamma)J^{-1}$ with $\gamma\in J$, and its norm is $|\gamma|^2/N$. The lower bound just proved gives a least norm $\gg_v Y^4$. Taking either $\beta_i$ gives the matching upper bound $O_v(Y^4)$. A class and its inverse have the same least norm by conjugation. This proves the claim for both the product and quotient lines. The first two lines already had this bound. Thus, for fixed $v$, **all four least norms are comparable to $\sqrt{|D|}$**. The comparison constants may depend on $v$.

For the first pair let $r,w$ be the common ramified factor and the larger split factor in the complete test. Their product divides $\gcd(a_1,a_2)$, so both are bounded for fixed $v$. The coordinate gcd is $O_v(Y^2)=O_v(X^{1/4})$. Consequently $r^2w<X^{4/15}$ and $rw\gcd(|E_1 V|,|E_2 V|)^{2/3}\ll_v X^{1/6}<X^{11/60}$ for sufficiently large $X$. The norm product also exceeds $X^{49/60}$. This verifies that first complete test.

## Summing over rational parameters

For each fixed $v$ the binary squarefree sieve gives $c_vX^{1/4}$ fields to leading order, with $c_v>0$. The earlier calculation shows that, even after fixing a conductor-ratio interval $I$, the sum of these constants diverges. The real-root cross-ratio distinguishes different parameters, and the determinant estimate for the equal-value surface bounds the overlap of any two fixed families by $o(X^{1/4})$. The total parameter count before imposing the present restrictions is $O(X^{1/4}\log(2X))$. [Details of the local factors and divergent sum](CentralCubicPair.md#adding-the-slopes) · [Xiao’s squarefree theorem](https://arxiv.org/html/1505.05587) · [Stewart and Xiao, equation (2.5)](https://arxiv.org/html/1605.03427)

Given any proposed lower multiple, choose finitely many parameters in the allowed interval for which the sum of constants exceeds it. For each of them $h_i\gg_v |D|^{1/2}$ implies $h_i>|D|^{1/2-\epsilon}$ for all sufficiently large $|D|$, and the first complete test also passes eventually. The maximum of the finitely many thresholds works for the whole selection. After subtracting the overlaps and then taking $X$ to infinity, the lower multiple was arbitrary. This proves the stated limit with the order of quantifiers shown. The argument supplies no common lower constant for $h_i/\sqrt{|D|}$ over all rational $v$.

## Independent checks and remaining gap

The test uses nine rational parameters and 404 parameter triples. Exactly 125 triples gave fundamental discriminants, all distinct. PARI reduced the two starting forms, composed their product and quotient and verified the eight nonidentity classes in every case. Separate integer lattice arithmetic computed each shortest vector in the product ideal. Cubing that vector and dividing by the product of the two known cube generators gave the raw coordinate of the least representative. The computation also checked membership and both area bounds for the two displayed elements of each product ideal.

For $v=25/51$, $x=7807$, $y=6$, the field discriminant is $-4355931299647098270645602920794951421894272020$. In the order first, second, quotient, product the least norms are

$$
14967861995523141171841,\quad14742071250861045970561,\quad
8166838661749297552005,\quad1651617539461264586881 .
$$

The four absolute raw coordinates are $17075970048,\ 5024835024,\ 22244218555,\ 468420000$. In all 125 fields every one of the six pairs passed its full test. The theorem controls all six norm products for the growing moving family. A proof that its five other pairs also pass the two common-factor cutoffs sufficiently often would extend the growing lower bound to $G_2(X)$. Even that would leave the required linear asymptotic $G_2(X)\sim X/(16\pi^2)$ open. [Census and field example](MovingPlaneCheck.json) · [Exact rank-two target](ResidualPlanes.md)

Run the following from this directory with Python and PARI/GP. The Lean file uses Lean 4.33.1 and the pinned Mathlib. The six checked declarations cover the norm difference, both sets of division identities, the section determinant and the lattice area inequalities. The field count and the passage between ideals and lattices are the written deductions above. [Runnable computation](check-moving-plane-sections.py) · [Standalone Activity draft](MovingPlaneActivity.txt)

~~~sh
python check-moving-plane-sections.py --gp gp
~~~

Syxtek (GitHub **Atlascassiel**), with Codex. The cubic correspondence uses work of Manjul Bhargava and Ila Varma. The counting inputs are due to Stanley Yao Xiao and to C. L. Stewart and Xiao. Earlier contributors to the registered Cohen–Lenstra problem include perturbedmuffin and xor2k. [Bhargava and Varma](https://arxiv.org/abs/1401.5875) · [Registered problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
