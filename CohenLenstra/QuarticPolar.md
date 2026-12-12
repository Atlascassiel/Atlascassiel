# A cubic map bounds the primes shared by four projections

I next [wrote the count using a product over primes and tested the difference between the two signs](DivisorCharacters.md#the-missing-constant-term).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**In the signed order-three count the product of the primes shared by all four projections can be cut at $B^{2+\eta}$, for any fixed small $\eta>0$.** The discarded terms save a power of $B$ in absolute value. Here $B$ is the fourth root of the discriminant scale. Before this cut the shared product could be as large as the determinant of order $B^3$.

Why this helps is that the exact multiplicity of the lines can now be counted with a pair of integers of size $O(B^{1+\eta/2})$ and one small residue. The cubic equation forces a unique line at every other prime. I also get a sign formula at 2 in terms of the cubic quotient.

The proof uses a cubic map on the eight entries of [the four projections](FourProjections.md#a-symmetric-equation). Applying the map twice gives the original entries times a common number. A separate quadratic count handles a zero multiplier. [Eight Lean declarations](QuarticPolar.lean) check polynomial and finite identities. The estimates here are written arguments for review. They build on [the lattice and divisor reduction](HesseFrequencies.md#the-remaining-signed-count) and the parametrization of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The signed asymptotic and the [full conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open.

## Setup and claim

Use the original smooth weights, the primary cuts, and the actual line multiplicities. For a primary tuple $q=(v,a,b,c)$ and frequency $w=(x,y,z)$ put
$$
\begin{aligned}
m&=abc-v^3=sr,\qquad
G=a x^3+b y^3+c z^3-3vxyz=jr,\\
D_x&=jbc-sx^3,\qquad D_y=jac-sy^3,\qquad D_z=jab-sz^3,\\
g&=\gcd(r,D_x,D_y,D_z).
\end{aligned}
\tag{1}
$$
Here $s$ is a bounded signed integer at fixed cuts, $r\asymp B^3$ is positive, squarefree and coprime to $6sv$. The integer $j$ is nonzero after the [exact-zero estimate](HesseFrequencies.md#an-estimate-for-exact-zeros). All three shifts are nonzero after the primary radical cut. For $p\mid r$ the multiplicity $\nu_p(w)$ counts lines with generator $(1,l,k)$ satisfying
$$
a l^3=b,\quad a k^3=c,\quad a l k=v,\qquad x+l y+k z=0\pmod p .
$$

Fix $0<\eta\le 1/100$, put $\epsilon=\eta/100$ and use [the four-projection cuts](FourProjections.md#what-can-be-removed) with exponent $\epsilon$. I claim that on this restricted sum we can remove both the zero multiplier defined below and
$$
g>B^{2+\eta}
\tag{2}
$$
at a further cost $O(B^{-3\eta})$ in the normalized sum of absolute values. The earlier cuts have their own exponents. The new claim concerns the additional deletions.

## The cubic map

For four entries each set
$$
A=(sa,sb,sc,j),\quad W=(sx,sy,sz,sv),\quad
d=\prod_i A_i,\quad u=\prod_i W_i,\quad t_i=A_i W_i^3.
$$
Write $e_2(t)=\sum_{i<k}t_i t_k$. Define
$$
Q=d+3u-\sum_i t_i,\qquad C=e_2(t)-3u(d+u).
$$
Then $Q=0$ by (1). The map $\Phi(A,W)=(P,U)$ is
$$
P_i=\prod_{k\ne i} A_k-W_i^3,\qquad
U_i=A_iW_i^2-\prod_{k\ne i} W_k .
$$
These are the derivatives of $Q$ in the $A_i$ coordinates and minus one third of the derivatives in the $W_i$ coordinates. In particular,
$$
P=(s^2D_x,s^2D_y,s^2D_z,s^3m).
$$
For arbitrary inputs let $(P',U')=\Phi(P,U)$. The polynomial identities are
$$
\begin{aligned}
Q(P,U)&=Q\big(3C+2(d+3u)Q-Q^2\big),\\
P'_i&=A_i\big(C+Q(d+t_i)\big),\\
U'_i&=W_i\big(C+Q(u+t_i)\big).
\end{aligned}
\tag{3}
$$
On the right $Q$ and $C$ are evaluated at $(A,W)$. These follow by expansion. See [image_equation, twice_A and twice_W](QuarticPolar.lean), with simultaneous permutations of the four pairs for the coordinate statements. In particular on our equation
$$
\boxed{Q(P,U)=0,\qquad \Phi(\Phi(A,W))=C(A,W)\,(A,W).}
\tag{4}
$$
For example $A=(-4,-4,-4,-2)$ and $W=(-3,-2,-1,-1)$ give $P=(-5,-24,-31,-63)$ and $U=(-34,-13,2,4)$. The multiplier is 1892.

## Which primes share the map

For $p\mid r$ let $H=(a x^2-vyz,b y^2-vxz,c z^2-vxy)$ modulo $p$. The [crossing calculation](HesseFrequencies.md#recognize-a-crossing-from-the-three-shifted-integers) gives
$$
p\mid g\quad\Longleftrightarrow\quad H=0.
$$
It uses $p\parallel m$ to pass from divisibility of two first derivatives to divisibility of the shifts. Here $U_1,U_2,U_3$ equal $s^3$ times the three entries of $H$ before reduction. Also $U_4=s^2(jv^2-sxyz)$. At a crossing with a zero coordinate, all three coordinates vanish and $p^2\mid j$ by $G=jr$. With no zero coordinate use $a x^3=vxyz$ and $s a x^3=jabc=jv^3$ modulo $p$. In both cases $p\mid U_4$. By squarefreeness,
$$
g=\gcd(r,P_1,P_2,P_3,P_4,U_1,U_2,U_3,U_4).
\tag{5}
$$
In particular the entire output of the cubic map can be divided by $g$.

## Counting the large common factors

The input height is $O(B^{1+\epsilon})$ and the output height is $O(B^{3+3\epsilon})$. First suppose $C\ne0$. Under (2) the integral pair $(P/g,U/g)$ solves the same equation by homogeneity, with four nonzero first coordinates and height
$$
M\ll B^{1-\eta+3\epsilon}.
$$
By [the balanced count](FourProjections.md#four-steps-and-their-costs) this gives at most $O(B^{4-4\eta+12\epsilon+o(1)})$ outputs. That estimate follows from [the auxiliary bound (2)](CubicDescent.md#the-auxiliary-count) with both sizes $M$, the auxiliary multiplier one, and arbitrarily small fixed $\nu>0$. It permits zeros among the last four entries.

Each output specifies the rational line of the input by applying $\Phi$ again. Indeed the result is $(C/g^3)(A,W)$, nonzero. There are only boundedly many inputs per such line. If $h$ divides all eight entries, then $h/\gcd(h,|s|)$ divides $a,b,c,v$, so its cube divides $m=sr$. Since $(s,r)=1$ and $r$ is squarefree, that cube divides $|s|$. Thus the common divisor is bounded at fixed cuts. Integer points on the line are signed multiples of its primitive generator. The choice of $s$ introduces at most a further bounded factor. This argument needs no bound on the number of possible values of $g$ per output.

### A zero multiplier

Suppose now $C=0$, without (2). From (4),
$$
U_i^3=\prod_{k\ne i}P_k .
$$
All $U_i$ are nonzero and $P_i/P_4=(U_4/U_i)^3$. At $p\mid r$ the valuation of $P_4=s^4 r$ is one. Every other $P_i$ has nonnegative valuation congruent to one modulo three, hence is divisible by $p$. Therefore $g=r$. By (5) write $P=rL$, $U=rV$ with all entries integral, nonzero and $O(B^{3\epsilon})$.

Fix $L,V$ and put $X_i=W_i V_i$. Two additional identities are
$$
e_2((W_i U_i)_i)=C+3uQ,\qquad
A_iP_i=Q+\sum_{k\ne i} W_k U_k .
$$
See [pair_sum and recover](QuarticPolar.lean). Thus $e_2(X)=0$ and $A_i L_i=\sum_{k\ne i}X_k$. Fix $X_1,X_2$ of size $O(B^{1+4\epsilon})$. The remaining coordinates satisfy
$$
(X_3+X_1+X_2)(X_4+X_1+X_2)=X_1^2+X_1X_2+X_2^2 .
$$
The right side is positive since all four $W_i$ are nonzero under the cuts. The divisor bound gives $B^{o(1)}$ choices, allowing signs. Each $X$ determines all $W_i$ and $A_i$ by the linear equations. Including the $O(B^{24\epsilon})$ choices of $L,V$ costs $O(B^{2+32\epsilon+o(1)})$ tuples in total.

In the signed count each tuple has absolute weight $O(B^{-4+o(1)})$ by the fixed cuts, uniform Fourier bounds and the multiplicity bound $3^{\omega(r)}=B^{o(1)}$, where $\omega$ counts distinct prime divisors. The two estimates prove the claim after (2).

## Exact multiplicity using one binary norm

Set $g_0=\gcd(g,|j|)$ and $g_1=g/g_0$. Write
$$
R(n)=\#\{(h,k)\in\mathbb Z^2:h^2+hk+k^2=n\},\quad
L(n)=\#\{l\bmod n:a l^3=b\bmod n\},
$$
with $L(1)=1$. Then
$$
\boxed{\prod_{p\mid r}\nu_p(w)=L(g_0)\,\frac{R(g_1)}6 .}
\tag{6}
$$
This formula holds before deleting large $g$, including when there is no admissible pattern.

* **Outside $g$.** The vector $H$ is nonzero. The identity
$$
a H_2 H_3-v H_1^2=m y^2z^2-a v x G
$$
and its cycles show that all its coordinates are units and that it spans an actual line. Indeed $\ell=H_2/H_1$, $k=H_3/H_1$ satisfy $a\ell k=v$ and the other two equations give the required cubes. Also $H\cdot w=G$. To see uniqueness, a permitted line has a perpendicular plane on which the cubic $G$ vanishes identically as a polynomial, by [the cubic factorization](HesseFrequencies.md#count-perpendicular-lines-without-searching-for-roots). At $w$ its nonzero gradient $3H$ must be normal to this plane.
* **At $g_0$.** By (1), $p\mid g$ and $p\mid j$ are equivalent together to $w=0\bmod p$. Thus $g_0=\gcd(r,x,y,z)$ and $g_0^2\mid j$. All allowed lines at this prime count. Their number is the number of roots of $a l^3=b$, since $k=v/(a l)$ is forced. Multiply by the Chinese remainder theorem.
* **At $g_1$.** All coordinates are units and the derivative vanishes. An actual generator before testing perpendicularity exists, using $l=x/y$ and $k=x/z$. The number perpendicular is two for $p\equiv1\bmod3$ and zero for $p\equiv2\bmod3$ by the same factorization. Equivalently, replace $l,k$ by $l\zeta,k\zeta^{-1}$ for each cube root of one. Perpendicularity says $1+\zeta+\zeta^{-1}=0$, which selects precisely the nontrivial roots.

For completeness, the last product is $R(g_1)/6$. Use $\mathbb Z[\omega]$ with $\omega^2+\omega+1=0$ and norm $\mathrm N(h-k\omega)=h^2+hk+k^2$. This ring is Euclidean by rounding the two coordinates in the basis $1,\omega$, since the squared distance after rounding is at most $3/4$. It has six units by the norm equation. For $p>3$ the reduction of the defining polynomial splits into distinct linear factors precisely when $p\equiv1\bmod3$. The two evaluation kernels then give two distinct ideals of index $p$. A generator of each has norm $p$ by the determinant of multiplication. Their product is $(p)$ by the Chinese remainder theorem. Otherwise $(p)$ is prime of norm $p^2$. Unique factorization and squarefreeness now give two choices at each split prime and no representation if an inert prime occurs.

On the retained range $g_0\le B^\epsilon$ since $g_0^2\mid j$ and the [radical bound](FourProjections.md#what-can-be-removed) controls the ratio of $|jbcxD_x|$ to its radical. Also
$$
|h|,|k|\le\sqrt{2g_1}\le \sqrt2 B^{1+\eta/2}.
$$
Thus one can replace the full product by a sum with two variables at essentially the original height and one residue modulo a small integer. This replaces only the line multiplicity. The primary cuts and the small-prime mark stay in place.

## The parity sign with the quotient retained

For $m$ odd use period four at 2 as in [the dyadic table](DyadicMarks.md#the-odd-determinant-table), with the same odd part of the period. We discuss the local factor of the Fourier weight at this period.

For $w$ with any odd entry, the factor is zero unless all entries are odd and exactly one of $a,b,c$ is odd. In the exceptional case permute pairs so $a$ is odd. Then $v$ is odd and
$$
\boxed{j\text{ is even},\qquad P_2^\vee(w)=-\frac{(-1)^{j/2}}{16}.}
\tag{7}
$$
Indeed $G$ is even by parity, so $j$ is even and $j\equiv rj=G\bmod4$. Also
$$
G+1\equiv y+z+va+b+c\bmod4
$$
by [odd_sign](QuarticPolar.lean), using $-3\equiv1$ and $x^3\equiv x$ on odd residues, likewise for $y,z$. Substitute this into [formula (6)](DyadicMarks.md#fourier-coefficients), whose sign exponent is $(1-va-b-c-2+y+z)/2$. It differs from $j/2$ by an odd integer.

For even $w=2w'$ use $j'=G(w')/r$, integral since $r$ is odd. Doubling the frequency preserves every actual line multiplicity. Form the shifts $D'_i$ using $j',w'$. For $h=w'\bmod2$ one has
$$
h\equiv j'(bc,ac,ab)-(D'_x,D'_y,D'_z)\pmod2 .
$$
Equation (5) in [the dyadic table](DyadicMarks.md#fourier-coefficients) applies. In the row with $v$ even all three coefficients are odd, so the local factor is exactly
$$
\tfrac12(-1)^{j'}\mathbf1_{2\mid D'_x,\ 2\mid D'_y,\ 2\mid D'_z}.
$$
Indeed the accepted parities are those of odd coordinate sum. Their transform is supported at 000 and 111, with opposite signs. In the other rows the quotient parity by itself is insufficient.

## Checks with the integer conditions

[Lean file](QuarticPolar.lean) · [Program](check-quartic-polar.py) · [Output](QuarticPolarCheck.json) · [Unposted draft](QuarticPolarActivity.txt)

Run **python -I -B check-quartic-polar.py**. The program checks (3) on all 390,625 inputs in $[-2,2]^8$, including 24,129 solutions of the quartic. It checks the zero-multiplier branch on an additional 3,312 examples from the quadratic cone. The line calculation uses $1\le v\le4$, $1\le |a|,|b|,|c|\le4$, $\|w\|_\infty\le4$. Remove the factors at 2, 3 and 5 from $|m|$, require squarefree $r>1$ coprime to $v$, and use only nonzero integral quotients. These tests apply the cubic equation and line conditions. They do not impose the large-height regularity or the real weights.

Direct enumeration and (6) agree on all 65,520 tuples, with 70,896 patterns after multiplicity. The sign check (7) covers 912 tuples. Here are additional examples with composite $r=91$, all using $q=(1,1,1,92)$.

| Frequency | $g_0$ | $g_1$ | Patterns |
|---|---:|---:|---:|
| $(1,1,92)$ | 1 | 91 | 4 |
| $(7,7,644)$ | 7 | 13 | 6 |
| $(91,91,91)$ | 91 | 1 | 9 |

For the even-frequency test, use the box above for $w'$ and keep odd $m$. The final columns sum $64P_2^\vee(2w')$ with exact line multiplicity, computed directly from the original discriminant and the 64 marking residues. This separates the three nonzero weights of $h$ without replacing the coefficients by independent uniform residues.

| Number of odd coordinates of $w'$ | Patterns with even $j'$ | Patterns with odd $j'$ | Sum for even $j'$ | Sum for odd $j'$ |
|---:|---:|---:|---:|---:|
| 0 | 4,824 | 0 | 118,272 | 0 |
| 1 | 9,864 | 9,168 | −133,824 | 2,688 |
| 2 | 6,792 | 6,624 | 4,608 | −29,568 |
| 3 | 960 | 2,640 | 3,456 | −15,552 |

## Remaining gap

In [the signed average (11)](HesseFrequencies.md#the-remaining-signed-count) one can now use (2) as an exclusion and (6) as an exact substitution. The sign in (7) suggests comparing the two residue classes of the quotient directly in the all-odd frequency sector. They must be counted with the norm representation, the remaining divisibilities and the smooth weight. The table does not show cancellation. Other parity sectors and the even determinants also remain. Even a proof of this moment at 3 would still leave the full distribution over all odd primes.
