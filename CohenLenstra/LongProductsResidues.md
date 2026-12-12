# The local calculation for longer products of primes

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

This supplies the local estimates for [the full weighted count through $B^{2-\eta}$](LongProducts.md). The useful separation is between a single term of period $p$ carrying a cubic character and errors of total mass $O(p^{-2})$. We also need information about **where** those errors occur when the four primary integers are fixed.

Use [Carlo Pagano's Part II, Sections 3 and 5](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), with Cogentic and Aletheia 2, and the notation of the [seven-integer reconstruction](RankTwoReconstruction.md#the-integer-test). Write $b_0=(v,a,b,c)$ for the primary tuple, $n=(x,y,z)$ for the auxiliary triple, and

$$
m=abc-v^3,\qquad A_i=q_i n_jn_k-v n_i^2,\qquad
Y_i=A_i/m,\qquad D=F/m^4,
$$

where $q=(a,b,c)$, the row indices are $2,3,4$, and $F$ is the signed discriminant numerator. Here $p>3$ is prime. All local averages are with respect to probability Haar measure on the corresponding integral coordinates. An expectation over $n$ alone holds $b_0$ fixed.

## Separate the local weight

Write $e=\mathrm{ord}_p(m)$ and let $W_p$ be $p^{2e}$ if the core tests pass, zero otherwise. The tests are that $Y_i,D$ are integral at $p$, $p^2\nmid D$, and whenever $p\mid Y_i$ we have $p\mid q_i$ exactly when $p\mid D$, with $\mathrm{ord}_p(Y_i)=1$ in the ramified case. The three middle coefficients have been integrated out. Their exact integer counts return in the [main proof](LongProducts.md). As in the [periodic extension](DeterminantSieve.md#local-estimates-used-in-the-proof), zero numerators can be tested by the same divisibility predicates on a fixed stratum. All integer sums with the real weight exclude zero denominators and zero norms.

Let $I_p$ require $p\nmid x$ and all three $A_i=0\bmod p$. Define

$$
\begin{aligned}
U_p&=\mathbf1_{p\mid m,\ p\nmid v}
  \left(\frac{p^3}{p-1}\mathbf1_{I_p}-1\right),\\
V_p&=\mathbf1_{e\le1}W_p-1-U_p,\qquad
H_{p,j}=\mathbf1_{e=j}W_p\quad(j\ge2).
\end{aligned}
$$

Thus $W_p=1+U_p+V_p+\sum_{j\ge2}H_{p,j}$. Their periods divide $p,p^8,p^{4j+4}$ for $U,V,H_j$, respectively. This uses the integral numerator tests after the valuation of $m$ is known. For $V$ it suffices to detect $p^2\mid m$ before testing the two lower exponents.

Let $\rho_p(t)$ be the number of cube roots of a unit $t$ modulo $p$. On $p\mid m$, $p\nmid v$ the points of $I_p$ are
$$
(x,y,z)=x(1,\lambda,v/(a\lambda)),\qquad
x\ne0,\qquad \lambda^3=b/a.
$$
Indeed any solution with one zero coordinate must have all three zero. Otherwise division of the first two equations gives the displayed identities and $abc=v^3$ gives the third equation. Consequently

$$
\mathbb E_n U_p=\Delta_p(b_0)
=\mathbf1_{p\mid m,\ p\nmid v}\,(\rho_p(b/a)-1).
$$
Here and below a formula on the indicated unit locus is extended by zero elsewhere. This is exactly the factor in the [primary Fourier calculation](CubicResidueFourier.md#the-local-directions). It has mean zero, since for each $v,a,b$ with nonzero residues there is one $c=v^3/(ab)$, and $\rho_p$ has mean one over units.

I will prove
$$
\mathbb E|U_p|\ll 1/p,\qquad
\mathbb E|V_p|+\sum_{j\ge2}\mathbb E H_{p,j}\ll 1/p^2.
$$
For the estimates with many primes we use the following more precise bounds. Each nonnegative majorant below is either a function of $n\bmod p$ or such a function with a further restriction on one **lifting digit**. Given $n\bmod p$, this digit is one coordinate of the vector $h$ in $n=n_0+p h\bmod p^2$. Holding the other two digits fixed, the extra restriction allows at most four values in that coordinate. The choice of coordinate may depend on $n_0$.

| Case for $\lvert V_p\rvert$ | Mean over $n\bmod p$ of ordinary majorants | Mean of majorants requiring one more digit, before that digit is tested |
|---|---:|---:|
| $p\nmid mvabc$ | $O(p^{-2})$ | $O(p^{-1})$ |
| $e=0$, $p\mid vabc$ | $O(p^{-1})$ | 0 |
| $e=1$, $p\nmid v$ | $O(p^{-1})$ | $O(1)$ |
| $e\ge2$, or $e=1$ and $p\mid v$ | $O(1)$ | 0 |

In every row the majorant is a sum of a bounded number of terms. In addition $|U_p|$ has an ordinary majorant of mean $O(\mathbf1_{p\mid m})$. When $e=1$, $W_p$ itself has a majorant depending only on $n\bmod p$ of mean $O(1)$. These last two statements follow from the direction count and the exceptional chart below.

## When the determinant is a unit

Now $V_p$ equals minus the indicator of core failure. If $p\mid vabc$, failure implies $F A_2 A_3 A_4=0\bmod p$. Each factor is a nonzero polynomial in $n$. For $v=0\bmod p$ the three $q_i$ are units and $F$ contains $x^6b^2c^2$. For $abc=0\bmod p$, $v$ is a unit and $F$ contains $-3v^4 x^2y^2z^2$. This gives an ordinary bound of mean $O(1/p)$.

Suppose now that $vabc$ is a unit. Apart from $p^2\mid F$, failure requires $p\mid F$ and some $A_i=0\bmod p$. Then $D=Y_i=0\bmod p$. The norm identity $w_i^2-Dq_i^2=4Y_i^3$ first gives $w_i=0\bmod p$, and $v w_i=2Y_i n_i+u q_i$ gives $u=0\bmod p$. The trace row
$$
n_i q_i u=v^2Y_i^2-n_i^2Y_i-q_i^2Y_jY_k
$$
forces $Y_jY_k=0\bmod p$. The identities hold over the local field before reduction, with all displayed quantities integral since $m,v$ are units. Thus at least two quadratics vanish. This gives $O(p)$ triples modulo $p$. For example, if $A_2=A_3=0$, a zero $x$ forces $y=0$. Otherwise $y,z$ are units, $y/x$ satisfies the cubic above and $z$ is determined. The other choices follow by permutation.

For $p^2\mid F$, first test the degree-six equation $F=0\bmod p$. The singular part has $O(p)$ triples. In fact even $F=F_x=0$ has this bound. In $x$ the leading coefficient of $F$ is the unit $(bc)^2$. The resultant of $F,F_x$ in $x$ is a nonzero polynomial of bounded degree in $y,z$. To check it, specialize to $y=1,z=0$ and put $T=x^3$. Then
$$
G(T)=(bcT+ac)^2-4mcT,\qquad
(G'(T)/2)^2-(bc)^2G(T)=-4c^2mv^3.
$$
The right side is a unit and $G(0)\ne0$, so $G(x^3)$ has only simple roots even over the algebraic closure. The resultant can vanish at only $O(p)$ pairs, with at most six choices of $x$ per pair. The remaining roots of $F$ have some nonzero partial derivative. Expanding modulo $p^2$ fixes one lifting digit after the other two are fixed. This proves the first two rows of the table.

## Exactly one determinant factor, with unit primary coordinates

Suppose $e=1$ and $p\nmid v$. A nonzero contribution from $W_p$ requires the zero triple or a direction of $I_p$ modulo $p$. At the zero triple use $p^2$ as an ordinary bound, of mean $1/p$. On $I_p$ the discrepancy between $p^2$ and $p^3/(p-1)$ costs $p^2/(p-1)$ per triple, also of mean $O(1/p)$.

For these directions $Y_i$ are integral at $p$. The trace row gives integral $u$ since $n_i q_i$ is a unit. Then $v^2D=u^2-4Y_2Y_3Y_4$ gives integral $D$. Failure therefore requires at least one $Y_i$ or $D$ to vanish modulo $p$. These four conditions can all be bounded by testing one lifting digit.

Fix a direction and vary the lift of $x$ by $mx t$, which runs over its $p$ lifts modulo $p^2$ as $t$ runs over the residue field. Keep $y,z$ fixed. If the original values of $(Y_2,Y_3,Y_4)$ modulo $p$ are $(A,B,C)$, the new values are
$$
(A-2v x^2t,\quad B+v y^2t,\quad C+v z^2t).
$$
All slopes are units. Each zero condition thus removes at most one choice. The coefficient of $t^2$ in $x a u$ is
$$
4v^4 x^4-a^2v^2y^2z^2=3v^4x^4
$$
because $a y z=v x^2\bmod p$. Hence the coefficient of $t^4$ in $v^2(xa)^2 D$ is $9v^8x^8$, a unit. The product of the three norms has degree at most three and cannot cancel this coefficient. There are at most four choices for $D=0\bmod p$. Use $p^2\mathbf1_{I_p}$ with each of the four restrictions as the additional majorants. Their total mean before the extra digit is bounded. This proves the third row.

## The shared prime and higher determinant powers

For $e=1$ and $p\mid v$, exactly one $q_i$ has valuation one and the other two are units. By permutation write $v=pV$, $a=pA$. The quadratic conditions imply $xz=xy=0\bmod p$. If $x$ is a unit this leaves only $y=z=0$. Otherwise put $x=pX_0$. Direct expansion gives
$$
F(pV,pA,b,c,pX_0,y,z)/p^2\equiv A^2(cy^3-bz^3)^2\pmod p .
$$
Integrality of $D$ forces $p^4\mid F$, and hence $cy^3=bz^3\bmod p$. This gives $O(p)$ possible triples modulo $p$ in both cases together. So $p^2$ times this indicator majorizes $W_p$ with bounded mean, and adding one bounds $|V_p|$. Finally if $e\ge2$, use $|V_p|\le1+|U_p|$. This proves the last row.

Over primary coordinates the probability of $p\mid m$ is $O(1/p)$. That of $p\mid m$ together with $p\mid v$ is $O(1/p^2)$ since $p\mid abc$ too. The probability of $p^2\mid m$ is $O(1/p^2)$ as well. Off the last shared-prime case we can solve uniquely for $c$ modulo $p^2$ at fixed unit $v,a,b$. The table, including the factor $O(1/p)$ for each required lifting digit, now gives $\mathbb E|V_p|\ll p^{-2}$. The direction count gives the asserted bound on $U_p$.

Here is where the exact local mass saves a separate classification at every higher power. By the [local integral](RankTwoMass.md#the-finite-primes), $\mathbb E W_p=(1-p^{-2})^4$. Since $\mathbb E U_p=0$,
$$
0\le\sum_{j\ge2}\mathbb E H_{p,j}=(1-p^{-2})^4-1-\mathbb E V_p\ll p^{-2}.
$$
This uses positivity only for the high powers. It does not establish independence of prime tests on an integer box.

## Two bounds for large middle-coefficient moduli

For a single row put $G_i=\gcd(v,|q_i|)$. It divides $m$. For $k\ge1$, if $p^k\mid Y_i$ in the local sense, then $p^k\mid A_i/G_i$. The latter condition has probability at most $2(k+1)p^{-k/2}$ over $n\bmod p^k$. In fact, when $q_i/G_i$ is a unit, fix $n_i,n_j$ and solve the linear congruence for $n_k$. Averaging over the truncated valuation of $n_j$ gives at most $(k+1)p^{-k}$. When only $v/G_i$ is a unit it suffices to solve a square congruence in $n_i$. A nonzero right side of valuation $2r<k$ gives at most $2p^r$ roots for odd $p$, and the zero right side gives $p^{\lfloor k/2\rfloor}$. At 2 the unit congruence has at most four roots, giving the stated bound after allowing the factor $2(k+1)$.

There is an improved version in the case $e=1$, $p\nmid v$, $p>3$. Let $K_p=p^2$ times the indicator of the zero triple and the nonzero directions together. Then
$$
\mathbb E_n\left[K_p\mathbf1_{p^k\mid Y_i}\right]\ll(k+1)p^{-k},\qquad k\ge1.
$$
On a direction the linear coefficient $q_i n_j$ of $n_k$ is a unit. The first digit already solves $A_i=0\bmod p$. The next $k$ digits have probability $p^{-k}$ of solving $A_i=0\bmod p^{k+1}$. At the zero triple the weighted cost of the first digit is $1/p$. Write $n=p n'$ and apply the linear bound to $A_i(n')=0\bmod p^{k-1}$. These estimates use only $k+1$ digits of the auxiliary coordinates.

## Verification and scope

[Lean certificates](LongProducts.lean) verify the slice identity, the rescaling and its specialization at zero, and the trace polynomial for a changed lift. All four identities hold over arbitrary commutative rings. The point counts, inequalities and analytic estimates in these notes are written proofs.

Run **python -I -B check-long-products.py** in this directory. The [program](check-long-products.py) uses only integer and rational arithmetic. At 5 and 7 it checks every residue of the primary units in each of the first and third rows. In the third row it chooses one lift to determinant valuation one for each primary residue and checks every lift of every nonzero direction. It also checks the exceptional chart with $p\mid v,a$ at each prime. [Full output](LongProductsCheck.json)

| Check | At 5 | At 7 |
|---|---:|---:|
| Ordinary triples with fixed primary residues, including nonroots | 24,000 | 370,440 |
| Nonsingular root lines where exactly one digit gives $p^2\mid F$ | 2,304 | 34,992 |
| Nonzero directions over the primary residues | 256 | 1,296 |
| All lifted triples on those directions | 32,000 | 444,528 |
| Exceptional lifts with $x=0\bmod p$ | 40,000 | 518,616 |

These finite tests verify the implementation in the listed ranges. The proof for all larger primes uses the identities and degree bounds above.
