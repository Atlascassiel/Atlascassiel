# What the local counts say about two independent 3-classes

I obtained $3/(4\pi^2)$ in two ways for **ordered** pairs of order-three marks. It is the product of the real and all prime-local factors for equal discriminants. It is also an actual limit for pairs of *different* discriminants separated by at most $X^{4/5}$ that agree modulo increasingly many prime squares. The open step is to prove this coefficient for two distinct marks at **exactly the same discriminant**. That step would establish the first two-generator moment at three in the Cohen–Lenstra problem. [Registered problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Exact pair count in ideal coordinates](CubicPairDivisorCount.md)

Write $m(d)=(3^{r_d}-1)/2$ at a negative fundamental discriminant $-d$, where $r_d$ is the class group's 3-rank. Set $m(d)=0$ elsewhere. Take $X<d\le2X$. The mean-density constants for marks and for fields per unit $d$ are $c_m=3/(2\pi^2)$ and $c_f=3/\pi^2$. The desired arithmetic statement is

$$
 \frac1X\sum_{X<d\le2X}m(d)(m(d)-1)\longrightarrow
 \frac{3}{4\pi^2}.
 \tag{1}
$$

Any ordered pair of distinct lines contributes four surjections to $C_3^2$, by choosing a sign for each of the two generators in the dual vector space. Thus (1) is equivalent to mean surjection count one. A mark is one inverse pair in one field. The nontrivial 3-torsion in a finite abelian group and the elementary abelian quotient have equal dimensions, so using lines in either space gives the same count.

## The discriminant of one integral cubic

For the cubic with coordinates $A,B,C,E$, use the signed reduced discriminant

$$
 D=(BC-AE)^2-4(B^2-AC)(C^2-BE).
$$

On the fundamental part of $\mathbb Z_p$, the image of uniform coefficient measure under $F\mapsto D(F)$ is a constant $b_p$ times ordinary additive measure. Write $\delta_p$ for the measure of that fundamental part. Both measures assign mass one to their full ambient spaces.

| Prime | Allowed signed discriminants | $\delta_p$ | $b_p$ |
| --- | --- | --- | --- |
| Odd $p$ | $p^2\nmid D$ | $1-p^{-2}$ | $1-p^{-2}$ |
| $2$ | $D=1\bmod4$ or $D=8,12\bmod16$ | $3/8$ | $3/2$ |

Here is a verification for odd primes. Multiplying $F(uU,V)$ by $u^{-1}$ with a $p$-adic unit $u$ preserves coefficient measure and multiplies $D$ by $u^2$. This acts transitively on each unit squareclass. The two unit squareclasses have equal coefficient mass. Indeed, when $A$ is a unit, $(a,J)=(B^2-AC,2aB-A(BC-AE))$ is uniform at fixed $A,B$, and $D=(J^2-4a^3)/A^2$. The sum of its quadratic character over $J\bmod p$ is $-1$ at each nonzero $a$ and $p-1$ at $a=0$. For $p\mid A$ and unit $B$, the derivative in $E$ is $4B^3\bmod p$, giving a uniform residue. For $p\mid A,B$, the discriminant vanishes modulo $p$.

At $v_p(D)=1$, some first derivative is a unit. In the unit-$A$ coordinates, $J$ is a unit, as $p\mid a,J$ would force $p^2\mid D$. For $p\mid A$ and unit $B$, use $E$ again. For $p\mid A,B$, fundamentality forces $C$ a unit and the derivative in $A$ is $4C^3\bmod p$. Consequently all valuation-one residues have the same fiber density by lifting each smooth zero modulo $p$. The total fundamental coefficient mass is $(1-p^{-2})^2$, of which $1/(p+1)$ is ramified. For example this ramified share follows by summing the three branches: the unit-$A$ contribution is $(1-1/p)(p-1)^2/p^3$, the unit-$B$ contribution with $p\mid A$ is $(1-1/p)^2/p^2$, and the common-$A,B$ contribution is also $(1-1/p)^2/p^2$. Dividing the unit and ramified masses by their respective additive measures gives $b_p$ in both cases. This includes $p=3$. [Coefficient coordinates and prime factors](CubicHessianDistribution.md)

At two each of the 24 fundamental residues $t\bmod64$ has precisely 393,216 preimages among $64^4$ coefficient vectors. This is an exact finite calculation. For each $A,B,C\bmod64$, set $a=B^2-AC$. For each $E\bmod64$ increment the bin

$$
 t=(BC)^2-4aC^2 + (4aB-2ABC)E + A^2E^2\bmod64.
$$

Thus each permitted residue has density $393216/64^3=3/2$ relative to uniform additive measure. Every fundamental residue fixes the valuation $v\le3$ and the odd part modulo 8. If two fundamental 2-adic integers agree modulo 64, their ratio is a unit congruent to 1 modulo 8, hence a square. The same unit action preserves measure and permutes all lifts among residues at each higher precision. This proves the density at every precision. [Reproducible exact count at 64 and independent odd-prime checks](check-cubic-hessian-local.py)

## Local factors for a prescribed difference

For an integer $\ell$, put $\sigma_p(\ell)=b_p^2$ times the measure of the $p$-adic $t$ such that $t,t+\ell$ are both fundamental locally. Equivalently, it is the limiting normalized count of two coefficient vectors satisfying $D_2-D_1=\ell\bmod p^n$ with both discriminants locally fundamental. At zero $\sigma_p(0)=\delta_p b_p^2$. The real density of one reduced representative per unit absolute discriminant is $v_\infty=\pi^2/24$. Consequently

$$
 v_\infty^2\prod_p\sigma_p(0)=
 v_\infty^2\left(\frac{1}{2\zeta(2)}\right)
             \left(\frac{2}{\zeta(2)}\right)^2
 =\frac{3}{4\pi^2}.
 \tag{2}
$$

The same calculation gives a full local prediction at each integer shift. Put $S=\{1,5,8,9,12,13\}\bmod16$ and $n_2(\ell)=|S\cap(S-\ell)|$. At odd $p$, the excluded discriminants occupy one residue modulo $p^2$ if $p^2\mid\ell$ and two otherwise. Therefore

$$
 \mathfrak C(\ell)=\frac{3}{4\pi^2}\frac{n_2(\ell)}6
 \prod_{\substack{p>2\\p^2\nmid\ell}}
 \left(1-\frac1{p^2-1}\right).
 \tag{3}
$$

At two, $n_2$ is 6 for $0\bmod16$, 5 for $4,12\bmod16$, 4 for $8\bmod16$, 2 at odd shifts, and zero for $2\bmod4$. In the last case the true field count vanishes as well. The product converges absolutely. Requiring $16\mid\ell$ and $p^2\mid\ell$ at all odd $p\le P$ puts (3) within $O(1/P)$ of (2), uniformly in $\ell$. Equations (2)–(3) compute local factors. A global lattice-point asymptotic for a fixed nonzero shift would require additional input.

## An unconditional average at shrinking relative separation

Fix $P\ge2$, write $q=64\prod_{3\le p\le P}p^2$, where the product is over primes, and put $f(q)=(3/8)\prod_{3\le p\le P}(1-p^{-2})$. Let $H=\lfloor X^{4/5}\rfloor$. Then

$$
 \lim_{X\to\infty}\frac{q}{XH}
 \sum_{X<d\le2X}m(d)
 \sum_{\substack{d<e\le d+H\\ e\equiv d\bmod q}}m(e)
 =\frac{c_m^2}{f(q)}.
 \tag{4}
$$

In particular the successive limit, first $X\to\infty$ and then $P\to\infty$, is $3/(4\pi^2)$. The outer discriminant lies in the original dyadic interval. The inner sum includes all its next $H$ integers, including those beyond $2X$. The shift is strictly positive throughout.

To prove (4), fix a residue $t$ for the *absolute* discriminant, with $-t$ locally fundamental at $p\mid q$. The preceding density calculation and compact exhaustion show that the leading coefficient for $m(d)$ in that residue is $c_m/[qf(q)]$. We also need control on an interval of length $H$. By Hasse's correspondence, $m(d)$ counts cubic fields of fundamental discriminant $-d$. Taniguchi and Thorne's Theorem 6.5 and their character decomposition (6.27) give, for this fixed progression, a summatory function of the form

$$
 \frac{c_m}{qf(q)}\,Y+k_{q,t}Y^{5/6}+O_{q,\epsilon}(Y^{18/23+\epsilon}).
$$

For a nonunit residue, take $r=\gcd(t,q)$, impose the appropriate local valuations at the primes of $q$, and apply character orthogonality to $D/r\bmod q/r$. At two the admissible ramification valuations and squareclasses are local specifications. There are finitely many terms at each fixed $q$. The theorem includes the secondary terms for the contributing characters. Only their order is used here. [Taniguchi and Thorne, §§6.4–6.6, especially Theorem 6.5](https://arxiv.org/pdf/1102.2914)

Subtract the two endpoint estimates. Uniformly for $X<d\le2X$, the inner sum is $c_m H/[qf(q)] + O_q(HX^{-1/6})+O_{q,\epsilon}(X^{18/23+\epsilon})$. Both errors are $o_q(H)$ since $18/23<4/5$. Multiply by $m(d)\ge0$ and sum. The total outer weight is $c_m X+o(X)$. This proves (4). The same argument allows any $X^{18/23+\eta}\le H\le X$ with fixed $\eta>0$. The limits impose no relation permitting $H=0$.

## A growing modulus in the same limit

For each sufficiently large $X$ choose the largest prime cutoff $P$ for which $q=64\prod_{3\le p\le P}p^2\le X^{1/200}$. Continue to use $H=\lfloor X^{4/5}\rfloor$. Then the positive-shift expression on the left of (4) equals

$$
 \frac{3}{4\pi^2}+O(1/\log X).
 \tag{5}
$$

Here the absolute length of the interval grows, its relative length tends to zero, and the number of imposed prime-square congruences tends to infinity in a single sequence.

To keep track of the uniform error, write $F_{q,t}(Y)=\sum_{d\le Y,\ d=t\bmod q}m(d)$ for an admissible absolute residue. Theorem 6.5 of Taniguchi and Thorne gives the preceding expansion with error $O_\epsilon(Y^{18/23+\epsilon}q^{20/23+\epsilon})$ for these moduli. In detail, the local conductor $N$ in their Theorem 6.5 is the product of $p^{\max(f_p+r_p,e_p)}$. Here $r_p=v_p(\gcd(t,q))$, $f_p$ is the conductor exponent of a primitive character modulo a divisor of $q/\gcd(t,q)$, and $e_p$ detects the specified cubic algebra. Thus $f_p+r_p\le v_p(q)$. At $p>3$ an unramified cubic algebra is identified by its factorization type modulo $p$. A discriminant of valuation one gives a linear factor and a ramified quadratic algebra, whose type is determined by the squareclass of $D/p\bmod p$. Valuation one also forces maximality. Both specifications are detected modulo $p^2$. At two and three the finitely many local types have bounded conductors. Hence $N\ll q$. Each odd tame prime offers at most five algebras. Splitting into full local specifications costs $O_\epsilon(q^\epsilon)$. The character orthogonality sum is divided by its number of characters. These bounds give the stated uniform error for every admissible $t$. [Taniguchi and Thorne, conductor after (6.27) and Theorem 6.5](https://arxiv.org/pdf/1102.2914)

The secondary coefficient satisfies $|k_{q,t}|\ll_\epsilon q^{2/3+\epsilon}$ uniformly. Evaluate the expansion at $Y=q^4$, use $0\le F_{q,t}(Y)\le\sum_{d\le Y}m(d)\ll Y$ and divide by $Y^{5/6}$. Both the trivial bound and the progression error give the stated exponent. Subtracting endpoints and multiplying by $q/H$ now bounds the two errors in the normalized inner sum by

$$
 O_\epsilon\!\left(q^{5/3+\epsilon}X^{-1/6}
       +q^{43/23+\epsilon}X^{18/23+\epsilon}/H\right).
$$

At $q\le X^{1/200}$ these save the powers $19/120$ and $37/4600$, up to arbitrary $\epsilon$. The outer sum divided by $X$ is $c_m+O(X^{-1/6})$ by the ordinary cubic-field estimate. Finally the prime number theorem gives $\log q=(2+o(1))P$ and the next prime is $(1+o(1))P$, so $P\asymp\log X$. Replacing $f(q)$ by $c_f$ costs $O(\sum_{p>P}p^{-2})=O(1/\log X)$. This proves (5). [Ordinary cubic-field estimate for fundamental discriminants, Theorem 1.2](https://arxiv.org/pdf/2107.12819)

## What is still needed at exact equality

Equation (1) counts distinct marks in the same field. Including the very same mark twice would add $c_m X+o(X)$, the same order as the proposed answer. The positive-shift averages in (4) and (5) cannot see that term. They give neither a lower bound nor an upper bound of the required size for (1). An equivalent target is the exact variance $\sum_{X<d\le2X,\,-d\ {\rm fund.}}(m(d)-1/2)^2\sim(c_f/2)X$, using $m(m-1)=(m-1/2)^2-1/4$. The full conjecture asks for the frequency of every prescribed odd-primary group and would require further information even after (1).

### An error measured for each field in the original sample

Keep the growing $q$ and $H$ from (5). For every fundamental $-d$ in the interval, let $\eta_d$ be the arithmetic mean of $m(e)$ over fundamental $-e$ with $d<e\le d+H$ and $e=d\bmod q$. For each $\epsilon>0$, uniformly in the starting field,

$$
 \eta_d=\frac12+O_\epsilon(X^{-\gamma+\epsilon}),\qquad \gamma=37/4600 .
 \tag{6}
$$

The normalization by the actual number of nearby fields cancels the finite Euler product, so (6) has a power saving. To verify the denominator, fix an admissible residue $t\bmod q$ for the absolute discriminant. The congruence already enforces the local tests at $p\mid q$. Use the Möbius sum over $k^2\mid e$ with $(k,q)=1$ for every remaining prime. For $e\le Y$, each $k\le\sqrt Y$ contributes $Y/(qk^2)+O(1)$ before its Möbius weight. Extending the leading sum to infinity gives

$$
 \#\{e\le Y:e=t\bmod q,\ -e\text{ fundamental}\}
 =\frac{c_f}{qf(q)}Y+O(\sqrt Y).
$$

The error is uniform in $q,t$. On the interval of length $H$, the denominator is positive for large $X$, with relative error $O(q\sqrt X/H)$. The numerator estimate used for (5) has relative error $O_\epsilon(X^{-\gamma+\epsilon})$. Their ratio gives (6). For example, conditioning the choice of the **first** field on any of its class-group properties leaves this bound valid for each starting field.

This gives two exact targets using only comparisons with other fields. Let $N$ count fundamental discriminants in the original dyadic interval and $P_0(X)$ denote the fraction with trivial 3-Sylow group. In both sums below average only over those $N$ starting fields. Then

$$
 \begin{aligned}
 \frac1N\sum_d|m(d)-\eta_d|
     &= P_0(X)+O_\epsilon(X^{-\gamma+\epsilon}),\\
 \frac1N\sum_d(m(d)-\eta_d)^2
     &=\frac14+\frac1N\sum_d m(d)(m(d)-1)
                  +O_\epsilon(X^{-\gamma+\epsilon}).
 \end{aligned}
 \tag{7}
$$

Indeed $|m-1/2|=m-1/2+1_{\{m=0\}}$ for every nonnegative integer $m$, and the mean of $m$ is $1/2+O(X^{-1/6})$. For the square, put $z_d=\eta_d-1/2$. The difference from $(m(d)-1/2)^2$ is $z_d^2-2z_d(m(d)-1/2)$. The uniform bound on $z_d$ and the bounded first absolute moment of $m(d)-1/2$ control its mean. This argument requires no bound for the mean of $m(d)^2$. The first limit required in (7) for the trivial-group case is $\prod_{i\ge1}(1-3^{-i})$. The squared limit required for the two-generator moment is $1/2$. Neither limit follows from (6). [Exact error identities in Lean](CubicNeighborErrors.lean) · [Integer checks with actual neighboring fields](check-cubic-collision-windows.py)

For the registry's exact ordering $d\le X$, give each field its own width $\lfloor d^{4/5}\rfloor$ and modulus $q(d)$ from (5). Assign $1/2$ when a small field has no defined modulus or no neighbors. The same endpoint estimate at $Y=d$ gives an error $O_\epsilon(d^{-\gamma+\epsilon})$ from $1/2$. Summing this bound times $1+m(d)$ over dyadic intervals costs $O_\epsilon(X^{1-\gamma+\epsilon})$, because the first moment in each interval is $O(Y)$ at scale $Y$. Thus (7) holds with its stated rate for the cumulative sample as well. This identifies the trivial-group case of the original limit with the mean absolute error at these explicit varying windows.

There is a concrete obstruction to deducing (1) from (6) alone. On the very same fundamental discriminants, independently attach artificial ranks in either of two ways. In the first model, give ranks zero and one probability $1/2$ each. In the second, give rank two probability $1/8$ and rank zero probability $7/8$. The mark count $(3^r-1)/2$ has mean $1/2$ in both. The corresponding trivial frequencies are $1/2$ and $7/8$, and the ordered-pair means are zero and $3/2$. Both models satisfy (6) almost surely with a stronger uniform error. Each neighboring set has $\gg X^{4/5-1/200}$ members. For bounded independent marks, Hoeffding's inequality bounds the probability of any one mean deviating by $X^{-1/4}$ by $2\exp(-cX^{4/5-1/200-1/2})$. Summing over all starting fields and integer cutoffs still gives a convergent series. The Borel–Cantelli lemma and the strong law give the assertions. These artificial ranks show precisely which inference fails. The open proof must use arithmetic linking different cubic forms **in one field**.

In $250000<d\le500000$ the exact enumeration gave 76,005 fields, 32,928 marks and 9,960 **ordered distinct** pairs at equal discriminant. With $H=20,813$, there were 469,720 positive-shift marked pairs agreeing modulo 576. In two smaller intervals the program matched direct loops over every permitted shift, as well as independent PARI counts at equal discriminants. These finite counts test the identities and the multiplicity conventions. [Integer enumeration and checks](check-cubic-collision-windows.py) · [Independent ideal-class comparison](check-cubic-hessian.gp)

The two integer error comparisons used in (7) passed in 168,908 nonempty field windows at moduli 16 and 576. The program counted 112 empty windows separately at the smallest cutoff. The three error lemmas in Lean concern the algebraic identities and bounds. The uniform arithmetic estimates use the papers and arguments above.
