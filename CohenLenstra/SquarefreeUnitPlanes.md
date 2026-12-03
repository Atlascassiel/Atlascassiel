# Distinct quadratic fields with a fundamental unit of prescribed trace

For every $\epsilon>0$ and every sufficiently large $X$, **at least a constant times $X^{1/3-\epsilon}$ distinct imaginary quadratic fields** in $X/2<|D|\le X$ have a genuine unramified $C_3\times C_3$ extension of the following kind. In the real mirror the two generating Kummer classes are its fundamental unit and a class coming from a nonprincipal ideal. Three is inert there. Its fundamental discriminant is exactly $d=B^2-4$, and its fundamental unit is $(B+\sqrt d)/2$. The same lower bound for distinct quadratic fields holds in a second family in which the unit passes the test at three and a nonprincipal ideal class obstructs the rank jump. Each assertion counts a given quadratic field only once.

In the explicit prime range $q\le X^{1/6}$ used below, the number of distinct fields in each of these two families is at most $O(X^{1/3}/\log X)$. Thus each family has growth exponent exactly $1/3$. At the fixed auxiliary prime seven, a narrower progression in each family even has an asymptotic $C_kX^{1/4}$ with a positive, explicit constant. The full conjecture still requires a linear-scale mean. [The two classes, their local tests and the open moment](RealUnitPlanes.md)

## The parameter and its trace

Use $k=1$ for the obstruction and $k=3$ for the unramified plane. Require $q\equiv7\pmod{15}$ and, when $k=3$, $q\equiv7\pmod{31}$. At the fixed primes impose $t\equiv67\pmod{90}$ for $k=1$ and $t\equiv163\pmod{8370}$ for $k=3$. At $q$ require $t^2+t+1\equiv0$. Also require $\gcd(t,q^2-k^2)=1$. Take $b=q(t-1)/k$ and

$$ B=\frac{k(t^2+t+1)}q-b,\qquad u=\frac{B+\sqrt{B^2-4}}2,\qquad \alpha=u+b. $$

The preceding construction proves the ideal and local conditions for $u,\alpha$. Here we impose squarefreeness of $B^2-4$ and count distinct traces. The two odd integers $B-2$ and $B+2$ are coprime because $t$ and $q$ are odd and $B$ is odd. Their product, if squarefree, is $5\bmod8$ and equals the real *field* discriminant. The paired imaginary discriminant is $D=-3(B^2-4)$. [Proof of the class-field assertions](RealUnitPlanes.md#two-classes-with-a-prescribed-local-behavior)

For $B\ge5$ and squarefree $d=B^2-4$, the constructed unit $u$ is fundamental. For a unit $\eta>1$ write $|\eta-\bar\eta|=v\sqrt d$ with $v$ a positive integer. At norm $+1$ the smallest possible $v$ is attained by $u$, and $\eta-\eta^{-1}$ increases with $\eta$. At norm $-1$, an $\eta<u$ would give $v\sqrt d=\eta+\eta^{-1}<u+u^{-1}=B$. This forces $v=1$ and $(\operatorname{Tr}\eta)^2=d-4=B^2-8$, strictly between $(B-1)^2$ and $B^2$. Thus the regulator is $\log u=\tfrac12\log d+O(1/d)$ in both families.

## A uniform bound for a norm equation

Let $Y\ge2$. Suppose $c\ne0$, $m\ge1$, and $|c|,m,|a|,|z|$ are bounded by a fixed power of $Y$. For fixed $c,m$, the number of solutions of $a^2-mz^2=c$ in that range is $O_\epsilon(Y^\epsilon)$. If $m$ is a square, factor the difference of squares and count divisors of $|c|$. Otherwise the algebraic integer $a+z\sqrt m$ generates an ideal of norm $|c|$ in the real quadratic field $\mathbf Q(\sqrt m)$. There are at most $\tau(|c|)$ such ideals. At a split prime there are $e+1$ choices for norm $p^e$, and a ramified or inert prime gives at most one. Two generators of the same norm and ideal differ by a norm-one unit. After fixing the sign of the first embedding, their ratios form a sequence with multiplicative spacing at least $(3+\sqrt5)/2$. Both embeddings are bounded by a fixed power of $Y$, and their product has absolute value at least one. Hence each ideal gives $O(\log Y)$ generators. The divisor bound proves the assertion uniformly in $m,c$.

Define

$$ A_q=2k^2t+k^2-q^2,\qquad \Delta_q=q^4-6k^2q^2-3k^4. $$

Completing the square gives $A_q^2-4k^3qB=\Delta_q$. Replacing $B$ by $B-2$ and $B+2$ gives respective right sides $(q-k)^3(q+3k)$ and $(q+k)^3(q-3k)$. They are nonzero for the growing primes. [Checked identities](SquarefreeUnitPlanes.lean)

## Many squarefree values with a growing prime

Put $Y=\sqrt X$, fix $0<\eta<1/3$, and choose eligible primes $Q\le q\le2Q$ with $Q=Y^{1/3-\eta}$. Restrict $B$ to the interval defined by $X/2<3(B^2-4)\le X$. Its endpoints and length are of order $Y$. On the positive increasing branch of the quadratic $B(t)$, the corresponding $t$ interval has length comparable to $\sqrt{qY}$. Indeed $q^3=o(Y)$, so $t\asymp\sqrt{qY}$ and $dB/dt\asymp\sqrt{Y/q}$. Choose one of the two nontrivial cube roots modulo $q$ as the residue of $t$. Combine it with the fixed residue modulo $m=90$ or $8370$. In $t=t_*+mqn$ the integer $n$ now ranges over an interval of length $L\asymp\sqrt{Y/q}$.

First handle primes $p\nmid mq$ dividing $(q^2-k^2)(q^2-9k^2)$. In the residue of $t$ modulo each of them remove the roots of $B(t)^2-4$. Also remove zero if $p\mid q^2-k^2$. At most five residues are removed at any such $p$, and $p\ge7$. Let $\delta_q$ be the product of the surviving proportions. Inclusion and exclusion gives $L\delta_q+O_\epsilon(q^\epsilon)$ remaining integers. Indeed the absolute error is at most $6^{\omega((q^2-k^2)(q^2-9k^2))}$. Also $\delta_q\gg_\epsilon q^{-\epsilon}$, since each factor is at least $2/7$ and the product inside $\omega$ has polynomial size in $q$. The same count on any one additional residue modulo $p^2$, for a prime independent of these conditions, is $L\delta_q/p^2+O_\epsilon(q^\epsilon)$. This enforces the required coprimality. At the primes dividing $m$ the fixed residues already give a unit $t$ and $p\nmid B^2-4$.

At each other prime $p\ne q$, there are at most four roots of $B^2-4\bmod p^2$. The two quadratics have distinct simple roots whenever they have roots modulo $p$, by the displayed discriminants $(q-k)^3(q+3k)$ and $(q+k)^3(q-3k)$. At $p=q$ the function $B(t_*+mqn)$ is affine with invertible slope modulo $q$, since $2t_*+1$ is nonzero there. Each root lifts uniquely modulo $q^2$. There are two bad residues there. For $p\le P=Y^{1/3}$ the union bound now removes at most

$$ L\delta_q\sum_{n\ge7}\frac4{n^2}+O_\epsilon(Pq^\epsilon). $$

The series is below $2/3$. For $p>P$ write $B\pm2=hp^2$. There are $O(Y/P^2)$ possible positive integers $h$. For each $h$, the corresponding equation for $A_q,p$ is a norm equation with $m'=4k^3qh$ and one of the two fixed nonzero right sides above. Its variables and coefficients have polynomial size in $Y$. The uniform lemma bounds the total loss at large primes by $O_\epsilon(Y^{1/3+\epsilon})$. Since $L\asymp Y^{1/3+\eta/2}$, a sufficiently small $\epsilon$ relative to $\eta$ leaves $\gg_\epsilon Lq^{-\epsilon}$ squarefree values per prime.

The prime number theorem in the fixed progression gives $\gg Q/\log Q$ primes. Hence there are $\gg_{\eta,\epsilon}Y^{2/3-\eta/2-\epsilon}$ surviving pairs for arbitrarily small $\epsilon>0$. The exact class counts still require distinguishing repeated traces.

## Counting each quadratic field once

For a fixed $q$, the positive branch is strictly increasing. If two distinct primes $p,q$ give the same $B$, their parameters satisfy

$$ (qA_p)^2-pqA_q^2=q(q\Delta_p-p\Delta_q). $$

The right side is nonzero for large $p,q$. Its inner factor is

$$ (p-q)\bigl[pq(p^2+pq+q^2-6k^2)+3k^4\bigr]. $$

All coefficients and variables again have polynomial size in $Y$. The uniform norm bound gives $O_\epsilon(Y^\epsilon)$ coincident pairs for each fixed pair of primes, and $O_\epsilon(Y^{2/3-2\eta+\epsilon})$ altogether. This is smaller than the number of surviving parameters for sufficiently small $\epsilon$ relative to $\eta$. Subtracting the coincident pairs leaves the asserted number of distinct traces. Each squarefree trace discriminant determines $B>0$ uniquely. Taking $\eta$ arbitrarily small gives $\gg_\epsilon X^{1/3-\epsilon}$ distinct fields in the stated half-interval.

Conversely, for all $q\le Y^{1/3}$ and $B\asymp Y$, the quadratic formula gives $t=O_k(q^2+\sqrt{qY})=O_k(\sqrt{qY})$. There are at most two residues for $t\bmod q$. Thus the number of parameter pairs is $O(\sum_{q\le Y^{1/3},\,q\ {\rm prime}}(1+\sqrt{Y/q}))=O(Y^{2/3}/\log Y)$ by partial summation. This proves the upper bound within the specified prime range.

## Exact constants for the fixed-prime families

For $k=1$ take $t=67+630n$. For $k=3$ take $t=163+58590n$. Here $n\ge0$ and $q=7$. Write $M$ for the indicated step and put $F_k(n)=B(t)^2-4$. Both quartics are integral and squarefree as polynomials over $\mathbf Q$. For $k=1$ the numerator factors of $B-2,B+2$ are $t^2-48t+36$ and $t^2-48t+64$, with denominator seven. For $k=3$ the two numerators are $(t-4)(9t-4)$ and $9t^2-40t+100$, with denominator 21.

Let $\rho_k(p^2)$ be the number of $n\bmod p^2$ with $p^2\mid F_k(n)$. It is zero for $p=2,3,5$, and also for $p=31$ when $k=3$. It is two at seven because $B$ permutes residues modulo 49 in these progressions. For all other primes the Legendre symbol $(a/p)$ is $+1$ for a nonzero square and $-1$ for a nonsquare. The quadratic discriminants and simple root lifting give

$$ \rho_1(p^2)=2+(15/p)+(2/p),\qquad \rho_3(p^2)=3+(-5/p). $$

Write $\delta_k=\prod_p(1-\rho_k(p^2)/p^2)$. This positive product is the natural density of the squarefree values. For a direct proof, count $n<N$ at finitely many primes by the Chinese remainder theorem. Here $B=O(N^2)$. The norm argument above with $P=N^{2/3}$ bounds the large-square tail by $O_\epsilon(N^{2/3+\epsilon})$. For a fixed cutoff $J\ge31$ the primes $J<p\le P$ cost $O(N/J+P)$ by simple root lifting. Divide by $N$, then let $J$ tend to infinity. This also follows from Poonen's unconditional case when every irreducible factor has degree at most three. [Poonen, Theorem 3.2 and the following remark](https://math.mit.edu/~poonen/papers/sqfree.pdf#page=4)

As $n$ grows, $B\sim(k/7)M^2n^2$ and $B$ increases strictly. The count of distinct fields in the specified fixed progression through $|D|\le X$ is therefore asymptotic to

$$ C_kX^{1/4},\qquad C_k=\frac{\sqrt{7/k}}{3^{1/4}M}\,\delta_k. $$

| Family | Certified interval for $\delta_k$ | Squarefree among the first 5,000 parameters |
|---|---|---:|
| Unit passes, ideal class fails | $0.91464889<\delta_1<0.91468549$ | 4,573 |
| Unit and independent ideal class both pass | $0.89214280<\delta_3<0.89217850$ | 4,456 |

The program checks every residue modulo $p^2$ for primes through 101. It bounds the product through 100,000 by outward integer rounding and bounds the omitted relative loss by $4/100000$. In a separate interval $10^{15}\le B\le1.4\cdot10^{15}$, four eligible variable primes gave 2,079 distinct squarefree fields of the first kind and 11 of the second after the specified exclusions. Two actual trace collisions outside the final congruence filters check the nonzero norm equation. [Reproduce all counts and certified bounds](check-squarefree-unit-planes.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex. The earlier first-moment observation is due to **perturbedmuffin** and **xor2k** holds the earlier R3.H3 submission. The field interpretation uses the cited Hasse and Kummer correspondences. The exact exponent and Euler products here describe restricted families. The required full mean of $1/48$ for unramified planes, followed by the other target groups and odd primes, remains open. [Original problem and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
