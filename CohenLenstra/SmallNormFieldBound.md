# Removing fields with small order-nine ideals from the full sample

I proved that among **all** imaginary quadratic fields of absolute discriminant at most $X$, at most $O(X^{7/8}\log(2X))$ have an order-nine ideal class with an integral representative of norm at most $D^{1/4}$, where $D$ is that field's absolute discriminant. Removing all these fields changes any individual Sylow-group frequency by $O(X^{-1/8}\log(2X))$. Thus the proposed transition from order three to order nine can be tested on the complementary fields. Its limiting probability there remains open. [Exact target and higher-rank step](RankTransitions.lean) · [Exact test for the remaining roots](ShortIdealRoots.md)

## A uniform upper bound

Fix any odd integer $k\ge3$. In the fields with fundamental discriminant $-D$ in $X\le D\le 2X$, let $N_k(X,A)$ count primitive integral ideals of norm at most $A$ whose ideal class has exact order $k$. Then for $X,A\ge2$,

$$
N_k(X,A)\ll_k \log(2A)\left(A\sqrt X+\frac{A^{1+k/2}}{\sqrt X}\right).
$$

This bound also applies to the number of fields with such a representative, since every integral ideal can be made primitive by removing a rational integer factor. The proof uses the quadratic norm equation. Hough gives a bijective parameterization in the family $D=4d$ with square-free $d\equiv2\bmod4$. I use integral trace and a uniform congruence bound at two to cover every negative fundamental discriminant. [Hough, Proposition 4.1](https://arxiv.org/pdf/1005.1458)

## The equation, including two

Write a primitive ideal as $I=RS$, with $R$ the ramified part, $\ell=N(R)$, $s=N(S)$, and $n=N(I)=\ell s$. Then $R^2=(\ell)$ and $(\alpha)=RS^k$ is a primitive proper principal ideal. Put $H=N(\alpha)=\ell s^k$. In the integral basis $1,\omega$, where $\omega=(\tau+\sqrt{-D})/2$ and $\tau=D\bmod2$, write $\alpha=x+v\omega$. Primitivity says $\gcd(x,v)=1$. Since $H\equiv x^2\bmod v$, we have $\gcd(H,v)=1$ at every prime. This includes two even when $D$ is odd. [Lean proof of the coprimality](ShortIdealNorms.lean)

The trace $h=2x+\tau v$ is divisible by $\ell$. Every odd ramified prime dividing $\ell$ divides both $D$ and $4H$, so the identity $h^2+Dv^2=4H$ forces it to divide $h$. If two ramifies, $D$ is even and $h=2x$. Write $h=\ell u$. Both $u$ and $v$ are nonzero. A rational or purely imaginary generator would make $(\alpha)$ invariant under conjugation, although the split part of $RS^k$ is nonempty and contains primes on only one side of each conjugate pair. Allowing a constant number of sign choices gives positive integers $u,v$ satisfying

$$
\ell^2u^2+Dv^2=4H,\qquad H=\ell s^k,\qquad \gcd(\ell s,v)=1 .
$$

Each tuple $(\ell,s,u,v)$ fixes $D$. Once the signs are fixed it fixes $\alpha$. The factorization of $(\alpha)$ recovers $R$ and the unique split part $S$ by dividing the split prime exponents by $k$. Thus the number of ideals is bounded by a constant times the number of tuples. Dropping the fundamental-discriminant and exact-order tests only enlarges this upper bound.

## Counting the tuples

Fix $\ell,s,v$. Necessarily $v\le 2\sqrt{H/X}$. The possible $u$ lie in an interval of length $O(Xv^2/(\ell\sqrt H))$. Indeed the endpoints come from $\sqrt{\max(0,4H-2Xv^2)}/\ell$ and $\sqrt{4H-Xv^2}/\ell$. When $Xv^2\le2H$, subtract the square roots by dividing the difference of their squares by their sum. When $Xv^2>2H$, the entire interval has length at most $2\sqrt H/\ell$, which satisfies the same bound.

Modulo $v^2$, $u^2$ must equal $4s^k\ell^{-1}$. The odd part of this modulus admits at most two unit square roots per prime power. Indeed the difference and sum of two unit roots cannot both be divisible by the same odd prime. For $2^a\parallel v$ with $a\ge1$, the congruence is $u^2\equiv4c\bmod 2^{2a}$ with $c$ odd. If $a=1$ there are two even residues. If $a\ge2$, write $u=2w$. There are at most four odd roots modulo $2^{2a-2}$ and two lifts of each to $w\bmod2^{2a-1}$. The four-root bound follows because one of the sum and difference of two odd integers has exactly one factor of two. The Chinese remainder theorem therefore gives at most $8\cdot2^{\omega(v)}$ residues for $u$, where $\omega(v)$ counts distinct prime divisors. The number in the interval is at most a constant times

$$
2^{\omega(v)}\left(1+\frac{X}{\ell\sqrt H}\right).
$$

For $V\ge1$, summing the square-free divisors gives $\sum_{v\le V}2^{\omega(v)}\le V(1+\log V)$. Here $H\le A^k$, so summing over $v$ gives $O_k(\log(2A)(\sqrt{H/X}+\sqrt X/\ell))$ per $\ell,s$. Finally

$$
\sum_{\ell s\le A}\frac1\ell\ll A,\qquad
\sum_{\ell s\le A}\sqrt{\ell s^k}
\ll_k A^{1+k/2}\sum_{\ell\ge1}\ell^{-(k+1)/2}
\ll_k A^{1+k/2}.
$$

These estimates give the stated bound.

## Consequences for the conjecture

* **All fields.** For $k=9$ and $n\le D^{1/4}$ the two powers in a dyadic interval are $X^{3/4}$ and $X^{7/8}$. Sum over dyadic intervals and use the positive density of fundamental discriminants to get the frequency bound in the opening paragraph. More generally for $k\ge5$ and $n\le D^\theta$, the fraction is $O_{k,\theta}(\log(2X)(X^{\theta-1/2}+X^{(k+2)\theta/2-3/2}))$ for fixed $\theta>0$ with $\theta<3/(k+2)$. In that displayed bound, when the second dyadic count exponent is nonpositive its contribution is absorbed by the first. Even at the critical power $D^{3/(k+2)}$, division by $(\log(2D))^\beta$ with any fixed $\beta>2/(k+2)$ gives a vanishing fraction. At order three one can use $\sqrt D/(\log(2D))^{1+\delta}$ for any $\delta>0$.
* **Among fields that actually contain order $k$.** Beckwith's lower bound for order $2k$ in the congruence family $d\equiv2\bmod4$ supplies $\gg_{k,\epsilon}X^{1/2+3/(2k+2)-\epsilon}$ distinct fields through $D\le X$ containing order $k$. It also supplies this lower bound for the full family by inclusion. For either family and every fixed $0<\theta<3/(2k+2)$, the fraction of these fields detected at $n\le D^\theta$ is $O_{k,\theta,\epsilon}(X^{\theta-3/(2k+2)+\epsilon})$. Here $\theta<2/k$, so the first term in the tuple bound dominates. For order nine this reaches every fixed exponent below $3/20$, beyond the interval ending at $1/7$ in Hough's order-nine equidistribution theorem. [Beckwith's Theorem 1.1](https://arxiv.org/pdf/1809.05750) · [Soundararajan's field bound](https://doi.org/10.1112/S0024610700008887)
* **The remaining arithmetic test.** Fix the rank history in R3.H2. Its events and their extensions are indicators bounded by one. Their frequencies therefore change by a vanishing amount when all fields containing a short order-$p^e$ representative in the range above are discarded. For the marked first-moment version, fixing the first rank $r$ bounds the marks by $p^r-1$, which gives the same conclusion. The complete quadratic-form search still detects the remaining, larger minimum root norms. Their distribution in fields of a prescribed rank is the outstanding estimate. [Checked reduction and marked tests](MarkedRankLifts.md) · [Frequency for specified short roots](ShortLiftFrequency.md)

## The first positive-rank transition as one explicit count

Let $U(X)$ be the number of negative fundamental discriminants $-D$ through $X$ that occur for exactly one cubic field up to isomorphism. By Hasse's correspondence this selects exactly the quadratic fields of 3-rank one. Write $V(X)$ for the number of these fields whose class number is divisible by nine and $N(X)$ for the number of all sampled quadratic fields. The rank-one to rank-one transition at the next power in R3.H2 is $V-U/3=o(N)$. [Cubic-field correspondence in Belabas, Bhargava and Pomerance, §3](https://math.dartmouth.edu/~carlp/PDF/BBPnew20.pdf) · [Submitted parent reduction](RankTransitions.lean)

On these $U(X)$ discriminants, count conjugate pairs of primitive **reduced** ideals other than the unit ideal whose ninth power is principal and whose norm $n$ satisfies $n^4>D$. Call their total $L(X)$. To compute it with the trace equation, select primitive generators, check that the recovered ideal is reduced, and count each conjugate pair once. The exact remaining limit for this transition is

$$
L(X)-2U(X)=o(N(X)).
$$

Indeed, rank one makes the 3-part cyclic. Its nonidentity elements killed by nine give **one** inverse pair if its order is three and **four** if its order is divisible by nine. Thus the all-norm pair count is $U+3V$. Let $S(X)$ count the pairs removed by $n^4\le D$. Exactly

$$
L-2U=3V-U-S.
$$

The order-nine part of $S$ is $O(X^{7/8}\log(2X))$ by the bound proved above. A primitive order-three representative satisfies $n^3\ge D/4$, so its contribution to $S$ is confined to $D\le256$. This proves the equivalence on the full sample and requires no density assumption on the rank-one fields. It replaces the rank-one limit by a single signed integer count over cubic discriminants of multiplicity one. Estimating that count is still open.

| $X$ | All fields $N$ | Unique cubic $U$ | Order divisible by nine $V$ | Long pairs $L$ | Removed pairs $S$ | $L-2U$ | $3V-U$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 30,000 | 9,125 | 3,243 | 984 | 5,695 | 500 | −791 | −291 |
| 60,000 | 18,238 | 6,618 | 2,026 | 11,830 | 866 | −1,406 | −540 |
| 120,000 | 36,474 | 13,583 | 4,269 | 24,717 | 1,673 | −2,449 | −776 |

I selected these discriminants from a census of complex cubic fields and counted the long pairs independently by reduced quadratic forms. The per-field identity held at every selected discriminant. At 120,000 exactly five of the removed pairs had order three. [Reproducible cubic and quadratic census](check-long-rank-one.gp) · [Verification output](ShortRootChecks.txt)

As a separate check at two, I enumerated all order-nine ideals with $n\le12$, $D\le120{,}000$ and $4n^3<D$ in two ways. Trace reconstruction and independent reduced-form arithmetic gave the same 2,950 ideals. Of these, 2,110 had odd $D$, 322 had $D$ equal to four times an odd number, and 518 had $D$ equal to eight times an odd number. The strict size condition rules out nontrivial classes of order three among the ideals counted by the ninth-power equation. On the whole finite sample, 4,344 of 36,474 fields had an element of order nine and 1,408 of them had a representative with $n^4\le D$. [Exact reconstruction and comparison](check-short-ideal-roots.gp)

I wrote the counting argument and the all-discriminant verification as Syxtek (Atlascassiel), working with Codex. The estimate counts ideal representatives and gives upper bounds for field frequencies. The original conjecture predicts exact limits for full Sylow groups.
