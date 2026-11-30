# Two imaginary 3-class groups and the real class group of their compositum

I obtain a **positive lower proportion of imaginary biquadratic fields whose class number is prime to three**, among all imaginary biquadratic fields ordered by absolute field discriminant. More precisely, at least $c\sqrt Y(\log Y)^2$ such fields have absolute discriminant at most $Y$ for all sufficiently large $Y$, with a fixed $c>0$. In each field both imaginary quadratic subfields and the real quadratic subfield have trivial 3-Sylow class group. This gives a simultaneous result for the trivial group in the original quadratic problem. Its exact frequency in a single imaginary quadratic field remains open.

The arithmetic input is the uniform local count of cubic fields by Bhargava, Taniguchi and Thorne. Muneeswaran, Krishnamoorthy and Bhakta earlier proved positive proportion in a different ordering that uses a rectangle in two radicands with a specific relation between its side lengths. Here the cutoff is the field discriminant and each quartic field is counted once. [Bhargava, Taniguchi and Thorne, Theorems 1.2 and 1.3](https://arxiv.org/pdf/2107.12819) · [Muneeswaran, Krishnamoorthy and Bhakta, Theorem 4](https://arxiv.org/pdf/2411.08772)

## The three subfields

Take positive odd, squarefree and pairwise coprime integers $t,a,b$ with $t,b\equiv1\bmod4$, $a\equiv3\bmod4$ and $t<a<b$. The three quadratic fields with fundamental discriminants

$$D_1=-ta,\qquad D_2=-ab,\qquad D_3=tb$$

are the three subfields of the same biquadratic field $L$. The character formula for its discriminant gives $|\operatorname{Disc}L|=(tab)^2$. From the two imaginary discriminants one recovers $a=\gcd(|D_1|,|D_2|)$, and their order recovers $t$ and $b$. Each triple gives a distinct $L$. Its 3-Sylow group is the product of the three quadratic 3-Sylow groups by the odd-primary decomposition for biquadratic fields. [Odd class groups in biquadratic extensions](https://bibliotekanauki.pl/articles/1391635.pdf)

Let $m(D)$ count cubic fields with field discriminant $D$. Hasse's correspondence gives $m(D)=(|\mathrm{Cl}(D)[3]|-1)/2$. The indicator that the 3-Sylow group is nontrivial is at most $m(D)$. For negative fundamental discriminants the leading mean of $m$ is $1/2$. For positive fundamental discriminants it is $1/6$. These means survive the ramification conditions below. Thus, after fixing $t,a$, both remaining 3-Sylow groups are trivial for at least $(1/3-o(1))$ of the allowed $b$. This holds whatever the group at $-ta$ may be. In that fraction of extensions its entire 3-Sylow group carries over to $L$.

## Counting in three size ranges

Write $T=\sqrt Y$. Choose disjoint dyadic intervals $(V,2V]$, meaning that each succeeding left endpoint is twice the preceding one. Use intervals contained in the following ranges:

$$T^{1/1000}<t\le T^{1/500},\qquad T^{1/40}<a\le T^{1/30},\qquad
B<b\le2B,\quad B=\frac{T}{2ta}.$$

The first and second ranges each contain $\gg\log T$ full dyadic intervals. Their separation ensures a power saving in every application of the cubic-field estimate. The small exponents only affect the lower constant.

For an odd squarefree $u$, the number of squarefree $x$ in a fixed odd residue $1$ or $3$ modulo four, coprime to $u$ and in $(V,2V]$, is

$$N_u(V)=\frac{2}{\pi^2}V\prod_{p\mid u}\frac p{p+1}
+O(2^{\omega(u)}\sqrt V).$$

To see this, expand the squarefree indicator using $\sum_{d^2\mid x}\mu(d)$ and coprimality using $\sum_{e\mid(x,u)}\mu(e)$. One may restrict to odd $d$ coprime to $u$ after inserting the coprimality indicator. The congruence count has error at most one per pair $(d,e)$. Completing the sum over $d$ introduces the same error bound. The Euler factors give the displayed coefficient.

Set $S(u)=\sum_{p\mid u}1/p$. Then $\prod_{p\mid u}p/(p+1)\ge e^{-S(u)}$. Also $\sum_{V<n\le2V} S(n)\ll V$ uniformly for $V\ge2$, by interchanging the prime and integer sums. Choose a fixed $L_1$ large enough that in every sufficiently large first interval there are $\gg V$ squarefree $t\equiv1\bmod4$ with $S(t)\le L_1$. This follows from the preceding formula for $u=1$ and Markov's inequality.

Fix such a $t$ and a second interval $(A,2A]$. Cubic fields contributing to $\sum_a m(-ta)$ have negative odd fundamental discriminant, ramification at every $p\mid t$, and absolute discriminant in $(tA,2tA]$. Conversely these conditions give exactly the allowed $a$. At each odd $p$ the fundamental cubic count has ramified and unramified local leading factors $1/(p+1)$ and $p/(p+1)$. At two the odd-discriminant factor is $2/3$. Using the unrestricted negative coefficient $3/(2\pi^2)$, the main term is exactly half the leading term of $N_t(A)$.

Every nonempty local secondary mass is positive, while the global secondary coefficient is negative. Subtracting the estimates at the two interval endpoints therefore gives a nonpositive secondary term. The uniform counting error is $O_\epsilon((tA)^{2/3+\epsilon}t^{2/3})=o(A)$, because $t^4\le T^{4/500}$ and $A\gg T^{1/40}$. The squarefree counting error is also $o(A)$. Hence $\sum_a m(-ta)\le N_t(A)/2+o(A)$ uniformly. Since $S(t)\le L_1$, the main count is $\gg A$. At least $c_1 A$ choices therefore have trivial 3-Sylow at $-ta$, with a fixed $c_1>0$. Choose a second fixed $L_2$ large enough that removing all $a$ with $S(a)>L_2$ costs at most $c_1A/2$ in each interval.

For each retained pair $t,a$, the number of admissible $b$ is $N_{at}(B)\gg B$. For $D_2=-ab$, require an odd negative fundamental discriminant, ramification at all $p\mid a$, and no ramification at $p\mid t$. For $D_3=tb$, require an odd positive fundamental discriminant, ramification at all $p\mid t$, and no ramification at $p\mid a$. In both directions the signed odd discriminant determines the residue $b\equiv1\bmod4$. The leading terms of the two cubic counts are respectively one half and one sixth of the leading term of $N_{at}(B)$. The positive-sign unrestricted cubic coefficient is $1/(2\pi^2)$.

Both secondary terms again have the favorable negative sign. The uniform errors are $O_\epsilon(T^{2/3+\epsilon}(at)^{2/3})=o(B)$, since $at\le T^{1/30+1/500}$ and $B=T/(2at)$. Each imposed set of splitting types costs at most $p^{2/3}$ in Theorem 1.3. The local factor at two is fixed. Thus at least $N_{at}(B)/3-o(B)\gg T/(at)$ values give both $m(-ab)=0$ and $m(tb)=0$. This is a union bound and requires no hypothesis of independence.

In every first dyadic interval the sum of $1/t$ over retained choices is bounded below by a fixed positive number. The same holds in every second interval for the sum of $1/a$ over retained choices, uniformly in $t$. Summing $T/(ta)$ gives $\gg T(\log T)^2$ distinct quartic fields with trivial 3-part.

To compare with the entire family, at each odd ramified prime exactly two of the three quadratic subfields ramify. This follows from the product relation on their squareclasses. Partition the odd ramified primes into three sets according to the two subfields. Their three positive products have combined product at most $\sqrt Y$ by the conductor-discriminant formula. There are boundedly many choices of signs, 2-adic squareclasses and labels. The number of all integer triples of product at most $T$ is $O(T(1+\log T)^2)$ by two harmonic sums. This proves the positive lower proportion with the claimed ordering.

## Finite checks

I enumerated all 21,418 triples with the stated congruences, $t<a<b$ and $tab\le100{,}000$. Of these, 18,514 had trivial 3-Sylow at $-ta$, and 11,126 had all three quadratic 3-Sylows trivial. These counts include the full range down to $t=1$. They do not estimate the asymptotic lower constant from the restricted proof. PARI independently checked the quadratic 3-ranks using cubic fields. I also certified three quartic class groups directly:

| $(t,a,b)$ | Quartic discriminant | Full quartic class group | 3-Sylow |
|---|---:|---|---|
| $(5,7,13)$ | 207,025 | $C_4$ | trivial |
| $(5,7,33)$ | 1,334,025 | $C_{12}\times C_2$ | $C_3$ |
| $(5,7,97)$ | 11,526,025 | $C_{36}$ | $C_9$ |

Syxtek (GitHub **Atlascassiel**), working with Codex. The proportion is a written deduction from the cited counting theorem. The computations verify the finite assertions. [Runnable PARI checks](check-biquadratic-trivial.gp) · [Simultaneous triviality for a fixed twist](SimultaneousTrivialThree.md)
