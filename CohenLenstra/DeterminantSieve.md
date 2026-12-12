# Testing all prime powers through a power of the logarithm

The [next estimate](LongProducts.md) reaches products through $B^{2-\eta}$ for a version with size cuts depending on $\eta$. The definitions and finite inversion below supply its starting point.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**The prime cutoff can be any fixed power of the logarithm.** I prove a weighted count with the predicted leading coefficient and full local tests at those primes. I also bound the number of actual order-three planes lost to the extra size restrictions. I further control the corrections from [groups of extra primes](#controlling-interactions-between-additional-primes) with product at most $B^{1/(8192A)}$. This isolates one signed sum over larger products. I do not know how to bound that sum by $o(X)$.

The proof uses the [seven-integer reconstruction](RankTwoReconstruction.md), the [local volume and determinant estimates](RankTwoMass.md), and, for the bound on lost actual planes, the [sparse-set estimate](CubicRatioExceptions.md) based on [Carlo Pagano's Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). This is a written analytic argument. The linked Lean proofs certify the algebraic identities. [Example program](check-determinant-sieve.py) · [Reproducible checks](DeterminantSieveCheck.json)

## The weighted count

Let $X=B^4$, fix $A\ge1$ and take $Z=(\log B)^A$ with $B$ sufficiently large. For a nonzero rational $t$, write $[t]_Z=\prod_{p\le Z}p^{\mathrm{ord}_p(t)}$. Use the seven integer variables $r=(v,a,b,c,x,y,z)$, determinant $m=abc-v^3$ and the three integer middle coefficients $\ell_i$ of the [volume calculation](RankTwoMass.md#put-the-middle-coefficients-into-the-count). Lowercase $z$ is the seventh coordinate.

Let $\mathcal C_Z$ consist of all ten-tuples satisfying the real conditions there and all the local tests there at primes $p\le Z$. At each such prime check the actual valuations, without a fixed precision cutoff. Require in addition

$$
|m|\ge B^{3-1/16},\quad Y_i\ge B^{2-1/16},\qquad
d=[m]_Z\le B^{1/32},\quad N_i=[2Y_i]_Z\le2Y_i.
$$

These $d,N_i$ are positive integers on the tested set. The determinant restriction bounds the combined contribution of its small prime powers. The condition $N_i\le2Y_i$ holds automatically for a genuine integral norm. Put

$$
w_Z=\frac{d^2}{m^2}\prod_{i=2}^4\frac{N_i}{2Y_i},
\qquad S_Z(X)=\sum_{\mathcal C_Z}w_Z.
$$

The weights lie in $(0,1]$. My estimate is

$$
\boxed{\displaystyle
S_Z(X)=\frac{\pi^6}{108}X\prod_{p\le Z}(1-p^{-2})^4
+O_A\left(XB^{-1/(20000A)}\right).
}
$$

In particular $S_Z(X)=12X/\pi^2+O_A(X/(\log B)^A)$. Write $J_Z$ for the indicator that all local tests at the **remaining** primes pass. In the exact count $R(X)$ of the reconstruction note the surviving ten-tuples carry weight one. I obtain

$$
\boxed{\displaystyle
R(X)=S_Z(X)+\sum_{\mathcal C_Z}(J_Z-w_Z)
+O_A\left(XB^{-1/(160000A)}\right).
}
$$

Thus, under the stated inputs, a bound $o(X)$ for the displayed signed sum is equivalent to mean $|\mathrm{Cl}(D)[3]|^2\to6$. This is one second moment. The [site problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) asks for the distribution of all finite abelian Sylow groups at every odd prime.

## A single tuple explains the weights

To isolate the local calculation, omit the asymptotic size cuts for this example. Fix
$$
r=(6,5,1,7,47,-51,-3),\quad D=-45131,\quad m=-181,\quad
(Y_2,Y_3,Y_4)=(69,87,93).
$$
Test the indicated primes cumulatively. The middle coefficients range over their real reduction intervals.

| Primes added | Allowed triples | Weight of each | Total weight |
|---|---:|---:|---:|
| 2, 3, 5 | 20,677 | $1/677399197$ | $1/32761$ |
| 23 | 899 | $1/29452139$ | $1/32761$ |
| 29 | 31 | $1/1015591$ | $1/32761$ |
| 31 | 1 | $1/32761$ | $1/32761$ |
| 181 | 1 | 1 | 1 |

At the first stage the congruences allow $\ell_2=31$ and $\ell_2=37$. Their squares differ by 408, divisible by 12 and indivisible by 23. Testing 23 rejects 37. The final triple is $(31,-43,-37)$. At 181 the determinant weight increases by $181^2$ without a change in the number of triples. This is why an estimate of the number of rejected candidates alone does not control the signed sum.

## Local estimates used in the proof

First leave out the middle coefficients. At $p$ let the core tests on $r$ be the local conditions on $Y_i,D,q_i$ in the [definition of the measure](RankTwoMass.md#put-the-middle-coefficients-into-the-count). They ensure existence and uniqueness of the residue of each $\ell_i$ modulo $2Y_i\mathbb Z_p$. For each $e\ge0$ let
$$
a_{p,e}=p^{2e}\operatorname{vol}\{r\in\mathbb Z_p^7:
 \mathrm{ord}_p(m)=e,\ \text{core tests pass}\},\qquad b_p=a_{p,0}.
$$

Integrating out the three residue cosets in the local calculation gives
$$
\sum_{e\ge0}a_{p,e}=\sigma_p=(1-p^{-2})^4,\qquad
1-b_p\ll 1/p.
$$
For the second estimate at odd $p$, every point with $m F A_2 A_3 A_4$ nonzero modulo $p$ passes with $e=0$. Each factor is a nonzero polynomial modulo $p$ of bounded degree. In particular $F$ contains $x^6b^2c^2$ with coefficient one. The polynomial zero bound gives the estimate. Enlarge the constant for 2.

The [local tail bounds](RankTwoMass.md#prime-tails-at-finite-precision) give, for $j\ge1$,
$$
\sum_{e\ge108j}a_{p,e}\ll p^{-j},\qquad
\sum_{e\ge0} a_{p,e}(\mathrm{ord}_p(Y_i)\ge j)\ll p^{-j}.
$$
The parenthesis here restricts the integral. The first estimate follows by removing the large norm valuations and then using the degree-nine estimate with leading coefficient $-1$. The second follows by summing the areas of the generators of the primitive ideals.

If $\mathrm{ord}_p(m)=e$, its core test is periodic modulo $p^{4e+4}$. In fact the numerators $A_i,F$ are polynomials, divided by $m,m^4$ respectively. The test needs at most four further digits for local fundamentality and two for the primitive ideal condition. On this stratum the extra restriction $\mathrm{ord}_p(Y_i)\ge k$ can be imposed with modulus $p^{4e+4+k}$. Use the valuation comparisons also at exactly zero numerators, which gives a periodic extension on null sets. The real region already excludes these zero values in the integer sum.

Two elementary estimates will be useful. In this note a smooth number means a positive integer with no prime factor above $Z$. For fixed $C\ge1$ and $\delta>0$,
$$
\sum_{\substack{s\ \mathrm{smooth}\\s\ge B^\delta}}
\frac{C^{\omega(s)}}s\ll B^{-\delta/(2A)+o(1)}.
$$
Here $\omega(s)$ counts distinct prime divisors. Indeed insert $(s/B^\delta)^{1/(2A)}$ and multiply the geometric sums over primes. Their product is at most $\exp(O_{A,C}(\sqrt{\log B}))$ by comparison with the sum over all integers up to $Z$.

Also put $t=1/(500A)$. The part $1\le e<108$ has total mass $O(1/p)$, and the parts $108j\le e<108(j+1)$ have mass $O(p^{-j})$ for $j\ge1$. Thus
$$
\sum_{e\ge1} p^{te}a_{p,e}\ll p^{-1+216t}.
$$
The product of $b_p+\sum_{e\ge1}p^{te}a_{p,e}$ over $p\le Z$ is bounded by $\exp(O_A((\log B)^{216/500}))=B^{o(1)}$. Consequently the contribution to the product of local integrals from $d>B^{1/32}$ is at most $B^{-1/(16000A)+o(1)}$.

## Average the arithmetic conditions

For this part only, replace the actual weighted sum over the $\ell_i$ by the three continuous lengths $W(Y_i/s_0)$ from the [real integral](RankTwoMass.md#the-real-place), where $s_0=\sqrt{-D}/2$. Also omit $N_i\le2Y_i$. Use the real region in the seven coordinates with $Y_i<\sqrt{-D/3}$ and the same lower cutoffs. We justify both changes below.

Fix a smooth $d\le B^{1/32}$. At each $p\mid d$ require exactly $e=\mathrm{ord}_p(d)$ in the determinant and impose the core tests. At all other primes up to $Z$ we need the $e=0$ test. Call its failure a bad event. Truncate ordinary inclusion-exclusion for the bad events at two consecutive orders of opposite parity, the larger one
$$
k=\left\lfloor\frac{\log B}{32\log Z}\right\rfloor .
$$
The two truncations bound the indicator on either side. If a point has $h>0$ bad events, its alternating sum through order $j$ is $(-1)^j\binom{h-1}{j}$. If $h=0$, its sum is one.

For each selected set $T$ of at most $k$ bad events the period divides
$$
Q_d(T)=\prod_{p^e\parallel d}p^{4e+4}\prod_{p\in T}p^4
\le d^8 Z^{4k}\le B^{3/8}.
$$
By the Chinese remainder theorem the mean of its indicator multiplied by $d^2$ over residues in the seven coordinates is
$$
\prod_{p^e\parallel d}a_{p,e}\prod_{p\in T}(1-b_p).
$$

**Grid error.** For a nonnegative periodic factor of mean $M_0$ and period $Q$, replacing the integer sum by its real integral times $M_0$ has error
$$
O\left(X M_0 B^{5/16} Q/B\right).
$$
Indeed scale the four primary coordinates by $B$ and the three remaining coordinates by $B^2$. As in the [grid estimate](RankTwoMass.md#periodic-weights-and-the-integer-sum), integrate the three rescaled real middle coefficients over their bounded box. For every fixed choice of them the normalized weight is at most $B^{5/16}$ by the cutoffs. Its superlevel sets have a bounded number of intervals or points on each coordinate line, by clearing denominators in a fixed list of polynomial inequalities. The mesh is at most $Q/B$. Apply the one-coordinate interval estimate successively and then integrate the middle coefficients. The scaling factor is $B^{10}/B^6=X$ in the seven variables with the normalized lengths. The same bound holds for the weight $1/m^2$ with the lengths replaced by one. The latter integral is $O(X)$ by the same polar coordinates with $Y_i<\sqrt{-D/3}$.

The absolute sum of the arithmetic means is at most
$$
\prod_{p\le Z}\left(1+\sum_{e\ge1}a_{p,e}\right)
\prod_{p\le Z}(1+1-b_p)=B^{o(1)},
$$
since each factor is $1+O(1/p)$ and even the sum over integers of $1/n$ up to $Z$ is $O_A(\log\log B)$. Therefore the grid errors sum to $O(XB^{-5/16+o(1)})$. The difference between the two truncations of the means is at most
$$
B^{o(1)}\frac{(\sum_{p\le Z}(1-b_p))^k}{k!}
\le B^{-1/(32A)+o(1)}
$$
by $k!\ge(k/\mathrm e)^k$ and $\log k=(1+o(1))\log\log B$. The full product of local integrals restricted to $d\le B^{1/32}$ lies between the same two truncations. The earlier estimate on the omitted $d$ and the $O(X B^{-1/144})$ real boundary error now evaluate this seven-variable sum.

## Restore the actual middle coefficients

For fixed $r$ passing the core tests at all $p\le Z$, each permitted $\ell_i$ is in one residue class modulo $N_i$. Its real region is the union of at most two intervals. Multiplying its exact count by $N_i/(2Y_i)$ gives
$$
W(Y_i/s_0)+O(N_i/Y_i).
$$
If $N_i\le2Y_i$ this expression is bounded by an absolute constant. If the cap fails, the actual summand is zero. When all $N_i\le B^{1/8}$, the caps are automatic for large $B$ and the total length error per triple is $O(B^{-29/16})$, since $Y_i\ge B^{31/16}$. Summed against $d^2/m^2$, the error is $O(XB^{-29/16+o(1)})$. For this upper bound keep only the core tests and exact exponents at $p\mid d$ and use the grid estimate with $Q\le d^8$ and lengths one.

If $N_i>B^{1/8}$ for any $i$, the smooth part of $Y_i$ is $N_i/2$ for $Z\ge2$. Multiplying its prime factors one at a time, find a smooth divisor $s$ with
$$
B^{1/16}\le s\le B^{1/16} Z.
$$
Sum an upper bound over such $s$. Keep the exact exponents of $m$ and core tests at all primes dividing $ds$. This includes $e=0$ at a prime of $s$ absent from $d$. Additionally require $\mathrm{ord}_p(Y_i)\ge\mathrm{ord}_p(s)$ for $p\mid s$. Drop all other local conditions. The period divides
$$
d^8s^5\le B^{9/16}Z^5\le B^{5/8}
$$
for large $B$. The grid bound with lengths one thus costs at most a constant times $X$ times the arithmetic mean, since $B^{5/16}Q/B\le B^{-1/16}$. For fixed $s$ sum these means over $d$, extending the sum by positivity. At $p\mid s$ the sum over all $e\ge0$ contributes $O(p^{-\mathrm{ord}_p(s)})$ by the local norm tail. At the other primes use $1+\sum_{e\ge1}a_{p,e}$. Hence the total contribution of large $N_i$ to the error is at most
$$
XB^{o(1)}\sum_{\substack{s\ \mathrm{smooth}\\s\ge B^{1/16}}}
\frac{C^{\omega(s)}}{s}\ll XB^{-1/(32A)+o(1)}.
$$
This treats both the continuous lengths and the capped integer counts. All error exponents obtained so far give the first boxed formula for fixed $A$.

## How many genuine representations do the size cuts remove?

The condition $N_i\le2Y_i$ costs nothing on genuine tuples. The real boundaries cost $O_\eta(B^{4-3/3136+\eta})$ for every $\eta>0$ by the [actual boundary estimate](RankTwoMass.md#the-real-boundary-for-actual-planes). It remains to bound genuine tuples with $[m]_Z>B^{1/32}$.

For $0<\kappa<1/32$ first discard planes with any one of the four least norms below $B^{2-\kappa}$. Choosing a largest line to omit makes one retained $q_i$ at most $2B^{1-3\kappa/2}$ in absolute value. The [sparse-set estimate](CubicRatioExceptions.md) and the degenerate estimates therefore cost
$$
O_\eta(B^{3.999}+B^{4-3\kappa/98+\eta}).
$$
For the other planes we can apply the sparse-set argument for **any** omission with a loss at most $O(B^{\kappa/2})$. Here are the details of that transfer. The comparison of (6.8) and (6.9) in the actual boundary estimate bounds the ratio $L$ by $O(B^{\kappa/2})$. It applies to every deficit $\Delta$, since the comparison itself used only the norm ratio. Consequently in the three rows of the sparse-set estimate use the common majorant $B^{\kappa/2} B^4\Delta^{-1/14}$ for the amplitudes and $VM$, where $V,M$ are the dyadic scales of $v,|m|$. The coefficient $\min(1,|E|/(VM))^{1/49}$ from optimizing the cutoff is unchanged. Thus a primary set $E$ costs at most
$$
O_\eta\left(B^{4+\kappa/2+\eta}(|E|/B^4)^{1/49}\right)
$$
on the retained planes, including the bounded multiplicity for the four choices of omission.

Here $E$ consists of primary tuples with $m\ne0$ and $[m]_Z>B^{1/32}$. Fix $1\le v<2B$. For each smooth $s>B^{1/32}$ there are $O(B^3/s)$ nonzero multiples $m$ in $|m|<16B^3$. Factoring $m+v^3\ne0$ as $abc$ costs $B^{o(1)}$ by the divisor bound. The smooth sum with $\delta=1/32$ gives $|E|\le B^{4-1/(64A)+o(1)}$. Take $\kappa=1/(4096A)$. Both $3\kappa/98$ and $1/(3136A)-\kappa/2$ exceed $1/(160000A)$. Taking $\eta$ sufficiently small proves the asserted error for discarded genuine representations and hence the second boxed formula.

## Controlling interactions between additional primes

The same estimates let us go beyond $Z$. A correction for two additional primes $p,q$ means the count with both tests, minus the two counts with one new test each, plus the starting count. This removes the effects already explained by one prime at a time. The calculation below bounds the **sum of the absolute values** of these corrections, of every order, as long as the product of the new primes is at most $B^{1/(8192A)}$.

For a finite set $T$ of primes above $Z$, write $q(T)=\prod_{p\in T}p$ and put $Q_0=B^{1/(8192A)}$. Define $S(T)$ like $S_Z$ with the following changes.

* Apply the local tests at all primes up to $Z$ and also in $T$. In the weight use the complete parts of $m$ and $2Y_i$ supported on this entire set of tested primes. Use these enlarged $N_i$ also in $N_i\le2Y_i$.
* In the determinant **size restriction alone**, replace $d$ by
$$
d^\sharp=[m]_Z\prod_{p\in T}p^{\max(\mathrm{ord}_p(m)-1,0)}\le B^{1/32}.
$$
Thus the first power of a new prime divides the weight's determinant part when present, without consuming any of this size allowance. Denote the full tested part of $m$ in the weight by $d_T$. Then $d_T\le B^{1/32}q(T)$.

In particular $S(\varnothing)=S_Z$. Define the mixed correction
$$
M(T)=\sum_{U\subseteq T}(-1)^{|U|} S(T\setminus U).
$$

I obtain
$$
\boxed{\displaystyle
\sum_{\substack{T\ne\varnothing\\q(T)\le Q_0}}|M(T)|
\ll_A X/Z.}
$$
This is a bound on the **total count** for each set of primes before taking the absolute value. Different tuples can cancel. The [Lean file](DeterminantSieve.lean) proves the inversion $S(P)=\sum_{T\subseteq P}M(T)$ for any finite $P$ and any function $S$. It also verifies that the mixed correction to a product of local means is the product of their differences from one.

### Proof of the bound

Let $C_X$ be the real integral with the two lower size restrictions, so $C_X=O(X)$. Let $H(T)$ be the sum of products of the $a_{p,e}$ for the tested primes, subject to the condition on $d^\sharp$. We first keep this condition in the local main term. Uniformly in $q(T)\le Q_0$,
$$
S(T)=C_X H(T)+O_A\left(X B^{-1/(32A)+o(1)}\right).
$$
To check uniformity, run the seven-variable argument above with the following details.

1. Fix every exponent at primes in $T$, including zero. Use inclusion-exclusion only for the small primes left outside the support of $d_T$. The periods are bounded by $d_T^8 q(T)^4 Z^{4k}\le B^{3/8+12/8192}$. The extra local integrals sum to at most one per prime. Thus the same alternating-sum error applies.
2. In restoring the middle coefficients use divisors $s$ supported on the enlarged set of primes. For large $B$ they can be chosen between $B^{1/16}$ and $B^{1/16+1/8192}$, because $Z\le B^{1/8192}$ eventually. When bounding the large-$N_i$ error retain tests only on primes dividing $d_Ts$. The period divides $d_T^8s^5\le B^{9/16+13/8192}$. The grid bound is still $O(X)$ times the mean. The small-$N_i$ error uses only primes dividing $d_T$ and has the same bound as before.
3. Each enlarged smooth-divisor sum gains at most $B^{o(1)}$ as a factor. Indeed in the geometric products used with exponent $1/(2A)$, each new prime contributes at most a constant. There are $o(\log B)$ such primes, since the product of $h$ distinct primes is at least $h!$ and $q(T)\le Q_0$. No new prime needs to enter the inclusion-exclusion truncation order $k$.

In forming all the mixed corrections with $q(T)\le Q_0$, the total of these errors is at most
$$
X B^{-1/(32A)+o(1)} Q_0^{1+o(1)}.
$$
Indeed squarefree $q(T)$ determines $T$ and there are $2^{|T|}=B^{o(1)}$ subsets for every such $T$.

Now take the mixed correction of $H$ itself. At each prime in $T$ use the signed coefficients
$$
c_{p,0}=b_p-1,\qquad c_{p,e}=a_{p,e}\quad(e\ge1).
$$
The small-prime factors stay unchanged. This expansion is exact even with the $d^\sharp$ cutoff because an absent prime can be represented by exponent zero and coefficient one before subtraction. Removing that cutoff gives precisely
$$
\prod_{p\le Z}\sigma_p\prod_{p\in T}(\sigma_p-1).
$$
The sum of the absolute values of these uncut expressions over nonempty sets is $O(1/Z)$, by expanding $\prod_{p>Z}(1+|1-\sigma_p|)$ and using $1-\sigma_p\le4/p^2$.

For the error from extending past the cutoff, insert $(d^\sharp/B^{1/32})^t$ with $t=1/(500A)$ in the absolute sum. The small primes cost $B^{o(1)}$ as before. At a new prime the absolute sum of its coefficients with this factor is $\ll p^{-1+216t}$ by the same block estimates and $|b_p-1|\ll1/p$. Thus the total error in the mixed **local** expressions is at most
$$
B^{-t/32+o(1)}
  \sum_{q\le Q_0} C^{\omega(q)}q^{-1+216t}
\le B^{-t/32+o(1)}Q_0^{216t}
\le B^{-5t/1024+o(1)}.
$$
Here $C^{\omega(q)}=B^{o(1)}$ uniformly by the factorial bound, and $1/32-216/8192=5/1024$. Both error terms save fixed powers of $B$ for fixed $A$. This proves the bound.

### What the remaining sets must supply

Take $P$ to contain all primes in $(Z,B^{20}]$. For large $B$ this tests every prime that can matter. In the real box $|m|\ll B^3$, $|A_i|\ll B^5$ and $|F|\ll B^{16}$. These are nonzero integers. Any larger prime sees only units in $m,Y_i,D$ and has no nontrivial middle-coefficient test. In $S(P)$ every weight is therefore one.

The only extra loss to check is $d^\sharp>B^{1/32}$ at genuine points. It implies either $[m]_Z>B^{1/64}$ or the part with repeated primes above $Z$ in $d^\sharp$ exceeds $B^{1/64}$. In the latter case some $h>B^{1/128}$ has $h^2\mid m$, by taking $\lfloor\mathrm{ord}_p(m)/2\rfloor$ copies at each such prime. The bound for primary tuples in this case is $B^{4+o(1)}\sum_{h>B^{1/128}}h^{-2}\ll B^{4-1/128+o(1)}$. For the former case the smooth sum gives $B^{4-1/(128A)+o(1)}$. In the actual-plane transfer take $\kappa=1/(8192A)$ this time. Both $3\kappa/98$ and $1/(6272A)-\kappa/2$ exceed $1/(320000A)$. Thus $R(X)-S(P)=O_A(XB^{-1/(320000A)})$.

Apply the finite inversion and the bound for $q(T)\le Q_0$. We get a second exact target up to a lower-order error,
$$
\boxed{\displaystyle
R(X)=\frac{12}{\pi^2}X+
 \sum_{\substack{T\subseteq P\\ q(T)>B^{1/(8192A)}}} M(T)
 +O_A(X/(\log B)^A).}
$$
This leaves large **products** of primes. A set with two individually small primes can still exceed the product threshold. The cutoff exponent here concerns the full local weights, including middle coefficients and all tested prime powers. The earlier [Fourier bound through a larger product range](CubicResidueFourier.md) treats a different weight involving selected good-prime congruences.

## Check the arithmetic and see the remaining gap

Run **python -I -B check-determinant-sieve.py** here. The deterministic test uses seed 45131. Of one million sampled seven-tuples, 14,285 pass the size and sign filters in the program. After the tests at primes dividing the determinant, 2,985 enter the inclusion-exclusion comparison at the primes through 13. The upper and lower bounds hold at every truncation order. All 1,953 rows of the 651 accepted inputs give the same result by direct enumeration and by combining prime-power congruences. These cases include fractional $Y_i$ and 46 inputs with a tested prime dividing the determinant. The example also verifies all 16 subsets of the four added primes. The only nonzero mixed corrections at that tuple come from the empty set and the singleton containing 181. The finite experiment tests the arithmetic identities, independently of the growing cutoff or asymptotic errors in the theorem.

The remaining mixed sum contains sets with product above $B^{1/(8192A)}$, even when every prime in the set divides $m$ at most once. The primes in the example show why one should estimate the change in **weighted** contributions at each stage. A local volume bound for the omitted divisors does not give this comparison on the original integer grid.
