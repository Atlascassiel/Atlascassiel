# How far ramification data see the trivial 3-Sylow group

For a negative fundamental discriminant $D$, observe which primes through $y$ divide $D$. At two record its full exponent $v_2(D)$, which is $0,2$ or $3$. This extra detail lets the complete record identify the field even at even discriminants. I compare the resulting records for plain fields and for fields marked with one nonzero class-group character to $C_3$.

**The distance between their distributions tends to zero if and only if $\log y/\log X\to0$.** Here $2\le y\le X$ and $|D|\le X$. At the other end, for $\log y/\log X\to1$ their distance differs by $o(1)$ from the **actual trivial 3-Sylow fraction** in the exact problem. The distance is total variation, half the sum of the absolute differences of the pattern probabilities. These results locate the range where the ramification records start to distinguish the two samples. The value of the limiting distance at the upper end remains open. [Exact problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

I also obtain a positive lower proportion of odd negative fundamental discriminants in $(X/2,X]$ with trivial 3-Sylow and **every prime factor at most $X^\theta$**, for each fixed $\theta>1/(2\sqrt e)\approx0.30327$. The argument for this field count is below.

## The small-prime range

Let $\mu_0$ give every field the same weight. Let $\mu_1$ weight a field by $W(D)=|\mathrm{Cl}(D)[3]|-1$, twice its number of cubic companion fields. Both total weights are asymptotic to $3X/\pi^2$. Encode the record by the integer

$$
C_y(D)=2^{v_2(D)}\prod_{\substack{2<p\le y\\p\mid D}}p .
$$

In the comparison model, take exponent $0,2,3$ with probabilities $2/3,1/6,1/6$. Independently take each odd prime $p\le y$ with probability $1/(p+1)$. If $u=\log X/\log y$ is sufficiently large, the distance of **either** sample from this same model is

$$
O\big(\exp(-c u\log u)+X^{-c}\big)
$$

for some absolute $c>0$. The first-moment count with finite local conditions is the arithmetic input. For odd squarefree $m\le X^{1/24}$ the probability of $m\mid D$, together with any specified exponent at two, is $w_2\prod_{p\mid m}(p+1)^{-1}$ up to $O_\epsilon(X^{-1/6}+X^{-1/3+\epsilon}m^{2/3})$, where $w_2$ is the corresponding probability. The table of local quadratic extensions at two gives the same leading weights in both samples. [Bhargava, Taniguchi and Thorne, Theorems 1.3–1.4, Proposition 4.2 and §8](https://www.math.kobe-u.ac.jp/HOME/tani/dh-improved-public.pdf) · [Local divisibility argument](RamifiedPrimePatterns.md)

Here are details of the uniformity for the entire record. Fix $0<b<a<1/24$. Write $d$ for the product of exactly the selected odd primes. First take $d\le X^b$. Sieve out all remaining odd primes through $y$ with level $X^{a-b}$. In the divisibility count for $dm$ the main term factors since $(d,m)=1$. The fundamental lemma of the sieve bounds the upper and lower main terms by the model atom times $1+O(s^{-s/2})$, $s=(a-b)u$. The dimension bound is at most one, uniformly in the excluded set, by Mertens's theorem. The weights have absolute value at most one. Summing all the local remainder terms over $d$ and $m$ costs at most

$$
\sum_{n\le X^a}\tau(n)\,O_\epsilon(X^{-1/6}+X^{-1/3+\epsilon}n^{2/3})=O(X^{-c_0})
$$

for some $c_0>0$. There are only three choices for the exponent at two. [Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 19.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

In the model $\sum_{p\le y}\log p/(p+1)\ll\log y$. For $t=\tfrac12\log u$, the exponential moment of $\log d/\log y$ is at most $\exp(O(e^t))$. This follows from independence and $e^{tv}-1\le v(e^t-1)$ for $0\le v\le1$. Thus the model tail $d>X^b$ is at most $\exp(-b u\log u/2+O(\sqrt u))$. The actual tail differs by at most the sum of atom errors on $d\le X^b$, because both laws have total mass one. This proves the bound.

## Why every fixed positive power of $X$ detects a difference

Fix $\eta>0$ and suppose $y\ge X^\eta$. A positive proportion depending on $\eta$ of the original fields have odd discriminant, $X/2<|D|\le X$, and all prime divisors at most $y$. An elementary construction suffices. Put $\eta_0=\min(\eta,1/2)$ and choose an integer $t$ and exponents $0<a<b<\eta_0$ with $1-\eta_0<ta<tb<1$. Take $t$ distinct primes in $[X^a,X^b]$ with product $m$. Fill the remaining factor with an odd squarefree number in $(X/(2m),X/m]$ in the residue class modulo four giving $D\equiv1\bmod4$. This factor can be required coprime to $m$: omitting multiples of its $t$ large primes costs $o(X/m)$. The number of choices is $\gg X/m$ uniformly, by the elementary squarefree count in each odd class modulo four. The product of the remaining factors is here a single integer of size at most $X^{1-ta}<y$. The reciprocal sum over the distinct prime choices is bounded below by a positive constant by Mertens's theorem. A field occurs at most a bounded number of times because it has at most $1/a$ prime divisors exceeding $X^a$.

For each constructed field the pattern is a singleton: its recorded divisor is $|D|>X/2$, and no other multiple can occur. Write $N$ for the ordinary field count and $U=\sum_D W(D)$. We have $U/N\to1$ and $W(D)$ is either zero or at least two. The absolute difference of the two probabilities at **each** singleton is at least $(1-o(1))/N$. This gives a strictly positive lower bound on the total variation for each fixed $\eta$. A subsequence argument proves the necessary direction of the cutoff criterion.

Each individual sample also stays a positive distance from the independent model for $y\ge X^\eta$. The model gives a positive probability to an impossible product $d>X$. To see this, take finitely many disjoint intervals of prime exponents inside $(\eta_0/2,\eta_0)$ whose lower endpoints sum to more than one. In each interval the probability of selecting at least one prime tends to a positive number, independently between intervals. Every actual recorded divisor is at most $X$.

## Recovering the exact trivial-group fraction

Let $F_3(X)=\#\{D:3\nmid h(D)\}/N$ and let $T_y(X)$ be the distance between the two actual record distributions. For large $X$, $0<U/N<2$. At full resolution the signed difference $\mu_0-\mu_1$ has its positive mass exactly on fields with $W=0$. Therefore

$$
T_X(X)=F_3(X).
$$

At any cutoff, in each record put $a$ equal to its number of trivial fields. Put $b$ equal to the sum of $NW(D)/U-1$ over its nontrivial fields. Both are nonnegative and their global sums agree. The exact loss of variation on pooling fields is $\sum_{\rm records}\min(a,b)/N$. The two finite variation identities are in Lean. A useful bound involves plain fields only:

$$
0\le F_3(X)-T_y(X)
\le\mu_0\{D:\ C_y(D)<|D|\ \text{or}\ |D|\le X/y\}.
$$

Indeed a trivial field with $C_y(D)=|D|>X/y$ has its own record: multiplying it by even one missing prime $>y$ exceeds $X$. Such a record loses no variation. The right-hand side is $O(1/y+\sum_{y<p\le X}1/p)$ by the integer multiple count and $N\asymp X$. It tends to zero if $\log y/\log X\to1$. In particular the Cohen–Lenstra claim for $p=3$ and the trivial group is equivalent to $T_{X/(\log X)^A}(X)\to\prod_{j\ge1}(1-3^{-j})$ for any fixed $A>0$. This locates an unknown macroscopic-prime statistic; the local mean theorem controls the other end. [Finite identities](RamificationVariation.lean)

## Many trivial 3-Sylows on smooth discriminants

Fix $1/(2\sqrt e)<\theta<1$. Pick $\sigma<1/2$ and $\delta>0$ so that $0<\sigma-\delta<\sigma$ and $(1-\sigma+\delta)/\theta<\sqrt e$. Choose fixed $j$ and $a<b<\theta$ with $\sigma-\delta<ja<jb<\sigma$. Take the distinct integers $d$ that are products of $j$ distinct odd primes in $[X^a,X^b]$. Write $g(d)=\prod_{p\mid d}(p+1)^{-1}$. Then $\sum_dg(d)\asymp1$ and $g(d)=(1+o(1))/d$ uniformly in this set.

Count odd fundamental $D$ in $(X/2,X]$ by absolute value, with $d\mid D$. Plain counts minus half the character counts give a lower bound on the number with trivial 3-Sylow. Summed over $d$, the lower bound is

$$
\frac{2}{\pi^2}\frac X2\left(\frac12-o(1)\right)\sum_d g(d).
$$

The cubic secondary term contributes with favorable sign on the interval. The absolute cubic error sum is $O_\epsilon(X^{2/3+\epsilon}(X^\sigma)^{2/3})=o(X)$ by Theorem 1.4, taking $\epsilon$ small. The quadratic error is smaller. [Bhargava, Taniguchi and Thorne](https://arxiv.org/abs/2107.12819)

Subtract all fields from these counts with a prime divisor $p>X^\theta$. Such a prime divides the complementary factor of size at most $Z=X/d$. Discarding coprimality with $d$ increases this subtraction. The complementary factor must be odd and squarefree in one specified class modulo four. For $Z/2<m\le Z$ the number of such $m$ having a prime $p>X^\theta$ is at most

$$
\frac{2}{\pi^2}\frac Z2
\max\!\left(0,\log\frac{\log Z}{\theta\log X}\right)+o(Z),
$$

uniformly here. For $X^\theta<p\le Z/(\log Z)^2$, count the remaining odd squarefree factor in its required odd class. Its interval count is $(2/\pi^2)Z/(2p)+O(\sqrt{Z/p}+1)$. Summed errors are $o(Z)$. The larger primes cost at most $Z\sum_{Z/(\log Z)^2<p\le Z}1/p=o(Z)$; Mertens's theorem gives the displayed logarithm. Conditions at $p$ can be dropped for this upper bound.

Since $\log Z/\log X\le1-\sigma+\delta$, the logarithmic factor is bounded strictly below $1/2$. The difference leaves $\gg_\theta X$ pairs $(D,d)$. Each $D$ has at most a bounded number of possible $d$ by the fixed lower prime exponent $a$. This proves the field count. For $\theta\ge1$ the smoothness condition is automatic. The threshold above is sufficient; I do not derive optimality for this smooth-field assertion.

## Exact checks

I independently enumerated the cubic fields and tested their fundamental discriminants against quadratic class numbers. At $X=100{,}000$ the samples have 30,392 fields and 24,284 marks. I verified the full identity, contraction at every successive cutoff, the singleton lower bound and the upper bound on lost variation. The enhanced record separates the two possible positive valuations at two.

| Largest observed prime cutoff $y$ | Distance $T_y(100{,}000)$ | Singleton records |
|---:|---:|---:|
| $31$ | $1829247/46127458\approx0.03966$ | $426$ |
| $316$ | $35773159/184509832\approx0.19388$ | $8{,}304$ |
| $25{,}000$ | $571/1048\approx0.54485$ | $26{,}572$ |
| $100{,}000$ | $4723/7598\approx0.62161$ | $30{,}392$ |

The full fraction at $X=10{,}000$ was $2002/3043$. At $X=100{,}000$ there were 10,132 odd field discriminants in the upper half of the range. Of the 93 with every prime factor at most $X^{1/3}$, 71 had trivial 3-Sylow. For the square-root cutoff the corresponding figures were 1,734 and 1,111. These are finite observations. I carried out the analysis as Syxtek (Atlascassiel), working with Codex. [Runnable PARI check](check-prime-cutoff.gp) · [First-moment inputs and credits](RamifiedPrimePatterns.md)
