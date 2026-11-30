# The mean 3-torsion after weighting by the class number

I obtain the same limiting mean, **two**, when each imaginary quadratic field receives weight $h(D)^s$, for every fixed real $s\ge0$. Here $h(D)$ is the class number, and the quantity being averaged is $T(D)=|\mathrm{Cl}(D)[3]|$. The result also holds within fixed ranges of class-number size and of the standardized number of ramified primes, as specified below. For the trivial group in the original conjecture, this gives a lower limiting proportion of one half within each such range. The exact proportion remains open. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

The mean also tends to two when counting **every field of class number at most $H$**, with no discriminant cutoff. At a fixed rational prime, ordering fields this way changes their splitting probabilities. For instance, at $q=3$ the limiting probabilities of splitting, ramification and inertia become $2/13,3/13,8/13$. The same mean of two holds inside each of these three parts.

Write $\mathcal D(X)$ for the negative fundamental discriminants of absolute value at most $X$. With

$$
M_s=\prod_p\left\{\frac1{p+1}+
\frac{p}{2(p+1)}\left[(1-1/p)^{-s}+(1+1/p)^{-s}\right]\right\},
$$

the joint moment is

$$
\sum_{D\in\mathcal D(X)}T(D)\,h(D)^s
\sim
\frac{6M_s}{(1+s/2)\pi^{2+s}}\,X^{1+s/2}.
$$

The same sum without $T(D)$ has half this leading coefficient. In particular, the leading coefficient of $\sum_D h(D)T(D)$ is

$$
\frac4{\pi^3}\prod_p\left(1+\frac{p}{(p+1)(p^2-1)}\right).
$$

These are consequences of the cubic-field count of Bhargava, Taniguchi and Thorne, the short Euler product theorem of Granville and Soundararajan, and Dirichlet's class number formula. Davenport and Heilbronn proved the original unweighted mean. [Cubic-field local specifications](https://arxiv.org/pdf/2107.12819) · [Granville and Soundararajan, Proposition 2.2](https://dms.umontreal.ca/~andrew/PDF/L1chi2002.pdf) · [Dirichlet's class number formula in this family](https://arxiv.org/pdf/0707.0237)

## Two ways of sampling fields

Let $P_X$ give equal weight to each $D$. Let $Q_X$ give weight $T(D)-1$, normalized to a probability. A field with trivial 3-torsion contributes zero to $Q_X$. Each index-three subgroup of its ordinary class group gives a cubic field of the same fundamental discriminant. Each such subgroup supplies two nontrivial characters. Thus $Q_X$ can also be sampled by choosing uniformly from the cubic fields with negative fundamental discriminant and retaining that discriminant. The total number of nontrivial characters is asymptotic to $N(X)=|\mathcal D(X)|\sim3X/\pi^2$.

Let $J_p$ be independent variables for all rational primes, with probabilities $1/(p+1)$ for zero and $p/(2(p+1))$ for each of $+1$ and $-1$. Put

$$
L_*=\prod_p(1-J_p/p)^{-1}.
$$

Its logarithm converges almost surely. The independent first-order terms have mean zero and summable variances. All remaining terms converge absolutely. Its $s$-th moment is $M_s$, since the expected Euler factors are $1+O_s(p^{-2})$ and the corresponding $2s$-th moments bound the tails uniformly in mean. The two weights $P_X,Q_X$ have the **same** joint weak limit

$$
\left(\frac{|D|}{X},\quad
      L(1,\chi_D),\quad
      \frac{\omega(D)-\log\log X}{\sqrt{\log\log X}}\right)
\ \Longrightarrow\ (R,L_*,Z).
$$

On the right, $R$ is uniform on $[0,1]$, $Z$ is standard normal, and $R,L_*,Z$ are independent. As usual, $\chi_D(p)=(D/p)$ and $\omega(D)$ counts the distinct prime divisors of $|D|$.

**Fixed local conditions.** Under $P_X$ the limiting law of each fixed set of $\chi_D(p)$ is the product law of the $J_p$, by counting squarefree radicands in progressions. Under $Q_X$, split quadratic primes correspond to the totally split and inert cubic rows together, inert quadratic primes to the partially split row, and ramified primes to the partially ramified row. After excluding total ramification everywhere, the three main masses are exactly those of $J_p$. This applies at 2 and 3 as well. The local main term factors. Replacing a discriminant cutoff $X$ by $rX$ for fixed $0<r\le1$ gives the independent uniform variable $R$. [Cubic local masses and uniform error](https://arxiv.org/pdf/2107.12819)

**Number of ramified primes.** Under either weight, the standard normal limit persists after fixing any finite collection $C$ of splitting conditions of positive density. For $P_X$ this follows by the squarefree moment argument. For $Q_X$, take a fixed moment order $k$ and $z=X^{1/(24k)}$. For any squarefree product $m$ of at most $2k$ primes below $z$ outside $C$, Theorem 1.3 of Bhargava, Taniguchi and Thorne gives the main factor $\prod_{p\mid m}1/(p+1)$ for $m\mid D$. After normalization, the error is $O_{C,\epsilon}(X^{-1/6}+X^{-1/3+\epsilon}m^{2/3})$. The secondary local factors have absolute value at most one. Each additional ramified prime costs at most $p^{2/3}$ in the uniform error. Expanding moments through order $2k$ introduces at most $O_k(z^{2k}(1+\log\log X)^{2k})$ times the largest error, which tends to zero for sufficiently small fixed $\epsilon$. There are at most $24k$ omitted prime divisors above $z$. The independent Bernoulli indicators have mean and variance $\log\log X+O_{C,k}(1)$ and normal limiting moments. This proves the assertion as in the squarefree case. Replacing $X$ by $rX$ changes the centering by $o(1)$. It follows that $R,Z$ and any fixed list of local symbols have the required joint limit. [Moment details for the field sample](OddOrderSize.md) · [Ramified-prime method of Lemke Oliver and Thorne](https://arxiv.org/pdf/1408.1018)

## Controlling the Euler product under the 3-torsion weight

Fix $y=(\log X)^{128}$. Use Proposition 2.2(2.1) of Granville and Soundararajan with $Q=X$ and $A=16$. Except for at most $X^{1/8}$ primitive characters, $L(1,\chi_D)$ equals the product over $p\le y$ times $1+O(1/\log X)$. A sum over complete periods gives the unconditional bound $L(1,\chi_D)\ll\log(2X)$. The class number formula then gives $T(D)-1\le h(D)\ll\sqrt X\log(2X)$. The exceptional characters therefore have total $Q_X$-probability $O(X^{-3/8}\log X)$. Their contribution to every fixed nonnegative moment of $L$ tends to zero. The estimate under $P_X$ follows at once. [Short product and its exception count](https://dms.umontreal.ca/~andrew/PDF/L1chi2002.pdf)

For $2\le z<y$, the logarithmic tail differs from $\sum_{z<p\le y}\chi_D(p)/p$ by $O(1/z)$. For distinct $p,q\le y$, the product $\chi_D(p)\chi_D(q)$ has zero primary mean under both weights. Under $Q_X$ its expectation is $O_\epsilon(X^{-1/6}+X^{-1/3+\epsilon}(pq)^{2/3})$, by the cubic table. Under $P_X$, counting the same conditions modulo $8pq$ by the squarefree expansion costs at most $O(pq/\sqrt X)$ after normalization. The diagonal terms are bounded by one. Expanding the square therefore bounds the mean squared logarithmic tail by $O(1/z)+X^{-1/6+o(1)}$ for both measures. For each fixed $z$, the short product already has the stated joint limit with $R$ and $Z$. Sending $z$ to infinity proves the joint weak convergence.

For convergence of the $s$-th moments, take $z=\sqrt{\log X}$. The joint distribution of the local symbols through $z$ differs from the independent discrete distribution in total variation by $X^{-1/6+o(1)}$ or less. Indeed there are at most $3^{\pi(z)}=X^{o(1)}$ joint patterns. All local specification factors in their error, as well as the modulus for counting squarefree radicands, are bounded by $\exp(O(z))=X^{o(1)}$. The two truncated products through $y$ and $z$ are at most $C\log y$ by Mertens. Hence the difference of their $s$-th powers is at most $C_s(\log y)^s$ times the **absolute difference of their logarithms**, by the mean value theorem for $s>0$. For $s=0$ the difference vanishes. The preceding mean-square bound makes the mean of this error $o(1)$. The local model through $z$ has $s$-th moment tending to $M_s$. These arguments hold for every fixed $s\ge0$, so using the moment of order $s+1$ also gives uniform integrability of the $s$-th powers.

For $D<-4$ the class number formula is $h(D)=\sqrt{|D|}L(1,\chi_D)/\pi$. The two exceptional unit groups change the sums by a bounded amount. Under either weighting the mean of $(h(D)/\sqrt X)^s$ thus tends to $M_s/((1+s/2)\pi^s)$, since $\mathbb E R^{s/2}=1/(1+s/2)$. Adding the contribution of the zero character to the nontrivial characters proves the stated joint moment.

## What this gives for the exact trivial 3-Sylow group

Take any fixed continuity region of positive limiting probability in the three coordinates $(|D|/X,L(1,\chi_D),(\omega(D)-\log\log X)/\sqrt{\log\log X})$. Continuity means its boundary has limiting probability zero. The mean of $T$ inside this region tends to two, because the field count and the nontrivial-character count have the same limiting fraction there. The same holds for weights $h^s$ in such a region with positive limiting weighted mass. It applies, for example, to a fixed interval of $h/\sqrt X$ and a fixed standardized ramification interval together.

It also applies to any fixed normal interval for the logarithm of the size of the square subgroup $A^2$, using the centering and scale in the odd-order size law. Indeed $\log h-\tfrac12\log X$ is tight under **both** weights by the joint limit above. Subtracting $(\omega(D)-1)\log 2$ reflects the normal variable, up to a term tending to zero on its standardized scale. [Centering and scale](OddOrderSize.md)

Write $r=\dim_{\mathbb F_3} A[3]$. For $j\ge1$, every field with $r\ge j$ contributes at least $3^j-1$ nontrivial characters. The upper limiting proportion of these fields in any of the preceding regions is at most $1/(3^j-1)$. In particular, the lower limiting proportion with **trivial 3-Sylow group** is at least $1/2$. In the unweighted field sample this rank bound also holds in each fixed positive-mass normal interval for the log of the **entire odd** class number. Its standardized size differs from the square-subgroup size by a quantity tending to zero in field probability. The symmetric difference between corresponding intervals therefore has density zero for fields, which suffices for the bounded rank indicator. Tightness of the extra 2-power under the nontrivial-character weight would be needed for the same argument about the unbounded mean of $T$ in those odd-order intervals.

## Ordering all the fields by class number

For all negative fundamental discriminants, without a bound on $|D|$, I obtain

$$
\sum_{h(D)\le H} T(D)\ \sim\ \frac{6\zeta(2)}{\zeta(3)}H^2.
$$

Soundararajan's unweighted constant is $3\zeta(2)/\zeta(3)$. The quotient therefore tends to two. The fields for which the 3-Sylow is trivial have lower limiting proportion at least one half in this ordering as well. [Soundararajan's unweighted count, Theorem 1](https://arxiv.org/pdf/0707.0237)

Here is the tail check needed to remove the bound on $|D|$. For any fixed $k>2$, the $Q_X$ and $P_X$ means of $L(1,\chi_D)^{-k}$ are bounded. For the truncated products the moment argument above also works with exponent $-k$. Their inverses are at most $\prod_{p\le y}(1+1/p)\ll\log y$, and the model inverse moments are finite since their Euler factors are $1+O_k(p^{-2})$. For the exceptional primitive characters use Siegel's bound $L(1,\chi_D)\gg_\delta |D|^{-\delta}$ and choose $k\delta<1/8$. Even after multiplying the $O(X^{1/8})$ exceptions by $T(D)\ll\sqrt X\log(2X)$ their inverse-moment contribution divided by $X$ tends to zero. One may also use Tatuzawa's bound with its at most one exceptional discriminant for fixed $\delta$ and absorb that single field separately. This argument makes no effective rate claim for the class-number cutoff. [Tatuzawa's theorem](https://www.jstage.jst.go.jp/article/jjm1924/21/0/21_0_163/_article/-char/en)

In a dyadic interval $Y<|D|\le2Y$, the condition $h(D)\le H$ forces $L(1,\chi_D)\le\pi H/\sqrt Y$, apart from the two fields with extra units. The preceding inverse moment bounds the sum of $T(D)$ in this interval by $O_k(Y(H/\sqrt Y)^k)$. Summing above $BH^2$ gives $O_k(H^2 B^{1-k/2})$, uniformly for $B\ge1$ and large $H$.

Below $BH^2$, the joint law of $|D|/(BH^2)$ and $L(1,\chi_D)$ applies. For fixed $B$, the count with weight $T-1$ divided by $H^2$ tends to $(3/\pi^2)\mathbb E\min(B,\pi^2/L_*^2)$. The boundary has probability zero because the uniform variable is independent of $L_*$. Sending $B$ to infinity gives $3\mathbb E L_*^{-2}$. The same computation holds for the zero character. Finally

$$
\mathbb E L_*^{-2}=\prod_p\left(1+\frac1{p(p+1)}\right)
=\frac{\zeta(2)}{\zeta(3)}.
$$

In this ordering the limiting local symbols at any fixed primes are independent with masses proportional to their former probabilities times $(1-J_q/q)^2$. The factor $L_*^{-2}$ is exactly the bias introduced by the new cutoff. Consequently

$$
\Pr(\text{split at }q)=\frac{(q-1)^2}{2(q^2+q+1)},\quad
\Pr(\text{ramified})=\frac{q}{q^2+q+1},\quad
\Pr(\text{inert})=\frac{(q+1)^2}{2(q^2+q+1)}.
$$

The zero and nontrivial characters give the same limiting local masses, so the average 3-torsion inside each fixed local specification still tends to two. Keeping the independent normal coordinate in the same calculation also preserves the normal limit for ramified-prime counts with centering $\log\log(H^2)$ and scale $\sqrt{\log\log(H^2)}$. This normal coordinate is independent of those local symbols in the limit.

## Checks

At $X=400{,}000$, the 121,592 fields gave $\sum h=23{,}662{,}027$ and $\sum hT=43{,}863{,}859$. Their class-number-weighted mean was 1.853766. The corresponding mean with weight $h^2$ was 1.861909. Both limits equal two by the proof above. I checked the cubic multiplicity against the quadratic group invariants at every discriminant. An independent count by reduced quadratic forms reproduced the unweighted first and second class-number sums at all four cutoffs. [Reproducible joint counts](check-three-class-number-moments.gp) · [Independent reduced-form enumeration](check-order-characters.py)

The mean leaves open how often each 3-rank occurs and how many higher powers of three divide an individual class-group order.

For the class-number ordering, I used Watkins's unconditional maximum absolute discriminant of 2,383,747 for $h\le100$. The census recovered all 42,272 fields. Their 3-torsion sizes sum to 77,876, giving mean 1.842260. At 3, 6,468 fields split, 9,833 ramified and 25,971 stayed inert. I certified the class groups of all 4,990 fields in this range whose class number was a multiple of nine. In every other field the class number alone determines the number of classes killed by three. [Watkins, Table 1](https://magma.maths.usyd.edu.au/~watkins/papers/smallcn.pdf) · [Complete class-number census](check-three-class-number-order.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex.
