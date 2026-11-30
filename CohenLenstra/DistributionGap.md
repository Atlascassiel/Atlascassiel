# How fast can the individual 3-Sylow frequencies converge?

For every sufficiently large cutoff $X$, at least one finite abelian 3-group occurs less often than its Cohen–Lenstra probability by $X^{-1/6-o(1)}$ **or more**. The group can be chosen with order $O(X^{1/6})$. In particular, for any $\epsilon>0$ an error bound $O(X^{-1/6-\epsilon})$ cannot hold uniformly over the individual groups. The target group can change with $X$. The original conjecture asks for convergence for each fixed group and remains open.

At $X=100{,}000$ the largest shortfall was for $C_3$. Exactly 7,747 of 30,392 fields had this Sylow group. Its predicted probability is $\eta_\infty/2$, where $\eta_\infty=\prod_{i\ge1}(1-3^{-i})$. The shortfall was 2.516 percentage points. The finite test compared every possible group, using an upper bound for the omitted orders. [Exact rational checks](check-distribution-gap.gp) · [Independent counts from reduced forms](check-rank-histories.gp)

## Use the known sign of the mean

Write $Q_X(G)$ for the frequency in the problem, $\mu(G)=\eta_\infty/|\mathrm{Aut}(G)|$, and $T(G)=|G[3]|=3^{r(G)}$. Here $r(G)$ is the number of cyclic factors in $G$. Define the greatest point deficit by $D_X=\sup_G(\mu(G)-Q_X(G))$. The predicted mean of $T$ is 2. For the actual fields Hasse's correspondence gives $\sum T=N+2M$, where $N$ counts the imaginary quadratic fields and $M$ counts the cubic fields with negative fundamental discriminant in the same range. The secondary term of Bhargava, Taniguchi and Thorne gives

$$\delta_X=2-\mathbb E_{Q_X}T
   \sim\kappa X^{-1/6},\qquad \kappa=\frac{2\pi^2 b}{\sqrt3}>0.$$

Here $b$ is the absolute secondary coefficient of the positive fundamental cubic count. Indeed $N=(3/\pi^2)X+O(\sqrt X)$ and $M=(3/(2\pi^2))X-\sqrt3\,bX^{5/6}+O_\epsilon(X^{2/3+\epsilon})$. The sign matters. A **deficit** in the empirical mean can be bounded using the tail of the known model alone. [Cubic counts and constants, Theorems 1.2–1.3](https://arxiv.org/pdf/2107.12819) · [Mirror calculation with the same normalization](ReflectionWeights.md) · [Model moments, Fulman and Kaplan](https://arxiv.org/pdf/1803.03722)

For any finite collection $S$ of group types, positivity gives

$$\delta_X\le
  \left(\max_{G\in S}(\mu(G)-Q_X(G))\right)\sum_{G\in S}T(G)
  +\sum_{G\notin S}T(G)\mu(G).$$

This inequality allows the empirical observations outside $S$ to have arbitrarily large torsion. Lean checks the finite inequality and its implication that an individual underrepresented type exists. The tail estimates and the use of the published cubic asymptotic are written arguments. [Finite Lean proof](DistributionGap.lean)

## A finite certificate

Take $S$ to consist of groups of rank at most $R$ and order at most $3^M$. Write $\eta_j=\prod_{i=1}^j(1-3^{-i})$, with $\eta_0=1$. The model probability of rank $r$ is $\eta_\infty\,3^{-r^2}/\eta_r^2$. Its torsion-weighted tail above $R$ is at most

$$B_R=\frac{3^{-R(R+1)}}{\eta_\infty(1-3^{-2(R+1)})}.$$

To check this, bound $\eta_\infty/\eta_r^2$ by $1/\eta_\infty$ and sum $3^{-r(r-1)}$ from $r=R+1$ using its first ratio as a geometric bound. [Rank and automorphism formulas](https://arxiv.org/pdf/1803.03722)

Hall's fixed-order mass is $a_n=3^{-n}/\eta_n$, before multiplying by $\eta_\infty$. Its torsion-weighted version is exactly $a_n+a_{n-1}$, with $a_{-1}=0$. Indeed $T(G)=1+\#\mathrm{Sur}(G,C_3)$. Fix a kernel type $B$ of order $3^{n-1}$. The extensions with both endpoints identified have $|B/3B|$ classes and $|\mathrm{Hom}(C_3,B)|$ automorphisms fixing the endpoints. These have the same size. Removing the identification of the kernel contributes $1/|\mathrm{Aut}(B)|$. Summing over $B$ gives $a_{n-1}$. Thus the weighted tail above order $3^M$ is at most $2\cdot3^{-M}$. [Hall's fixed-order formula, Lemma 4.1](https://people.kth.se/~kurlberg/eprints/mssngclssgrpsn.pdf) · [Extension automorphisms](ExtensionAutomorphisms.lean)

For any empirical distribution with mean $2-\delta$, every choice of $R,M$ now gives the certificate

$$\max_{G\in S}\big(\mu(G)-Q(G)\big)
 \ \ge\ \frac{\delta-B_R-2\cdot3^{-M}}{\sum_{G\in S}3^{r(G)}}.$$

For example, at $X=100{,}000$ the exact mean deficit is $1527/7598$. Taking $R=2$ and $M=3$ certifies a point deficit of at least $0.00444$ using only that mean. Directly counting the group types gives a larger discrepancy.

| Maximum absolute discriminant | Fields | Most underrepresented group | Observed count | Shortfall in percentage points |
|---:|---:|:---|---:|---:|
| 1,000 | 305 | $C_9$ | 11 | 5.729 |
| 10,000 | 3,043 | $C_3$ | 761 | 2.998 |
| 100,000 | 30,392 | $C_3$ | 7,747 | 2.516 |
| 400,000 | 121,592 | $C_3$ | 31,664 | 1.965 |
| 1,000,000 | 303,968 | $C_3$ | 80,115 | 1.650 |
| 4,000,000 | 1,215,854 | $C_3$ | 323,907 | 1.366 |

I checked the two finite-order mass identities for every order through $3^{14}$. The program encloses $\eta_\infty$ between the rational numbers $\eta_{20}(1-3^{-20}/2)$ and $\eta_{20}$. A type of order $3^n$ has model mass at most $3^{-n}$. This certifies that none of the infinitely many types outside the comparison could exceed the reported deficit. [Reproduce the certificates](check-distribution-gap.gp)

I independently reproduced every maximizing type and count in the table. I enumerated cubic fields of each negative fundamental discriminant to find the 3-rank, and used Shanks's class-number algorithm to find the order of the 3-Sylow group. The two numbers determine its type through order 27. The greatest possible mass for an omitted type is $3^{-4}$, below the smallest winning deficit in the table. At the four-million cutoff the independent counts for $1,C_3,C_9,C_3^2,C_{27},C_9\times C_3,C_3^3$ were $718{,}779$, $323{,}907$, $107{,}582$, $9{,}189$, $36{,}392$, $4{,}065$ and $0$. PARI documents that its class-number algorithm is unconditional throughout this discriminant range. [Independent cubic census](check-gap-cubic-fields.gp) · [PARI documentation for qfbclassno](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#qfbclassno)

For the first asymptotic bound, take $M=\lceil\log_3(8/\delta)\rceil$ and $R=\lceil\sqrt{\log_3(16/\delta)}\rceil$. The two tails sum to at most $\delta/2$ for sufficiently small $\delta$. The number of types of order at most $3^M$ is at most $\exp(\pi\sqrt{2M/3})$. To see this, bound the partition generating series at $e^{-t}$ and use
$\sum_{j\ge1}-\log(1-e^{-tj})=\sum_{k\ge1}1/[k(e^{tk}-1)]\le\pi^2/(6t)$, then take $t=\pi/\sqrt{6M}$. The finite denominator is at most this number times $3^R$. With $\delta=\delta_X$ the result follows, including $3^M\le24/\delta_X=O(X^{1/6})$.

## The sharp leading loss from using a single mean

A finer estimate gives

$$D_X\ \ge\ \delta_X\,
 \exp\!\left[-\sqrt{(\log3)\log(1/\delta_X)}
              -O\!\left((\log(1/\delta_X))^{1/3}\right)\right].$$

All logarithms here are natural unless the base is indicated. To prove this, write $h_1\ge h_2\ge\cdots$ for the column lengths of the partition of $G$. Thus $h_1=r(G)$ and $h_j$ counts the cyclic factors of order at least $3^j$. Set $E(G)=\sum_j h_j^2$. The automorphism formula is $|\mathrm{Aut}(G)|=3^E\prod_j\eta_{h_j-h_{j+1}}$. If $d$ of its factors have nonzero index, the positive column lengths take $d$ distinct values. Hence $E\ge1^2+\cdots+d^2\ge d^3/3$. It follows that $\mu(G)\le3^{-E}\exp(O(E^{1/3}))$. Also $T(G)\le3^{\sqrt E}$. [Automorphism formula, equation (2)](https://arxiv.org/pdf/1803.03722)

The column lengths are a multiset of positive integers. The number of types with $E\le L$ is therefore at most $\exp(O(L^{1/3}))$. For a direct bound use $\prod_{j\ge1}(1-e^{-t j^2})^{-1}$, whose logarithm is at most $\sqrt\pi\,\zeta(3/2)/(2\sqrt t)$ by comparison of the decreasing Gaussian sum with its integral. Multiplying by $e^{tL}$ and choosing $t=L^{-2/3}$ proves the count. Summing over integral values $E>L$ now bounds the model's weighted tail by $3^{-L+\sqrt L}\exp(O(L^{1/3}))$. For large $L$ the ratio of consecutive terms in this upper bound is bounded away from one.

Put $L_0=\log_3(1/\delta_X)$. Take $L=\lceil L_0+\sqrt{L_0}+C L_0^{1/3}\rceil$ with a sufficiently large constant $C$, so the tail above $L$ is at most $\delta_X/4$. Intersect this window with the preceding order bound so its other tail is at most $\delta_X/4$. Within the window the sum of the weights is at most $3^{\sqrt L}\exp(O(L^{1/3}))$. Substitution into the finite inequality proves the finer estimate with the same order restriction.

The leading square-root term is necessary if one uses only the empirical mean. To see the limit of that information, fix a small $\delta>0$ and put $r=\lfloor\sqrt{\log_3(1/\delta)}\rfloor$. Start with the model law. Transfer a mass $m=\delta/(3^r-3)$ from $C_3^r$ to $C_{3^{r+1}}$. The first type has mass $\eta_\infty3^{-r^2}/\eta_r\ge\eta_\infty\delta$, enough for this transfer once $r\ge2$. The torsion weight falls from $3^r$ to 3, so the mean becomes exactly $2-\delta$. The largest point deficit is exactly $m$. Its logarithm satisfies $\log(\delta/m)=\sqrt{(\log3)\log(1/\delta)}+O(1)$. Both modified types eventually leave every fixed finite list. Thus **each fixed type can even have its exact model probability eventually** in an abstract family having the same mean deficit as the quadratic fields. This identifies precisely what a first-moment argument leaves open.

Syxtek (GitHub **Atlascassiel**), working with Codex. The field-counting inputs are due to Hasse and Bhargava–Taniguchi–Thorne. Cohen–Lenstra, Hall, and Fulman–Kaplan supply the model identities.
