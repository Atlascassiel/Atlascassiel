# The ramified primes in fields with trivial 3-Sylow group

Write $\omega(D)$ for the number of distinct rational primes dividing a negative fundamental discriminant $D$. I obtain three comparisons for the fields in the original discriminant ordering.

* Up to a cutoff $y=X^{1/(C\log\log X)}$, the entire vector of ramification indicators has a common independent-prime model for two ways of counting fields. One gives each field weight one. The other gives it one mark per nonzero class-group character to $C_3$. The error can be smaller than any specified inverse power of $\log X$ by increasing $C$.
* For each fixed $\alpha>0$, fields with trivial 3-Sylow and about $\alpha\log\log X$ ramified primes have the same logarithmic count exponent as all fields in that range. The precise window is given below.
* Give every field weight $z^{\omega(D)}$ for any fixed real $z>0$. A positive lower fraction of this weight belongs to fields with trivial 3-Sylow. For $z\ge1$ a lower bound for that fraction is $2^{-z}$. The known mean of 6-torsion gives the stronger $1/2$ at $z=2$.

Gauss's genus theory gives $2$-rank $\omega(D)-1$. The last comparison therefore allows an arbitrary fixed exponential weight on this rank. Existing work obtains moment bounds for mixed 2- and 3-torsion and an asymptotic for 6-torsion. The arithmetic input here is the uniform count of cubic fields of fundamental discriminant. The frequency conjecture for a fixed 3-Sylow still requires information beyond the first 3-torsion moment. [Bhargava, Taniguchi and Thorne](https://arxiv.org/abs/2107.12819) · [Chan, Koymans, Pagano and Sofos](https://arxiv.org/abs/2409.02080) · [Koymans, Lemke Oliver, Sofos and Thorne](https://arxiv.org/pdf/2512.21920)

## Comparing all the ramification flags at once

Use $W_0(D)=1,\ W_1(D)=|\mathrm{Cl}(D)[3]|-1$. Let $U_j=\sum_{|D|\le X}W_j(D)$ and let $\mu_j$ give $D$ probability $W_j(D)/U_j$. Both totals are asymptotic to $\kappa X$, where $\kappa=3/\pi^2$. Hasse's correspondence identifies $W_1(D)/2$ with the number of cubic fields of discriminant $D$. For squarefree $d$, put $g(d)=\prod_{p\mid d}(p+1)^{-1}$. Uniformly for $d\le X^{1/24}$, the common divisibility estimate is

$$
\left|\mu_j(d\mid D)-g(d)\right|
\ll_\epsilon X^{-1/6}+X^{-1/3+\epsilon}d^{2/3}.
$$

For cubic fields require partial ramification at $p\mid d$ and exclude total ramification at every prime. The main local probability is $1/(p+1)$, including at two. The secondary local factors are bounded in absolute size by a fixed constant after taking their product: they are probabilities for the required subset relative to the baseline excluding total ramification. The global secondary coefficient is negative. The remaining estimate follows from Theorems 1.3–1.4. The quadratic estimate is smaller by Proposition 4.2. Dividing by the respective totals accounts for the displayed normalization error. [Bhargava, Taniguchi and Thorne, Table 1 and Proposition 4.2](https://www.math.kobe-u.ac.jp/HOME/tani/dh-improved-public.pdf)

Write $L=\log\log X$. Fix $a>0$, choose $C$ so that $C(\log C-1)>a+5$, put $K=R=\lceil CL\rceil$, and set $y=\exp(\log X/(100CL))$. Give the primes $p\le y$ independent indicators with success probabilities $g(p)$. The total variation distance (half the sum of absolute differences of the pattern probabilities) from this product law is $O_a((\log X)^{-a})$ for either $\mu_j$.

To prove this, specify a set $S$ of successes with $|S|\le K$. Invert the divisibility counts by inclusion-exclusion on extra successes outside $S$, stopping after $R$ extras. The absolute Bonferroni remainder is at most the sum of the joint probabilities with exactly $R+1$ specified extras before exclusions. Each modulus arising here is at most $y^{K+R+1}\le X^{1/24}$ for large $X$. On summing over patterns each modulus occurs at most $2^{\omega(d)}$ times in each sum, for splitting its primes into successes and extras. The displayed divisibility errors summed with these multiplicities are $O(X^{-c})$ for some $c>0$.

Put $\lambda=\sum_{p\le y}g(p)=L+O(\log L)$. In the model the sum of the remainders is at most $e^\lambda\lambda^{R+1}/(R+1)!$. For either sample the probability of at least $K$ successes is at most $\lambda^K/K!+O(X^{-c})$, by the $K$th factorial moment. These bounds and the choice of $C$ give the claimed distance. In particular, for any moving collection of patterns of model probability at least $(\log X)^{-b}$, take $a>b$. The conditional mean of $|\mathrm{Cl}(D)[3]|$ tends to two, and the conditional lower fraction with trivial 3-Sylow is at least $1/2-o(1)$. This uses the pointwise inequality $\mathbf1_{3\nmid h(D)}\ge 1-W_1(D)/2$.

## Counting atypical numbers of ramified primes

Let $I(\alpha)=1-\alpha+\alpha\log\alpha$, $k=\lfloor\alpha L\rfloor$, and $J=\lceil C_\alpha L/\log L\rceil$ for a sufficiently large fixed $C_\alpha$. Then

$$
\#\{D:\ |D|\le X,\ 3\nmid h(D),\ k\le\omega(D)\le k+J\}
=X(\log X)^{-I(\alpha)+o(1)}.
$$

The plain count and the sum of $W_1$ over the same window have this exponent as well. For example at $\alpha=2$ the loss is $(\log X)^{-(2\log 2-1)+o(1)}$. The window grows more slowly than $L$. This argument does not give an estimate at one fixed value of the total $\omega(D)$.

In the product law the probability of exactly $k$ small successes is $\prod_{p\le y}p/(p+1)$ times the $k$th elementary symmetric sum of $1/p$. The latter is at most $(\sum 1/p)^k/k!$. For a lower bound use primes $L^2<p\le y$ and take $k$ independent samples with weights proportional to $1/p$. The excluded reciprocal-prime sum is $o(L)$ and the collision probability is $O(k^2\sum_{n>L^2}n^{-2}/(\sum_{L^2<p\le y}1/p)^2)=o(1)$. Stirling's formula gives probability $\exp(-I(\alpha)L+o(L))$. The same exponent holds uniformly for integers within $O(J)$ of $k$. Take $a>I(\alpha)+2$ in the pattern comparison.

If more than $J$ primes $>y$ divide $|D|$, the product of the smallest $s=\lfloor J/48\rfloor$ of them is at most $X^{1/24}$. Summing the divisibility estimate over possible products bounds this exceptional probability, in either measure, by $(\sum_{y<p\le X}g(p))^s/s!+O(X^{-c})$. The sum over primes is $O(\log L)$. Taking $C_\alpha>48(I(\alpha)+2)$ makes this negligible compared with the model probability at $k$. Fields with exactly $k$ small successes outside the exception supply the lower count, using the pointwise inequality above. For the upper count it suffices to sum small-success counts between $k-J$ and $k+J$ and add the exception.

## A positive lower fraction for every fixed rank weight

Let $T_z(X)=\sum_{|D|\le X}z^{\omega(D)}$. The squarefree Euler product gives

$$
T_z(X)\sim\kappa C_z X(\log X)^{z-1},\qquad
C_z=\frac1{\Gamma(z)}\prod_p
\left(1+\frac{z-1}{p+1}\right)(1-1/p)^{z-1}.
$$

Indeed odd fundamental discriminants have $|D|\equiv3\bmod4$. The even ones have magnitude $4n$ with odd squarefree $n\equiv1\bmod4$, or $8n$ with any odd squarefree $n$. Splitting the odd series by the character modulo four makes the principal Euler product $\prod_{p>2}(1+zp^{-s})$ appear with coefficient $(z+2)/4$ at $s=1$. The twisted series has zero prime mean and lower order. Selberg–Delange gives the displayed constant. [Granville and Koukoulopoulos on the Selberg–Delange method](https://link.springer.com/content/pdf/10.1007/s11139-018-0119-3.pdf)

For $z>1$, expand the weight as $\sum_{d\mid D}\mu^2(d)(z-1)^{\omega(d)}$. Keep only $d\le Q=X^{1/2-\delta}$ for fixed $0<\delta<1/2$; all terms on trivial fields are positive. For each $d$ use the plain divisible-field count minus half the nonzero-character count as a lower bound. Its main term is $\kappa Xg(d)/2$, and the cubic secondary term contributes with favorable sign. The sum of absolute cubic errors, with weights at most $O_{z,\epsilon}(d^\epsilon)$, is $O_{z,\epsilon}(X^{2/3+\epsilon}Q^{2/3+\epsilon})$ by Theorem 1.4. The quadratic errors are smaller. The positive multiplicative sum $\sum_{d\le Q}\mu^2(d)(z-1)^{\omega(d)}g(d)$ is asymptotic to $C_z(\log Q)^{z-1}$ by its Euler product and partial summation (equivalently the positive-coefficient Tauberian theorem). Relative to $T_z$ this gives at least $\tfrac12(1/2-\delta)^{z-1}$ in the limit inferior. Send $\delta$ to zero. At $z=1$ apply the unweighted inequality directly.

For $0<z<1$ take $y_0=X^{1/u}$ for a sufficiently large fixed $u$. Forbid any subset of the primes through $y_0$. The fundamental lemma of the sieve with level $X^{1/24}$ bounds the surviving $W_j$-mass between $0.9$ and $1.1$ times $U_j\prod_{\rm forbidden}(1-g(p))$, for large $X$. The error bounds are uniform in the subset: the sieve dimension is at most one by Mertens's theorem, $u/24$ can be chosen large, and the summed remainder from the local divisibility estimate is a power saving. The product is bounded below by a constant times $1/\log X$. Subtracting half the upper $W_1$-bound from the lower plain bound gives a positive constant times $X\prod_{\rm forbidden}(1-g(p))$ trivial survivors. [Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 19.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Now forbid each prime independently with probability $1-z$. The probability a field survives is $z^{\omega_{\le y_0}(D)}$; the mean product on the right is $\prod_{p\le y_0}(1-(1-z)g(p))\asymp_z(\log y_0)^{z-1}$. At most $u$ prime divisors of $|D|$ exceed $y_0$. Multiplying the lower bound by $z^u$ proves that the total weight on trivial fields is $\gg_z X(\log X)^{z-1}$. The reverse bound follows from $T_z$.

## Exact finite checks

Through $X=100{,}000$ I checked all 30,392 fields in the original sample. They carried 24,284 nonzero 3-characters; 18,892 had trivial 3-Sylow. An independent list of cubic fields reproduced every character count. With flags through 31, the total variation distances from the independent model were 0.020114 for plain fields and 0.039207 for marked fields. The distance between the two samples was 0.034710. I checked the exact inclusion-exclusion inequalities at every one of the $2^{11}$ patterns.

| Weight $z$ | Exact weighted fraction with trivial 3-Sylow |
|---:|---:|
| $1/2$ | $270247/439414$ |
| $1$ | $4723/7598$ |
| $2$ | $9005/14276$ |
| $3$ | $77698/122111$ |

I carried out the comparisons and checks as Syxtek (Atlascassiel), working with Codex. The analytic bounds are written arguments, and the finite data are reproducible with PARI/GP. [Computation](check-ramified-patterns.gp) · [Earlier comparison with a marked divisor](GenusMarkedThree.md)
