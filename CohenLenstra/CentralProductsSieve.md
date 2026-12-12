# A logarithmic saving when the product is near $B^2$

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**For the central interval I use absolute values.** The useful variable is a complementary divisor $d$ of $|m|$ of size close to $B$. Once $d$ is fixed, four multiplicative character sums let us apply additional prime tests of small period. Averaging these tests gives a saving because one class of primes forces the weight to vanish, while only a third of the unit ratios in the other class give weight two.

This is the central estimate used in [the combined proof](CentralProducts.md). The [Lean file](CentralProducts.lean) verifies the weighted inequality in the argument. The analytic proof is given here.

## Precise upper bound

Put $\ell=\log B$, $U=\exp(\ell^{1/20})$, $Z=\ell^A$, with $A>2$ fixed, and
$$
C_*=16^{1000},\qquad \epsilon_0=1/(10^5 C_*),\qquad Y=\exp(\ell^{1-\epsilon_0}).
$$
We allow very large implicit constants. Write $b_0=(v,a,b,c)$ and $m=abc-v^3$. Let $J$ be a nonnegative step function of the scaled coordinates $b_0/B$, supported in a fixed box. Take its cells to be half-open cubes of side $B^{-1/100}$ in scaled coordinates. Assume $\int J\ll1$ and $J=0$ at all grid points with $m=0$. Let $P(b_0)\ge0$ have period $K\le B^{1/100}$ with primes at most $Z$. Let $\overline P$ be its mean modulo $K$.

Let $\mathcal H$ contain the squarefree $d$ with primes above $Z$ in $[B/U^3, B U^3]$. Require $d\mid m$, $(v,d)=1$, so $v,a,b,c$ are units at $d$. We sum over these pairs $(b_0,d)$ using weight $W=J(b_0/B)P(b_0)$. At $Z<p\le Y$, $p\nmid d$, define $u_p$ as follows.

* If $p\equiv2\bmod3$, set $u_p=0$ when $p\mid m$, and one otherwise.
* If $p\equiv1\bmod3$, set $u_p=2$ when $p\mid m$, $p\nmid v$ and $b/a$ is a cube modulo $p$. Set it to one otherwise.

Write $\omega_{>Y}(m)$ for the number of distinct primes above $Y$ dividing $m$. The estimate is
$$
\boxed{\displaystyle
\sum_{b_0,d} W\,\prod_{\substack{Z<p\le Y\\p\nmid d}}u_p\,
2^{\omega_{>Y}(m)}
\ll B^4\overline P\,\ell^{-1/10}.
}
\tag{1}
$$
The restriction $m\ne0$ applies in every expression involving its prime factors. There is no bound required on the pointwise size of $P$.

## Distribution at fixed complementary divisor

For any nonnegative mask $F$ of period $R\le B^{1/25}$ with $(R,d)=1$, use the complete mean $\overline F$. We have uniformly
$$
\sum_{d\mid m,\ (v,d)=1} J(b_0/B)F(b_0)
=B^4\left(\int J\right)\overline F
\left(\frac{\varphi(d)^3}{d^4}+O(B^{-1/5}/d)\right),
\tag{2}
$$
where here the sum is over primary tuples at fixed $d$. This also holds for a signed or complex mask with the error using $\overline{|F|}$.

To prove it, work cell by cell and in a single class modulo $R$. Each of the four coordinates runs over a progression of step $R$ with $L+O(1)$ terms, $L=B^{99/100}/R\ge B^{95/100}$. Detect $abc=v^3$ on units by averaging
$$
\chi(a)\chi(b)\chi(c)\bar\chi^3(v)
$$
over all Dirichlet characters modulo $d$, each extended by zero on nonunits. For the principal character, the unit count in each progression is $L\varphi(d)/d+O(\tau(d))$ by inclusion-exclusion. Its contribution after division by $\varphi(d)$ is $L^4\varphi(d)^3/d^4+O(L^4 B^{-1/5}/d)$.

For a nonprincipal character the sum in $a$ is $O(B^{1/2+o(1)})$. Indeed $R$ is invertible and reduces this to an interval sum up to translation and multiplication by a unit. For squarefree $d$, separate the primes with principal component by inclusion-exclusion. This costs at most $\tau(d)$ interval sums of a primitive character of conductor $r>1$ dividing $d$, since the removed factors are coprime to $r$. The finite Fourier coefficients of that primitive character are bounded by $\sqrt r$ in the unnormalized convention. At each prime this is the elementary Gauss sum bound obtained by squaring and changing variables by the ratio. At frequency zero the coefficient vanishes. Summing the geometric-progression bounds over the other frequencies gives $O(\sqrt r\log(2r))$.

For $b,c$, orthogonality gives a second moment over characters of at most $\varphi(d)L(1+L/d)$ up to a constant, from pairs in the same residue class modulo $d$. Apply Cauchy–Schwarz to these two sums, and use the trivial $O(L)$ bound on $v$. After the character average the nonprincipal contribution is at most
$$
B^{1/2+o(1)}L^2(1+L/d)\ll L^4 B^{-1/5}/d,
$$
since $d=B^{1+o(1)}$. This proves (2) by summing classes and cells.

## A short divisor bound

For any fixed $C>1$ and any selection of primes $\mathcal P$, write $\omega_{\mathcal P}$ for their count among the prime divisors. For $0<|m|\ll B^3$,
$$
C^{\omega_{\mathcal P}(m)}
\ll_C
\sum_{\substack{r\mid m,\ r\le B^{1/100}\\r\ {\rm squarefree},\ p\mid r\Rightarrow p\in\mathcal P}}
(C^{1000})^{\omega(r)} .
\tag{3}
$$
If the count is below 1,000 the empty product suffices with a constant. Otherwise multiply the smallest $\lfloor\omega_{\mathcal P}(m)/500\rfloor$ primes. Their product is at most $|m|^{1/500}$ and their number is at least $\omega_{\mathcal P}(m)/1000$.

For primes above $Z$ avoiding $d$, multiply (3) by $W$ and apply (2) at period $Kr$. At any prime the probability that $p\mid m$ is exactly $1/p$. There are $(p-1)^3$ solutions with $v$ a unit, and $p^3-(p-1)^3$ with $v=0$. Thus at fixed $d$ the total is at most
$$
\ll_C \frac{B^4\overline P}{d}
\prod_{\substack{p\le B^{1/100}\\p\in\mathcal P}}(1+C^{1000}/p).
\tag{4}
$$
We will use [Mertens' theorem in arithmetic progressions, K. S. Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf). In particular the reciprocal prime sum in either reduced class modulo 3 is $\frac12\log\log x+O(1)$ by taking logarithms. The product in (4) is $\ell^{O_C(1)}$ for arbitrary such $\mathcal P$.

## Combining the two prime ranges

In $u_p$ replace the value two by $8/3$ and keep zero and one. Let $P_1$ be the product of the resulting values. Let $Q_1=16^{\omega_{>Y}(m)}$. The fourth power of the summand in (1) is at most $(W P_1)^3(W Q_1)$ since $2^4\le(8/3)^3$. Therefore
$$
\left(\sum_{b_0,d} W\prod u_p\,2^{\omega_{>Y}(m)}\right)^4
\le \left(\sum_{b_0,d} W P_1\right)^3\left(\sum_{b_0,d} W Q_1\right).
\tag{5}
$$
For the [Lean inequality](CentralProducts.lean) restrict to positive summands first. The empty case is immediate and adding back the omitted nonnegative terms on the right preserves the bound.

### The product up to the sieve cutoff

For fixed $d$ expand $P_1$ as a product of $1+\xi_p$. Here $\xi_p$ is minus the determinant-zero indicator at inert primes and $5/3$ times the unit cube event at split primes. Each is supported on $p\mid m$. Truncate the expansion after $k=\lceil(\log\ell)^2\rceil$ chosen primes. The pointwise error is bounded by
$$
2^{-k} 6^{\omega_{\mathcal P}(m)},\qquad
\mathcal P=\{p:Z<p\le Y,\ p\nmid d\},
$$
since it is zero with at most $k$ participating primes, and otherwise the sum of absolute terms is at most $(8/3)^{\omega_{\mathcal P}(m)}$. Bound this error using (4). It saves every fixed inverse power of $\ell$.

Each retained product has period at most $KY^k\le B^{1/25}$ eventually because $\epsilon_0$ is fixed and positive. The complete absolute means in (2) sum to at most $\overline P\ell^{O(1)}$ by $\mathbb E|\xi_p|\le 2/p$ and independence of the residue coordinates at distinct primes. In these means restore all orders. The tail is at most $\overline P\,2^{-k}\prod(1+4/p)$ over the indicated primes. We therefore get the product of the complete local means, with smaller errors.

At a split prime exactly one third of the $(p-1)^3$ unit solutions give a cube ratio, by choosing $v,a,b$ freely and solving for $c$. Thus the two means are
$$
1-\frac1p\quad (p\equiv2\bmod3),\qquad
1+\frac{5(p-1)^3}{9p^4}\quad(p\equiv1\bmod3).
$$
Omitting the primes of $d$ changes their product by at most a bounded factor since $\sum_{p\mid d}p^{-1}\ll\ell/Z$. Taking logarithms, the coefficient of $\log\log Y-\log\log Z$ is $-1/2+5/18=-2/9$. Also $\log\log Z=o(\log\ell)$. Sum the bound over $d\in\mathcal H$ using $\sum 1/d=O(1+\log U)$. This yields
$$
\sum_{b_0,d}W P_1
\ll B^4\overline P\,\ell^{1/20-(2/9)(1-\epsilon_0)+o(1)}.
\tag{6}
$$

### The remaining primes

At fixed $d$ use (4) with $C=16$ on primes above $Y$ avoiding $d$. The primes dividing $d$ cost at most $16^{\omega_{>Y}(d)}$. The product in (4) is $O(\ell^{C_*\epsilon_0})$ by the reciprocal prime sum. To sum over $d$, expand
$$
16^{\omega_{>Y}(d)}=\sum_{\substack{r\mid d,\ r\ {\rm squarefree}\\p\mid r\Rightarrow p>Y}}15^{\omega(r)} .
$$
For any $r$, the sum of $1/d$ over its multiples in $[B/U^3,BU^3]$ is $\ll (1+\log U)/r$. The remaining product over $Y<p\le BU^3$ costs $O(\ell^{15\epsilon_0})$. This gives
$$
\sum_{b_0,d}W Q_1
\ll B^4\overline P\,\ell^{1/20+(C_*+15)\epsilon_0}.
\tag{7}
$$
By (5) the final exponent is at most
$$
1/20-(1-\epsilon_0)/6+(C_*+15)\epsilon_0/4+o(1)<-1/10
$$
for sufficiently large $B$. This proves (1). The extreme choice of $\epsilon_0$ makes this an asymptotic argument with no practical numerical threshold implied.

## Finite checks

The [program](check-central-products.py) enumerates all 2,170,713 primary residue tuples at the nine primes from 5 through 31. It checks the local means above exactly. For a second test it uses positive integers through $B$, cuts $Z=3$, $Y=13$, and $B^2/2\le g\le2B^2$. It excludes $m=0$, repeated primes above 3 and primes above 3 shared by $v,m$. It enumerates $g$ and independently enumerates the complementary divisors after removing the part at 2 and 3. It also checks the pointwise fourth powers and (5) with rational arithmetic.

| $B$ | Central pairs | Terms equal to zero | Signed sum | Sum of absolute values |
|---:|---:|---:|---:|---:|
| 8 | 999 | 657 | 256 | 544 |
| 12 | 5,359 | 2,996 | 876 | 3,528 |
| 16 | 15,735 | 9,596 | 2,670 | 9,270 |

These finite boxes illustrate the different weights. They do not estimate the limiting constant. Run **python -I -B check-central-products.py** to reproduce [the exact output](CentralProductsCheck.json). [Return to the signed sum](CentralProducts.md)
