# The full weighted count through products of size $B^{2-\eta}$

I extended the auxiliary average to $B^{5/2-\eta}$ on a restricted part of the larger products. The [new calculation](DualCubicCount.md#the-remaining-signed-sum) separates the primary character sum, the contribution from primes outside the determinant and the remaining larger products.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**I can bound the combined effect of the extra prime tests when the product of their primes is at most $B^{2-\eta}$, for every fixed $0<\eta<1$.** This includes all tested prime powers, the fundamental discriminant condition, primitive ideals and the actual integer middle coefficients for reduction. I make the auxiliary size cuts depend on $\eta$. Their cost on genuine representations is a power saving. The [signed sum through this threshold](#step-5-recover-the-main-term-with-a-power-saving) has leading term $12X/\pi^2$ with a power-saving error.

The remaining term is a signed sum over **larger products**. Proving that it is $o(X)$ would give the predicted second moment of 3-torsion. The [full Cohen–Lenstra problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) asks for the limiting frequency of every finite abelian Sylow group at every odd prime.

The proof combines [Carlo Pagano's rank-two parametrization and estimates, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), my [local masses](RankTwoMass.md), [cubic Fourier transform](CubicResidueFourier.md), and [finite inversion](DeterminantSieve.lean). The new [local proof](LongProductsResidues.md) gives the necessary digit estimates. [Four Lean identities](LongProducts.lean) and [exact residue checks](LongProductsCheck.json) support that proof. This analytic estimate is a written argument, with no claim of formal or independent verification of the entire result.

## Statement and conventions

Let $X=B^4$. Take fixed $A\ge1$, $0<\eta<1$, and put
$$
Z=(\log B)^A,\qquad \tau=\eta/10000,\qquad h=\tau/(10^5 A),\qquad Q=B^{2-\eta}.
$$
All $o(1)$ in exponents refer to $B\to\infty$ with $A,\eta$ fixed. The deliberately small $h$ leaves room to sum the errors. Use the [integer test](RankTwoReconstruction.md#the-integer-test) with seven integers $b_0=(v,a,b,c)$, $n=(x,y,z)$ and three middle coefficients $\ell_i$. Write $m=abc-v^3$, $Y_i=A_i/m$ and $D=F/m^4$. Before all prime tests are imposed these may be rational. The primary coordinates in the real region have size $O(B)$ and the auxiliary coordinates $O(B^2)$.

For a finite set $T$ of primes above $Z$, let $q(T)=\prod_{p\in T}p$. Test the primes up to $Z$ and those of $T$. For a nonzero rational $t$, let $[t]$ be the product of $p^{\mathrm{ord}_p(t)}$ over tested primes and $[t]_Z$ the corresponding product through $Z$ only. The count $S_h(T)$ uses the [same real and local conditions](RankTwoMass.md#put-the-middle-coefficients-into-the-count) and the same weight as the [earlier mixed count](DeterminantSieve.md#controlling-interactions-between-additional-primes), with the following size restrictions replacing the earlier ones.
$$
\begin{aligned}
 |m|&\ge B^{3-h},\qquad Y_i\ge B^{2-h},\qquad N_i=[2Y_i]\le2Y_i,\\
 d^\sharp&=[m]_Z\prod_{p\in T}p^{\max(\mathrm{ord}_p(m)-1,0)}\le B^h.
\end{aligned}
$$
In particular require $X\le-D<2X$, $v>0$, $abcxyz\ne0$ and $0<|\ell_i|<Y_i<(\ell_i^2-D)/(4Y_i)$. The local tests are the core tests of the [local proof](LongProductsResidues.md#separate-the-local-weight), including the earlier stated 2-adic convention at 2, and the two congruences for each $\ell_i$. Each accepted ten-tuple gets weight
$$
\frac{[m]^2}{m^2}\prod_{i=2}^4\frac{N_i}{2Y_i}.
$$
Define the mixed correction $M_h(T)=\sum_{U\subseteq T}(-1)^{|U|}S_h(T\setminus U)$. In particular $M_h(\varnothing)=S_h(\varnothing)$. The estimate is
$$
\boxed{\displaystyle
\sum_{\substack{T\ne\varnothing\\q(T)\le Q}}|M_h(T)|\ll_{A,\eta} X/Z .
}
$$
The absolute value is taken **after** summing the contributions of individual tuples for each $T$.

The earlier bound on the full weights used $q(T)\le B^{1/(8192A)}$ with different cuts. The previous $B^{2-\eta}$ Fourier result alone applied to good-prime direction counts. To get this range for the full weights I average the three longer coordinates first. This leaves one oscillating term on the four shorter coordinates. The other terms either have small period or require an extra congruence in a lifting digit.

## A check on an actual field

For $D=-3640387$ the [previous field enumeration](RankTwoReconstruction.md#reproduce-the-finite-checks) gives thirteen planes. One representation is
$$
(v,a,b,c,x,y,z)=(15,8,8,-20,187,377,-445),\qquad m=-4655=-5\cdot7^2\cdot19 .
$$
It gives $(Y_i)=(401,601,941)$, $(\ell_i)=(123,-305,-751)$ and $u=-9383$. All three norms are coprime to $5,7,19$ and so is $D$. Here is the effect of checking each prime on the determinant and core tests only.

| Prime | Case | $U_p$ | $V_p$ | $\sum_j H_{p,j}$ | $W_p$ |
|---:|---|---:|---:|---:|---:|
| 5 | Also divides $v$ | 0 | 24 | 0 | 25 |
| 7 | Occurs twice in $m$ | $337/6$ | $-343/6$ | 2,401 | 2,401 |
| 19 | Occurs once, all primary coordinates are units | $6841/18$ | $-361/18$ | 0 | 361 |

As a finite check of Step 2, take just these three primes and set the allowance for the extra repeated factors to one. Every subset containing 7 then fails the allowance. The mixed correction to the core weight is $-(25-1)(361-1)=-8640$. With allowance seven the mixed correction is $(25-1)(2401-1)(361-1)=20736000$. The program gets both answers by direct enumeration of the eight subsets and independently by the 27 choices of $U,V,H$. This example isolates the arithmetic expansion. It does not impose the asymptotic real cuts or multiply by the real length factors.

## Preliminary bounds

All integer sums below can be taken in fixed boxes in the scaled variables $b_0/B,n/B^2$. The primary box has $O(B^4)$ points and the auxiliary box $O(B^6)$. In auxiliary upper bounds, a normalized count means the count divided by $B^6$, up to fixed box constants. We may restrict to $vabc m\ne0$ in arithmetic estimates before smoothing.

We use the following elementary facts throughout.

1. The divisor count of a nonzero integer of size $B^{O(1)}$ is $B^{o(1)}$. So is $C^{\omega(d)}$ for fixed $C$ and $1\le d\le B^{O(1)}$, where $\omega$ counts distinct prime factors. In particular $\sum_{d\le B^2} C^{\omega(d)}/d=B^{o(1)}$. For any one nonzero integer $D_0$ of polynomial size, the number of positive integers up to $B^C$ supported on its primes is $B^{o(1)}$. Indeed use $B^{C\epsilon}\prod_{p\mid D_0}(1-p^{-\epsilon})^{-1}$ for arbitrary fixed $\epsilon>0$, since $\omega(D_0)=o(\log B)$.
2. Call a primary tuple exceptional if
$$
\operatorname{rad}(\gcd(v,|m|))\prod_{p^2\mid m}p>B^{\tau/16}.
$$
Here $\operatorname{rad}$ is the product of distinct prime divisors. There are $O(B^{4-\tau/96+o(1)})$ such tuples. If the second product exceeds $B^{\tau/32}$, count $m$ divisible by $s^2$ for $s>B^{\tau/32}$, then factor $m+v^3=abc\ne0$ at fixed $v$. The cost is $B^{4+o(1)}\sum_{s>B^{\tau/32}}s^{-2}$. Otherwise at least one of $\gcd(v,|a|),\gcd(v,|b|),\gcd(v,|c|)$ exceeds $B^{\tau/96}$, since $p\mid v,m$ implies $p\mid abc$. Counting common multiples proves the claim.
3. Suppose we have nonnegative weights on $n\bmod r$ with $r$ squarefree and $r\le Q$. The normalized auxiliary count is at most a constant times the complete mean. Given any residue, write $n=n_0+r u$. The available length in each coordinate of $u$ is comparable to $B^2/r\ge B^\eta$ in the enclosing box. Some primes dividing $r$ may additionally restrict one lifting digit as in the [local table](LongProductsResidues.md#separate-the-local-weight). If their product is $L$, at least one coordinate is restricted at primes of product $\ge L^{1/3}$. Fix the other two coordinates. At each of these primes $r/p$ is a unit, so at most four residues of the chosen coordinate of $u$ are possible modulo $p$. By the Chinese remainder theorem the conditional proportion is
$$
\ll B^{o(1)}\big(L^{-1/3}+B^{-\eta}\big).
$$
The choice of coordinate may be made after fixing $n\bmod r$. All uses allow a bounded number of alternatives per prime. This costs $B^{o(1)}$ across one product. When we impose a higher prime power directly, the ordinary comparison with the complete mean still holds for any period $\le B^2$.

## Step 1. Replace the three middle-coefficient counts by lengths

Write $s_0=\sqrt{-D}/2$. At the tested primes the core conditions specify a single coset for each $\ell_i$ modulo $N_i$. Use the [normalized length](RankTwoMass.md#the-real-place) $W(Y_i/s_0)$ of its real intervals. For a fixed seven-tuple the error after multiplying the three normalized integer counts and imposing the caps $N_i\le2Y_i$ is at most
$$
C\min\left(1,\sum_i N_i/Y_i\right)
$$
when compared with $\prod_i W(Y_i/s_0)$ without the caps. This follows by counting integers in at most two intervals per row. If a cap fails, the product of lengths is at most one. Both expressions vanish unless $0<Y_i<\sqrt{-D/3}$.

We need this approximation **summed over the mixed corrections**. At a fixed seven-tuple, a prime above $Z$ not dividing $m F A_2 A_3 A_4$ changes neither version of the summand. Every factor in this integer is nonzero on the real region. The alternating difference vanishes if $T$ contains such a prime. Thus there are at most $B^{o(1)}$ participating pairs $(T,U)$, $U\subseteq T$, for this tuple. In bounding each term absolutely, regard $T\setminus U$ as the selected extra primes.

Let $g$ be the product of selected primes with $\mathrm{ord}_p(m)=1$. At these primes majorize the weight $W_p$ of the local proof by $K_p$, a function modulo $p$ of bounded mean over $n$. For unit $v$ it is $p^2$ on the directions and the zero triple, zero elsewhere. For $p\mid v$ use the exceptional chart. All other determinant weights together cost at most $B^{4h}$, since $j\le2(j-1)$ for $j\ge2$ and $d^\sharp\le B^h$. The reciprocal of the scaled $m^2$ costs at most $B^{2h}$. At fixed $b_0$ the products $g$ divide $m$ and have only $B^{o(1)}$ choices. The normalized average of $\prod_{p\mid g}K_p$ over the box is $B^{o(1)}$ by fact 3.

We can therefore charge all exceptional primary tuples an error $O(XB^{6h-\tau/96+o(1)})$. When every $N_i\le B^{2-\eta/2}$ the interval error saves $B^{-\eta/2+h}$, which also suffices. The next four estimates handle larger $N_i$ for nonexceptional tuples. We need only a power saving greater than $6h$. In the estimates we have already taken out the factor $B^{6h+o(1)}$ just described. We keep the weights $\prod_{p\mid g}K_p$ in the auxiliary average. When using a single-row test at a prime dividing $m$, we retain its local integrality before dropping any of the other tests.

### Which row valuations can be large?

Fix a row $i$ and call primes dividing $mvabc$ special in this argument. Their set depends only on the primary tuple. Write $k_p=\mathrm{ord}_p(Y_i)\ge0$ at each tested prime. The factor 2 in $N_i$ costs only a constant.

* **Small nonspecial primes.** If $\prod_{p\le Z,\ p\nmid mvabc}p^{k_p}>B^\tau$, extract a divisor $s$ between $B^\tau$ and $B^{2\tau}$ by multiplying one prime at a time. This divisor is coprime to $g$. By the [linear congruence bound](LongProductsResidues.md#two-bounds-for-large-middle-coefficient-moduli) the condition $s\mid Y_i$ locally has probability $\le B^{o(1)}/s$. Use period $gs\le B^2$. Summing over $Z$-smooth $s$ costs at most $B^{-\tau/(2A)+o(1)}$ by the [smooth-divisor bound](DeterminantSieve.md#local-estimates-used-in-the-proof).
* **Special primes up to $B^\tau$.** If their tested contribution exceeds $B^\tau$, choose $s$ in the same interval supported on these primes. It has $B^{o(1)}$ possibilities by fact 1. Again $gs\le B^2$, also when the prime powers overlap. Outside $g$ the single-row bound is at most $2(k_p+1)p^{-k_p/2}$ at each prime dividing $s$, using here the exponent in $s$. Within $g$ and for $p\nmid v$ the improved bound including $K_p$ is $O((k_p+1)p^{-k_p})$. At $p\mid g,v$ use the first bound times $p^2$. The product of those $p^2$ is at most $B^{\tau/8}$ by nonexceptionality. Thus the normalized cost for this case is at most $B^{\tau/8+o(1)}s^{-1/2}$ per $s$, giving $B^{-3\tau/8+o(1)}$ in total.
* **Special primes above $B^\tau$.** There are $B^{o(1)}$ candidates. A tested such prime dividing $m$ must be in $g$ with $p\nmid v$ by nonexceptionality. On the zero triple its weighted first-digit cost is $1/p$. On a nonzero direction $p\mid Y_i$ fixes one lifting digit. Use fact 3 with $r=g$. If instead $p\nmid m$, use $r=gp\le Q$ and the nonzero quadratic $A_i$ modulo $p$ to obtain cost $O(1/p)$ before other weights. Thus having any $k_p>0$ here saves at least $B^{-\tau/3+o(1)}$.
* **Nonspecial primes above $Z$.** Their first powers contribute at most $Q$. Let $u$ be the product of those with $k_p\ge2$. If $u>B^\tau$, then $gu\le Q$. For each $p\mid u$, the first-digit equation $A_i=0$ has probability $O(1/p)$. Its singular part is only the zero triple because $p\nmid vabc$ and $p>3$. On the other triples $p^2\mid A_i$ restricts a lifting digit. If the product of the singular primes exceeds $B^{\tau/2}$, their probabilities $p^{-3}$ save at least $B^{-\tau}$ relative to the bound $1/u$. Otherwise fact 3 saves $B^{-\tau/6+o(1)}$ relative to $1/u$. Sum using $\sum_{u\le Q} C^{\omega(u)}/u=B^{o(1)}$. If $u\le B^\tau$ but the product of the powers beyond the first exceeds $B^{4\tau}$, choose a divisor $s$ of that excess in $[B^{4\tau},B^{5\tau}]$. It has radical at most $B^\tau$. There are at most $B^{\tau+o(1)}$ choices by fact 1 applied to each radical. Use $gs\le B^2$, with $s$ coprime to $g$, and the linear bound $B^{o(1)}/s$. This costs $B^{-3\tau+o(1)}$.

In applying these bounds the exceptional events can be enlarged to the union over the displayed $g,s,p,u$. The pointwise divisor bound on participating $(T,U)$ permits this even when that list depends on $n$. Outside the four exceptional cases $N_i\le 2 Q B^{6\tau}<B^{2-\eta/2}$. This proves a power-saving error in Step 1.
## Step 2. Expand each extra prime and remove large products of error terms

Now the seven-variable real weight, in scaled coordinates, is
$$
\Psi=\mathbf1_{\rm region}\,|m/B^3|^{-2}\prod_i W(Y_i/s_0).
$$
The region keeps the real tests and lower cuts and uses $Y_i<\sqrt{-D/3}$ instead of the middle-coefficient inequalities. This weight is supported in a fixed box and bounded by $B^{2h}$. The integer sum has a prefactor $B^{-6}$ from $1/m^2$, so replacing all seven sums by integrals gives scale $X=B^4$. Write $C_X=X\int\Psi$. The [real integral and its boundary estimate](RankTwoMass.md#the-real-place) give
$$
C_X=\frac{\pi^6}{108}X+O(X B^{-h/9}).
$$
In the boundary argument use $B^{-h}$ in place of $B^{-1/16}$. On each coordinate line the total variation of $\Psi$ is $O(B^{2h})$ uniformly. Indeed every superlevel set on a line is a union of a bounded number of intervals and points. The real conditions use only a fixed list of polynomial comparisons and square roots of bounded algebraic complexity. Split by signs and square to remove the radicals. Integrating the variations of the superlevel indicators gives the claim.

For each extra prime use the [local decomposition](LongProductsResidues.md#separate-the-local-weight)
$$
W_p=1+U_p+V_p+\sum_{j\ge2}H_{p,j}.
$$
For a fixed $T$ its mixed difference is now precisely the sum over partitions of $T$ into primes carrying $U,V,H$, with **no constant choice**. In the $H$ part specify the exponents $j\ge2$. The restriction is
$$
d_s E\le B^h,\qquad d_s=[m]_Z,\qquad E=\prod_{p\text{ carrying }H}p^{j-1}.
$$
Indeed, a selected prime with exponent zero or one has no cost in $d^\sharp$. In its higher strata the weight is an $H$ term with the indicated cost. Any prime with a constant choice cancels against leaving it out. This argument requires that the three $N_i$ caps have already been removed in Step 1.

For this expansion let $g$ be the product of $U$ primes and $r$ the product of $V$ primes. We first bound all contributions with $r>B^\tau$ absolutely. Fix $b_0$. The $g$ and $H$ primes divide $m$ and there are $B^{o(1)}$ possible choices, as nonzero $H_{p,j}$ fixes $j$. Bound the small-prime and $H$ weights together by $B^{4h}$ and the real weight by $B^{2h}$. Use the local table and fact 3 at modulus $gr\le Q$.

For ordinary $V$ majorants the first-digit means are bounded by
$$
C\left(p^{-2}+p^{-1}\mathbf1_{p\mid mvabc}
+\mathbf1_{p^2\mid m\ \mathrm{or}\ p\mid\gcd(v,m)}\right).
$$
Those carrying a lifting restriction have first-digit means at most $C(p^{-1}+\mathbf1_{p\mid m})$. These bounds are summable over products up to $Q$ with total $B^{o(1)}$. The primes of $mvabc$ contribute a bounded factor per prime. On the others use fact 1 with $C^{\omega(r)}/r$. Thus exceptional primary tuples again give a power saving.

For nonexceptional tuples, if the product of the primes marked for a lifting digit exceeds $B^{\tau/4}$, fact 3 saves at least $B^{-\tau/12+o(1)}$. Otherwise the ordinary $V$ primes have product $>B^{3\tau/4}$. After deleting primes dividing $m$ twice or dividing both $v,m$, the remaining ordinary product is still $>B^{\tau/2}$. Insert its square root times $B^{-\tau/4}$ as an upper bound for one. The new ordinary factors are $O(p^{-3/2})$ away from $mvabc$ and $O(p^{-1/2})$ on the remaining primes dividing it. Summing costs $B^{o(1)}$ in addition to $B^{-\tau/4}$. In both cases the saving exceeds the discarded $B^{6h}$.

## Step 3. Average the auxiliary triple for the remaining terms

Now $r\le B^\tau$. Fix $d_s$, with its exact valuations on its prime divisors, and choose the $V,H$ factors as above. At every $p\le Z$ outside $d_s$ require $e=0$ and the core tests, with local mean $b_p$. Truncate inclusion-exclusion for failures at orders $0,\ldots,k-1$, counting the empty subset as order zero, where
$$
k=\left\lfloor\frac{\tau\log B}{\log Z}\right\rfloor .
$$
The pointwise absolute remainder is bounded by the sum of all products of $k$ failure indicators. This follows from the alternating binomial identity, so it also bounds the error after multiplication by a signed weight.

Write $f_\alpha(b_0,n)$ for the whole periodic coefficient **except the $U$ factors** in any resulting term, including the order $k$ majorants. Its period $K$ can be taken coprime to $g$. The small prime factors dividing $d_s$ have combined period dividing $d_s^8$. The failures use period at most $Z^{4k}$, the $V$ primes use $r^8$ and the $H$ primes use at most $E^{12}$ since $4j+4\le12(j-1)$ for $j\ge2$. Hence
$$
K\le B^{12\tau+12h}\le B^{13\tau}.
$$

Write $\mu_\alpha$ for the complete mean of $|f_\alpha|$ on the seven coordinates. The sum of the $\mu_\alpha$, counting each choice of the non-$U$ primes, their assigned terms and the small-prime specifications once, is $B^{o(1)}$. Indeed the small-prime exponent choices cost at most $\prod_{p\le Z}(1+\sum_{j\ge1}a_{p,j})$, and the failure choices cost at most $\prod_{p\le Z}(1+1-b_p)$. The [local bounds](LongProductsResidues.md) at the extra primes give a factor at most $1+O(p^{-2})$ each. For order $k$ alone the failure product can be replaced by
$$
\frac{(\sum_{p\le Z}(1-b_p))^k}{k!}
\le B^{-\tau/A+o(1)}.
$$
Here $1-b_p=O(1/p)$ and $\log k=(1+o(1))\log\log B$. These comparisons of nonnegative quantities permit dropping restrictions on the prime sets.

At fixed $b_0$, the auxiliary period $gK$ is at most $B^{2-\eta+13\tau}$. The complete mean of the product in $n$ factors as
$$
\overline f_\alpha(b_0)\Delta_g(b_0),\qquad
\overline f_\alpha=\mathbb E_n f_\alpha,\qquad
\Delta_g=\prod_{p\mid g}\Delta_p .
$$
For the absolute mean use $\mathbb E_n|f_\alpha|$ times $C^{\omega(g)}\mathbf1_{g\mid m}$. For $m\ne0$ the sum of these latter multipliers over $g$ is $B^{o(1)}$. The average of $\mathbb E_n|f_\alpha|$ in the primary box is $O(\mu_\alpha)$ by $K<B$. Thus the order $k$ remainder costs $O(XB^{2h-\tau/A+o(1)})$ using only the supremum of $\Psi$ and a complete-box upper bound.

For orders below $k$, replacing the auxiliary grid by its integral times the complete mean has total error
$$
O\left(X B^{2h-\eta+13\tau+o(1)}\right).
$$
Indeed for each residue vector the scaled mesh is $gK/B^2$. The error in the grid sum times cell volume is $O(B^{2h}gK/B^2)$ by the line variation estimate, replacing one coordinate at a time. Multiply by the absolute mean just bounded and sum. This leaves the primary sum with scaled weight $\Phi(b_0/B)=\int\Psi(b_0/B,u)\,du$. It retains the same support, supremum and line variation bounds up to constants.

## Step 4. The cubic term cancels

The terms with $g>1$ use the [smooth Fourier estimate](CubicResidueFourier.md#cancellation-for-squarefree-moduli). For every fixed smooth compactly supported $J$ on $\mathbb R^4$ it gives
$$
\left|\sum_{x\in\mathbb Z^4}J((x-x_0)/L)\Delta_g(x)\right|
\ll_{\epsilon,J}L^{2+\epsilon}\qquad(1<g\le L^2).
$$
The bound is uniform in $x_0$. The character factor $\Delta_g$ is invariant under common scaling by any unit modulo $g$. These are the only Fourier input and invariance needed.

Smooth $\Phi$ by convolution with a nonnegative smooth kernel of integral one and scaled width $B^{-\lambda}$, $\lambda=100\tau$. The unweighted mean absolute change on the grid $b_0/B$ is $O(B^{2h}(B^{-\lambda}+B^{-1}))$. For a shift in one coordinate this follows by summing the variation over intervals between shifted and original grid points. Each point is covered at most $O(1+B^{1-\lambda})$ times. Telescope the four coordinate shifts and integrate the kernel.

For this smoothing error, at every primary tuple
$$
\sum_\alpha |\overline f_\alpha(b_0)|\le B^{4\tau+5h+o(1)} .
$$
In fact the integer $d_s E\le B^h$ specifies the small positive exponents and the $H$ choices by unique factorization. The failure product and the $V$ product $r$ each have at most $B^\tau$ choices. The small and $H$ weights together are at most $B^{4h}$. Each $V_p$ is bounded by $Cp^2$, giving at most $B^{2\tau+o(1)}$ for their product. When $m\ne0$ sum $|\Delta_g|$ over divisors of $m$ at a cost $B^{o(1)}$. The smoothing may reach $m=0$. At a zero primary coordinate all $\Delta_g$ for $g>1$ vanish. Otherwise there are $O(B^{1+o(1)})$ primary tuples with $m=0$, by fixing $v$ and factoring $v^3$. At these use $\sum_{g\le Q}|\Delta_g|\le B^{2-\eta+o(1)}$. The total smoothing cost is therefore
$$
O\left(X B^{4\tau+7h+o(1)}
  (B^{-\lambda}+B^{-1}+B^{-1-\eta})\right).
$$

Now split each smoothed sum into primary residue vectors modulo $K$. In one class write $b_0=b_*+Kx$ and translate $x$ by a vector congruent to $K^{-1}b_*$ modulo $g$. The scaling invariance gives the Fourier estimate with $L=B^{1-\lambda}/K$. Indeed $g\le B^{2-\eta}\le L^2$. The convolution contributes a normalization $B^{4\lambda}$ and integration against $\Phi$, whose $L^1$ norm is bounded. Summing the coefficient magnitudes over the $K^4$ classes costs at most $K^4\mu_\alpha$. Thus the bound per $g,\alpha$ is
$$
B^{2+2\lambda+o(1)}K^2\mu_\alpha .
$$
Summing over at most $Q$ choices of $g$ and using Step 3 gives $O(XB^{-\eta+2\lambda+26\tau+o(1)})$. This is a power saving even after taking the absolute value separately for each prime set.

## Step 5. Recover the main term with a power saving

For $g=1$ replace the four remaining coordinates by their complete means. The error is $O(X B^{2h+13\tau-1+o(1)})$ by the same variation estimate with mesh $K/B$. Restore the full inclusion-exclusion over the small primes in these means. The error is bounded by the order $k$ estimate of Step 3 in the product probability space.

This leaves $C_X$ times a sum of local products. At each small prime the local terms are $a_{p,j}=\mathbb E(\mathbf1_{e=j}W_p)$ for $j\ge0$. At an extra prime in $T$ they are $\mathbb E V_p$ or $\mathbb E H_{p,j}$ for $j\ge2$. Two restrictions still couple the products, namely $r\le B^\tau$ and $d_s E\le B^h$. We can remove both with a total power saving **in the sum of absolute errors over $T$**.

* For $r>B^\tau$ insert $B^{-\tau/2}\prod_{p\mid r}p^{1/2}$. The absolute local estimates give a convergent product since $\sum_p p^{-3/2}<\infty$.
* For $d_s E>B^h$ insert $B^{-ht}(d_s E)^t$, where $t=1/(2000A)$. The small-prime product costs $B^{o(1)}$ by the [local tail estimate](DeterminantSieve.md#local-estimates-used-in-the-proof). At an extra prime use Hölder's inequality,
$$
\begin{aligned}
\sum_{j\ge2} p^{t(j-1)}a_{p,j}
&\le
\left(\sum_{j\ge2}a_{p,j}\right)^{3/4}
\left(\sum_{j\ge2}p^{4tj}a_{p,j}\right)^{1/4}\\
&\ll p^{-3/2} \left(p^{-1+216/(500A)}\right)^{1/4}
\ll p^{-3/2}.
\end{aligned}
$$
The first factor uses the [new high-power bound](LongProductsResidues.md#the-shared-prime-and-higher-determinant-powers). The second uses the degree-nine tail bound in the earlier sieve. The product over the extra primes is again bounded, giving a saving $B^{-ht+o(1)}$.

After removing the restrictions, every small-prime sum is $\sigma_p=(1-p^{-2})^4$. The extra-prime sum is exactly $\sigma_p-1$ because $\mathbb E U_p=0$. We have thus proved the stronger formula, for some $c=c(A,\eta)>0$,
$$
\boxed{\displaystyle
\sum_{q(T)\le Q}
\left|M_h(T)-C_X
\prod_{p\le Z}\sigma_p\prod_{p\in T}(\sigma_p-1)\right|
\ll_{A,\eta} X B^{-c}.
}
$$
This includes the empty subset. All errors above have strictly negative exponents after division by $X$ for the stated $\tau,h,\lambda$. For nonempty $T$ the sum of absolute model terms is $O(X/Z)$ since $|1-\sigma_p|\le4/p^2$. This proves the initial claim.

There is a stronger conclusion for the **signed sum**. Extending the product expansion past $Q$ in the model costs $O(XQ^{-1/2})$ by inserting $(q(T)/Q)^{1/2}$ and using the convergent product of $1+4p^{-3/2}$. Since $(\pi^6/108)\prod_p\sigma_p=12/\pi^2$, we obtain, possibly decreasing $c$,
$$
\sum_{q(T)\le B^{2-\eta}} M_h(T)
=\frac{12}{\pi^2}X+O_{A,\eta}(XB^{-c}).
$$

## Cost on genuine fields and remaining obligation

Take $P$ to be all primes in $(Z,B^{20}]$. As in the [earlier inversion](DeterminantSieve.md#what-the-remaining-sets-must-supply), this reaches all relevant primes. Indeed $m,A_i,F$ are nonzero integers of size $O(B^3),O(B^5),O(B^{16})$ respectively. The weight of every surviving tuple in $S_h(P)$ is one. Its middle-coefficient caps hold automatically. To use this count we need estimates for the real and determinant cuts on **actual representations**.

Here we use the [actual-plane boundary argument](RankTwoMass.md#the-real-boundary-for-actual-planes) and the [sparse-set transfer for any omission](DeterminantSieve.md#how-many-genuine-representations-do-the-size-cuts-remove). The following parameter check explains why the smaller cuts still suffice. Put $\kappa=h/(1000A)$.

1. Discard planes with a least norm below $B^{2-\kappa}$. The largest-label omission and the sparse bound give cost $O_\epsilon(B^{3.999}+B^{4-3\kappa/98+\epsilon})$. This covers the lower $Y_i$ cutoff.
2. For the others the loss from any ordering of the four lines is $O(B^{\kappa/2})$ in the two-dimensional amplitude. When $|m|<B^{3-h}$ the box deficit is $\gg B^h$. The two- and three-dimensional estimates are therefore $O(B^{4+\kappa/2-h/2})$ and $O(B^{4-h/14})$. The zero-dimensional bound is $O(B^{4-h})$. Summing with the threshold-one argument in the boundary proof costs at most an extra $O_\epsilon(B^\epsilon)$ factor.
3. If $d^\sharp>B^h$, either $[m]_Z>B^{h/2}$ or some integer $s>B^{h/4}$ has $s^2\mid m$. Count primary tuples by fixing $v,m$ and factoring $m+v^3$. The smooth-divisor bound gives $O(B^{4-h/(4A)+o(1)})$ tuples in the first case. The sum of $s^{-2}$ gives $O(B^{4-h/4+o(1)})$ in the second. The sparse-set transfer with exponent $1/49$ gives cost $O(B^{4+\kappa/2-h/(196A)+o(1)})$ for the retained planes.

All save a fixed power for fixed $A,\eta$, since $\epsilon$ can be taken sufficiently small and each plane has at most 192 representations. These estimates depend on the stated arguments from Pagano's manuscript. They are separate from the count of local volumes.

Using [finite inversion](DeterminantSieve.lean) and decreasing $c$ once more gives the result for the [exact symmetric count](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions),
$$
\boxed{\displaystyle
R(X)=\frac{12}{\pi^2}X+
\sum_{\substack{T\subseteq P\\ q(T)>B^{2-\eta}}}M_h(T)
+O_{A,\eta}(XB^{-c}).
}
$$
By the ordered-basis count and the Davenport–Heilbronn first moment, the remaining signed sum is $o(X)$ if and only if the second moment of $|\mathrm{Cl}(D)[3]|$ tends to 6. This last estimate is open here.

For a set with only the $U$ terms, $q(T)$ divides $m$ and the complementary divisor has size $O(B^{1+\eta})$ above this threshold. For the full correction a prime can instead affect the discriminant or the middle coefficients with $p\nmid m$. A complementary-divisor argument using $m$ alone misses such terms. The next task is to separate these effects beyond the point where the auxiliary box of side $B^2$ contains a full residue grid.

[Local proofs](LongProductsResidues.md) · [Lean identities](LongProducts.lean) · [Reproducible program](check-long-products.py) · [Exact finite checks](LongProductsCheck.json)
