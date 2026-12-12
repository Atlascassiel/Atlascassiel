# Which larger prime products still need cancellation?

I now have a [power saving for the signed upper portion of the first remaining sum](CubicSwitchAverage.md#effect-on-the-order-three-plane-count). It uses the [Eisenstein norm transform](CubicSwitch.md). The new restriction on the parameters and the remaining central interval are given there.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**For products up to $B^{5/2-\eta}$ I can now eliminate three more integer sums when the extra primes outside the determinant have product at most $B^\tau$.** After subtracting the local model, this gives a power saving when the primes congruent to $1\bmod3$ have product at most $B^{2-\eta}$. In the rest of this range I get an explicit sum on just the four primary integers. The result retains the two middle-coefficient congruences, the reduction inequalities and the fundamental discriminant tests.

The restriction on primes outside the determinant is imposed separately at each primary tuple. The [earlier unconditional estimate](LongProducts.md) still applies through $B^{2-\eta}$ with no such restriction. The [last formula](#the-remaining-signed-sum) states what is open for the second moment of 3-torsion. That moment is only one statistic related to the [odd-prime Sylow distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture).

This is a written argument using [Carlo Pagano's parametrization and bounds, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The [new lattice argument](DualCubicFrequencies.md) includes [Lean proofs for five identities](DualCubicFrequencies.lean) and [finite checks](DualCubicFrequenciesCheck.json).

## The part of the count covered here

Use exactly the [previous weights and size restrictions](LongProducts.md#statement-and-conventions). In particular
$$
X=B^4,\quad A\ge1,\quad 0<\eta<1/2,\quad Z=(\log B)^A,\quad
\tau=\eta/10000,\quad h=\tau/(10^5A),\quad Q=B^{2-\eta},\quad D_*=B^{5/2-\eta}.
$$
The parameters $A,\eta$ are fixed. The seven integers are $b_0=(v,a,b,c)$ and $n=(x,y,z)$. The determinant is $m=abc-v^3\ne0$. Write $P$ for the primes in $(Z,B^{20}]$. For $T\subseteq P$ write
$$
q(T)=\prod_{p\in T}p,\qquad
q_1(T)=\prod_{\substack{p\in T\\p\equiv1\bmod3}}p,\qquad
q_{\rm out}(T,b_0)=\prod_{\substack{p\in T\\p\nmid m}}p.
$$
Write $S_{h,b_0}$ for the contribution at $b_0$ to the count with the three integer middle coefficients. Define
$$
M_{h,b_0}(T)=\sum_{U\subseteq T}(-1)^{|U|}S_{h,b_0}(T\setminus U),\quad
M_h^\circ(T)=\sum_{b_0:\ q_{\rm out}(T,b_0)\le B^\tau}M_{h,b_0}(T).
$$
The restriction uses the **whole** $T$ in each summand of the alternating difference. Put $M_h^{\rm out}=M_h-M_h^\circ$.

Let $C_X=X\int\Psi$ be the [real volume](LongProducts.md#step-2-expand-each-extra-prime-and-remove-large-products-of-error-terms) with the size restrictions and put
$$
L_h(T)=C_X\prod_{p\le Z}\sigma_p\prod_{p\in T}(\sigma_p-1),
\qquad \sigma_p=(1-p^{-2})^4.
$$
Then for some $c=c(A,\eta)>0$,
$$
\boxed{\displaystyle
\sum_{q(T)\le D_*}|M_h^\circ(T)-L_h(T)-J_h(T)|\ll_{A,\eta} X B^{-c}.
}
\tag{1}
$$
Here $J_h(T)$ is the [four-variable sum below](#the-four-variable-term). It vanishes identically for $q_1(T)\le Q$. For instance if $T$ consists of just one prime $p\equiv2\bmod3$ between $Q$ and $D_*$, this bounds the part at $p\mid m$. The bound is summable over those primes. Contributions at $p\nmid m$ in this example stay in $M_h^{\rm out}$.

## Uniform upper bounds

Normalize the sum over a fixed auxiliary box of side $O(N)$ by $N^{-3}$, $N=B^2$. Use $Z_*$ and the estimates (2) and (3) in the [lattice proof](DualCubicFrequencies.md#from-frequencies-to-integer-counts). At a prime $p\mid m$ with $p\parallel m$ the local weight $W_p$ is bounded by $p^2$ on a union of at most three full lines and the zero subspace, zero elsewhere. Write $K_p$ for $p^2$ times the indicator of this union. The shared-prime case uses the sharper first-digit calculation in that proof. The weights $|U_p|$, and $|V_p|$ at primes dividing $m$, have majorants made from a bounded number of these same types of terms and constants by the [local expansion](LongProductsResidues.md#separate-the-local-weight). At higher determinant powers this assertion about $V_p$ uses $V_p=-1-U_p$.

For products of these bounds over a subset of determinant primes of product $\le D_*$ the normalized auxiliary sum is
$$
\ll B^{o(1)}(1+Z_*).
$$
Expand into lattice indicators with the factor $d^2$ and apply (2). At each $b_0$ there are $B^{o(1)}$ possible subsets of determinant primes and expansions because $0<|m|\ll B^3$. The same estimate holds after summing these possibilities. Use (2) also with an additional nonnegative periodic function of period at most $B^{20\tau}$. At a regular tuple ($Z_*=0$) and $e\le B^{20\tau}$ this gives at most a constant times the complete weighted mean per lattice in a fixed box. Indeed the error in (2) is smaller than a constant times $1/(K^3 e)$ per coset. If $e>B^{20\tau}$ the lattice alone has normalized cost $O(B^{-20\tau})$ with its factor $d^2$.

In the next two steps we can charge an error for tuples that are irregular or [exceptional in the earlier sense](LongProducts.md#preliminary-bounds), namely
$$
\operatorname{rad}(\gcd(|v|,|m|))\prod_{p^2\mid m}p>B^{\tau/16}.
$$
The sum of $1+Z_*$ over their union is $O(B^{7/2}+B^{4-\tau/96+o(1)})$. This allows the common factor $B^{6h+o(1)}$ below. We retain all primary tuples when we later average small-period functions.

## Recover the actual middle-coefficient counts

We show that replacing the three normalized integer counts with the real lengths, and removing their caps, costs $O(X B^{-c})$ summed in absolute value over the errors for $M_h^\circ(T)$ with $q(T)\le D_*$. By [the interval estimate](LongProducts.md#step-1-replace-the-three-middle-coefficient-counts-by-lengths) the pointwise error before the other factors is
$$
\ll\min(1,\ \textstyle\sum_i N_i/Y_i),
$$
where $N_i$ is the tested part of $2Y_i$. The error of the alternating sum vanishes if any prime of $T$ misses $m F A_2 A_3 A_4$. This integer is nonzero on the real support. Hence at each seven-tuple there are only $B^{o(1)}$ possible pairs $(T,U)$ to charge. We may keep the selected determinant primes of exponent one, bound their weights by $K_p$, and use $B^{4h}$ for the remaining selected determinant weights including the small primes. This last bound uses $d^\sharp\le B^h$. The real denominator costs $B^{2h}$. These facts justify the common factor and the charge for the exceptional and irregular tuples.

On the remaining tuples it suffices to prove $N_i\le 2 B^{6\tau}$ outside a set saving more than $6h$ in the exponent. We give the bounds after taking out the common factor. A special prime here means one dividing $mvabc$. Write $k_p$ for the valuation of $Y_i$ at a tested prime. Keep local integrality of that row in each upper bound.

1. For nonspecial primes up to $Z$, if their product of powers $p^{k_p}$ exceeds $B^\tau$, take a divisor $s$ in $[B^\tau,B^{2\tau}]$ by multiplying one prime at a time. It is coprime to the determinant primes. Its cost is $B^{o(1)}/s$ by the [single-row linear bound](LongProductsResidues.md#two-bounds-for-large-middle-coefficient-moduli) and the periodic comparison above. The sum over $Z$-smooth $s$ is $B^{-\tau/(2A)+o(1)}$ by the [smooth-divisor estimate](DeterminantSieve.md#local-estimates-used-in-the-proof).
2. For special primes up to $B^\tau$ extract the same size divisor if their product of powers exceeds $B^\tau$. There are $B^{o(1)}$ choices supported on the prime divisors of $mvabc$. Use the same [single-row bounds](LongProductsResidues.md#two-bounds-for-large-middle-coefficient-moduli) as before. At a prime dividing $s$ where $K_p$ is present and $p\nmid v$, use the improved bound including $K_p$. At the other primes use the bound with exponent $-k/2$ for $p^k\parallel s$, paying an additional $p^2$ if $K_p$ is present and $p\mid v$. The product of these additional factors is at most $B^{\tau/8}$. The tests used here have period dividing $s^2$ in $n$, including the extra digit in the improved bound. Hence the normalized cost is at most $B^{\tau/8+o(1)}s^{-1/2}$ per $s$.
3. Any tested special prime $p>B^\tau$ must divide $m$ by the restriction on $q_{\rm out}$. It occurs once with $p\nmid v$ by nonexceptionality. To have $k_p>0$ the zero subspace already saves $1/p$ in the complete mean, or on a line use [the short translation bound (3)](DualCubicFrequencies.md#counting-the-next-digit-by-short-translations). The cost is $B^{-\tau+o(1)}$ including the choices of $p$.
4. The nonspecial tested primes above $Z$ have product at most $B^\tau$. If their powers contribute more than $B^{4\tau}$, take a divisor $s\in[B^{4\tau},B^{5\tau}]$ supported on them. There are $B^{\tau+o(1)}$ choices since the radical is at most $B^\tau$ and each fixed radical supports $B^{o(1)}$ such integers. The linear bound with period $s$ costs $B^{o(1)}/s$. The total cost is $B^{-3\tau+o(1)}$.

Whenever the lattice has $e>B^{20\tau}$ in these upper bounds one can charge its whole mass before imposing any additional tests or summing over $s$. The pointwise divisor bound on $(T,U)$ permits this. In all other cases use the comparison with complete means, also when the additional period and the lattice index have common primes. Outside these four cases the asserted bound on $N_i$ follows by multiplication. The length error then saves a power since $Y_i\ge B^{2-h}$.

## Remove the large products of error terms

After the length replacement, expand $W_p=1+U_p+V_p+\sum_{j\ge2}H_{p,j}$ as in [the earlier expansion](LongProducts.md#step-2-expand-each-extra-prime-and-remove-large-products-of-error-terms). All constant choices cancel in the alternating difference. Write $g$ for the product of primes assigned $U$, $r$ for the product assigned $V$, and $E=\prod_{H}p^{j-1}$. The restriction on selected higher powers is $[m]_Z E\le B^h$. Write $r_{\rm in}=\gcd(r,|m|)$, $r_{\rm out}=r/r_{\rm in}$. On the support of a term, $q_{\rm out}=r_{\rm out}$.

The total cost of terms with $r>B^\tau$ is $O(X B^{-c})$ even with absolute values. The factor $B^{6h+o(1)}$ again covers the small-prime, higher-power and real weights. At a prime outside the determinant $V_p$ is minus a failure indicator. For any fixed seven-tuple with nonzero weight the possible $r_{\rm out}$ divide $F A_2 A_3 A_4\ne0$, so there are $B^{o(1)}$ possibilities. Drop these indicators when charging the whole mass of the exceptional or irregular tuples or lattices with $e>B^{20\tau}$. For the remaining mass consider two cases.

**Large outside part.** If $r_{\rm out}>B^{\tau/2}$, the outside failure indicators have combined period dividing $r_{\rm out}^8\le B^{8\tau}$, coprime to the determinant. The lattice comparison therefore gives their complete means as upper bounds up to a fixed factor. By [the local table](LongProductsResidues.md#separate-the-local-weight) the mean at $p$ is $O(p^{-2})$ when $p\nmid vabc$ and $O(p^{-1})$ otherwise. Insert $B^{-\tau/4}r_{\rm out}^{1/2}$ as an upper bound for one. The sum of products costs $B^{-\tau/4+o(1)}$ since $\sum_p p^{-3/2}<\infty$ and $vabc\ne0$ has $o(\log B)$ prime factors.

**Large inside part.** Otherwise $r_{\rm in}>B^{\tau/2}$. Use the pointwise divisor bound to drop the outside indicators. The primes with $p^2\mid m$ or $p\mid\gcd(v,m)$ have product at most $B^{\tau/16}$. Keep their ordinary lattice majorants. The remaining inside $V$ primes have product $>B^{7\tau/16}$. At each such prime use the [unit-prime calculation](LongProductsResidues.md#exactly-one-determinant-factor-with-unit-primary-coordinates). The bound for $|V_p|$ on this support is the sum of the following three terms.

* $p^2$ on the zero subspace,
* $O(p^{-1})$ times $p^2$ on each full line,
* $O(1)$ times $p^2$ on each full line with the additional condition $P_p=0$ of the [lifting calculation](DualCubicFrequencies.md#counting-the-next-digit-by-short-translations).

Indeed $V_p=W_p-p^3\mathbf1_{I_p}/(p-1)$ here. Expand the majorants. At least one of these three types has prime product $>B^{\tau/8}$. The first type gives this saving from $1/e$ in the lattice mass, the second from the scalar factors. For the third type, if any such prime exceeds $B^\tau$ use (3) there and drop the other lifting restrictions. Otherwise extract a product $s_1\in[B^{\tau/8},B^{9\tau/8}]$ from these primes and use the bound $14^{\omega(s_1)}/s_1$ on the lattice quotient. Either way we save at least $B^{-\tau/8+o(1)}$. The choices of line, constant and type across the determinant primes cost $B^{o(1)}$. This proves the claim.

## The four-variable term

It remains to handle $r\le B^\tau$. Now the restriction $q_{\rm out}\le B^\tau$ is automatic on the support, so we remove it. Use [the small-prime expansion](LongProducts.md#step-3-average-the-auxiliary-triple-for-the-remaining-terms) with
$$
k=\left\lfloor\tau\log B/\log Z\right\rfloor.
$$
For precision the index $\alpha$ records the following choices.

* Partition $T$ into primes carrying $U,V,H$ and specify the exponents $j\ge2$ for $H$. Require $r\le B^\tau$ and $d_s E\le B^h$ where $d_s$ is the chosen value for $[m]_Z$.
* At primes dividing $d_s$ include the small-prime weight on the specified exact determinant valuation. At every other prime up to $Z$ success means determinant valuation zero and passing the core tests. Expand the product of the success indicators by choosing a set of fewer than $k$ failures with sign $(-1)^{\#\text{failures}}$.

Write $f_\alpha(b_0,n)$ for the signed product of all these periodic factors except $U_g$, including the chosen $V,H$ factors. Denote its complete mean in $n$ alone by $\overline f_\alpha(b_0)$. Put $\Phi(b_0/B)=\int\Psi(b_0/B,t)\,dt$. The remaining term in (1) is
$$
\boxed{\displaystyle
J_h(T)=
\sum_{\substack{\alpha\text{ for }T\\g>Q}}
\sum_{b_0}\Phi(b_0/B)\overline f_\alpha(b_0)\Delta_g(b_0).
}
\tag{2}
$$
The inner sum only uses the real support. Each prime of $g$ divides $m$ on a nonzero summand and must be $1\bmod3$ by the exact local mean. Thus $g\mid q_1(T)$ on this support.

We verify the error in going from the three auxiliary sums to (2). Include also the positive remainder bounds with exactly $k$ failures. For each $\alpha$, $f_\alpha$ has period $K\le B^{13\tau}$ coprime to $g$. These are periods in all seven coordinates. The bounds in [Steps 3 and 4](LongProducts.md#step-3-average-the-auxiliary-triple-for-the-remaining-terms) give, counting each choice away from the $U$ primes once,
$$
\sum_\alpha\|f_\alpha\|_\infty\le B^{4\tau+5h+o(1)},\qquad
\sum_\alpha\mathbb E_{b_0,n}|f_\alpha|\le B^{o(1)}.
$$
For the first bound, $d_s E$ specifies its small and higher prime exponents and has at most $B^h$ choices. The failure product and $r$ each have at most $B^\tau$ choices. The suprema of the small and higher weights together cost $B^{4h}$, those of the $V$ weights cost $B^{2\tau+o(1)}$. For the second bound use complete local means. With exactly $k$ failures the mean bound improves to $B^{-\tau/A+o(1)}$ by the factorial in the elementary symmetric sum.

Apply [estimate (4)](DualCubicFrequencies.md#recovering-the-primitive-direction-weight) using $\Psi$ with supremum $B^{2h}$. The total discrepancy for all orders including the remainder majorants is
$$
\ll X B^{-100\tau+4\tau+7h+o(1)}.
$$
For each $b_0$ the sum over $g\mid m$ of the complete absolute majorants of $U_g$ is $B^{o(1)}$. At order $k$ the remaining complete terms therefore cost $O(XB^{2h-\tau/A+o(1)})$. Here we can use the complete average of $|f_\alpha|$ over the primary coordinates for an upper bound up to a constant, since $K<B$. Thus the replacement by the three-dimensional integral and the complete auxiliary mean is valid with a power saving, summed in absolute value across $T$.

## Finish the estimate

For $1<g\le Q$ the [primary Fourier estimate and smoothing argument](LongProducts.md#step-4-the-cubic-term-cancels) apply unchanged. At fixed $\alpha$ the allowed $g$ form a subset of those in that bound, which sums absolute errors. In particular the restriction $q(T)\le D_*$ only removes terms from the bound. With smoothing width $B^{-100\tau}$ the Fourier sums cost
$$
\ll X B^{-\eta+200\tau+26\tau+o(1)}.
$$
The smoothing errors are $O(X B^{4\tau+7h+o(1)}(B^{-100\tau}+B^{-1}+B^{-1-\eta}))$. The last term accounts for primary tuples with $m=0$ reached in smoothing, using only $g\le Q$ here.

For $g=1$ use the [complete-mean calculation](LongProducts.md#step-5-recover-the-main-term-with-a-power-saving). Replace the primary sum by the integral and complete mean with total cost $O(XB^{2h+13\tau-1+o(1)})$. Restore the full small-prime expansion using the same order-$k$ estimate. In the product of local means remove $r\le B^\tau$ by the summable tilted $V$ bound and $d_s E\le B^h$ by the tilted higher-power estimate there. These are absolute model error bounds over all prime sets and hence still valid up to $D_*$. The model is $L_h(T)$ since $\mathbb E U_p=0$. Together with (2) this proves (1).

## The remaining signed sum

Let $R(X)$ be the [exact symmetric count](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions) of representations from order-three planes. The [previous theorem](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation) includes all mixed corrections through $Q$ and accounts for the size restrictions on actual representations. In the next range split $M_h=M_h^\circ+M_h^{\rm out}$ and insert (1). The model terms there have total absolute size $O(XQ^{-1/2})$ since $|1-\sigma_p|\le4/p^2$. After decreasing $c>0$ if needed,
$$
\boxed{\begin{aligned}
R(X)=\frac{12}{\pi^2}X
&+\sum_{Q<q(T)\le D_*}J_h(T)\\
&+\sum_{Q<q(T)\le D_*}M_h^{\rm out}(T)\\
&+\sum_{q(T)>D_*}M_h(T)+O_{A,\eta}(XB^{-c}).
\end{aligned}}
$$

There are three separate issues.

1. In the first sum, $g$ is a product of primes $1\bmod3$ dividing $m$, with $Q<g\le D_*$. The absolute complementary divisor $|m|/g$ lies between $B^{1/2+\eta-h}$ and $O(B^{1+\eta})$. We still need cancellation on the four primary variables.
2. In the second sum, extra primes outside $m$ have product $>B^\tau$. Such primes can affect the discriminant, the ideals or the integer middle coefficients. The estimate above does not control their aggregate.
3. Beyond $D_*$ we still have the original correction. The lattice estimate used $BH^3/d\ll B^{-2\eta+600\tau}$ for $H=d B^{200\tau}/B^2$. At the scale $d=B^{5/2}$ that bound stops saving a power.

It suffices to bound the **combined signed sum** by $o(X)$ for the predicted second moment at 3. Separate estimates would be stronger. Even that second moment would leave the general Sylow law open.
