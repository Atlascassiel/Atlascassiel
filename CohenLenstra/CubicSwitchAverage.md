# Cancellation above the square of the primary scale

I subsequently bounded the central interval as well. The [combined estimate](CentralProducts.md) uses uniform versions of these Fourier bounds and a separate sieve near $B^2$. The [field formula](CentralProducts.md#what-remains-for-the-field-count) now has two remaining signed sums.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**I get a power saving for the signed sum of the primary cubic characters with squarefree modulus $g>B^{2+\delta}$, for every fixed $0<\delta<1/2$.** This uses the sum over the moduli. It allows a fixed power of $\log B$ as a lower cutoff on the primes, a small additional period and a sharp interval for $g$. The [earlier estimate](CubicResidueFourier.md#cancellation-for-squarefree-moduli) applies below $B^{2-\eta}$ even with the absolute values taken separately for each modulus.

For the [order-three plane calculation](DualCubicCount.md#the-remaining-signed-sum), this removes the upper portion of the remaining four-variable sum. A band around $B^2$, the terms from primes outside the determinant and the remaining larger products are still open. This is an analytic argument. [Lean checks](CubicSwitch.lean) cover algebraic identities used in the [finite transform](CubicSwitch.md), and [exact tests](CubicSwitchCheck.json) check the transform for eight primes.

## Estimate and scales

Use $b_0=(v,a,b,c)$, $m=abc-v^3$, and exclude $vabc m=0$. Put $Z=(\log B)^A$ for fixed $A\ge1$. Choose
$$
0<\delta<1/2,\qquad \lambda=\delta/10^{10},\qquad \mu=10^5\lambda .
$$
The small constants make the power losses below explicit. Let $K\le B^\lambda$ be a positive integer, $f$ any function of $b_0\bmod K$ bounded in absolute value by one, and $V$ a smooth function on four real coordinates supported in a fixed box with $j$th derivatives $O_j(B^{\lambda j})$, including $j=0$. For any interval $I\subseteq[B^{2+\delta},\infty)$, let $\mathcal G$ consist of squarefree $g\in I$ coprime to $K$ with every prime $>Z$. Use the [primary weight](LongProductsResidues.md#separate-the-local-weight)
$$
\Delta_g(b_0)=\mathbf1_{g\mid m,\ (g,v)=1}
\prod_{p\mid g}(\rho_p(b/a)-1)
$$
on its indicated support and zero elsewhere. Then
$$
\boxed{\displaystyle
\left|\sum_{b_0}V(b_0/B)f(b_0)\sum_{g\in\mathcal G}\Delta_g(b_0)\right|
\ll B^{4-\lambda/(4A)} .
}
\tag{1}
$$
All estimates are uniform in $I,K,f$ with constants allowed to depend on $A,\delta$, the box and the derivative bounds. Additional prime exclusions can be included by enlarging $K$ within the stated size bound.

Here is the mechanism. For $g\asymp G$ express $g$ as a norm $N\pi$. Set $j=m/g$, so $j=O(B^3/G)$. Switch the character from $\pi$ to $ab$ by cubic reciprocity. Apply Poisson summation to $v$, the two coordinates of $\pi$, and $j$. At the main scales the three lengths change as follows, up to small powers of $B$.

| Variable | Original length | Dual length |
|---|---:|---:|
| $v$ | $B$ | $B$ |
| Each coordinate of $\pi$ | $\sqrt G$ | $B^2/\sqrt G$ |
| $j$ | $B^3/G$ | $G/B$ |

The dual norm has size about $B^4/G$. For $G>B^{2+\delta}$ this is less than $B^{2-\delta}$ at the level of these scales. The [single-character estimate](CubicSwitch.md#a-single-character-on-the-ordinary-cubic) can therefore be applied on the other side. We prove that the small factors and exceptional cases fit this argument.

## Initial restrictions and approximation

Use $O(\log B)$ intervals $G\le g\le2G$ with disjoint interiors, assigning shared endpoints once, and intersect each with $I$. We need only $B^{2+\delta}\le G\ll B^3$. Set $H=B^3/G$, so $H$ is bounded below by a positive constant.

We repeatedly use the following elementary counting bounds. At fixed $v,m$ with $m+v^3\ne0$, the ordered signed factorizations of $m+v^3$ cost $B^{o(1)}$. For $m\ne0$ so do the number of its divisors, the choices of subsets of those prime factors, and the number of Eisenstein integers of each divisor norm, by unique factorization. All integers involved have polynomial size. Consequently a condition $d\mid m$ costs at most $B^{4+o(1)}/d$ tuples, by counting nonzero multiples. When summing over many $d$ this bound can be used with multiplicity.

Insert smooth cutoffs retaining $|v|,|a|,|b|,|c|\gg B^{1-\lambda}$ and $|m|\gg B^{3-\lambda}$ and equal to one above twice these thresholds. The discarded portion is $O(B^{4-\lambda+o(1)})$ by the box bound and the preceding count. Smooth the two endpoints in $g$ over width $GB^{-\lambda}$. Products of one-sided smooth cutoffs work even on a short interval. The endpoint error is bounded by $B^{4+o(1)}$ times the sum of $1/g$ over the two boundary strips, hence $O(B^{4-\lambda+o(1)})$. The smoothed norm variable is supported where $N\pi\asymp G$.

Use [formula (1) for the character product](CubicSwitch.md#encoding-the-local-factors), writing $\pi=x+y\omega\equiv1\bmod3$ and
$$
c=\frac{v^3+j N\pi}{ab},\qquad ab\mid v^3+jN\pi.
\tag{2}
$$
The summand includes the cubic symbol $(b/\pi)_3\overline{(a/\pi)_3}$ and the conditions on $N\pi$. The symbol is zero unless $(N\pi,ab)=1$. We extend the sum to nonsquarefree norms with this same symbol and impose the restrictions by the following truncated Möbius sums. Write $\mu_{\rm M}$ for the Möbius function. For each indicated condition sum $\mu_{\rm M}(d)$ over the specified divisors up to $B^\lambda$.

| Condition | Divisor specification |
|---|---|
| No primes up to $Z$ or dividing $K$ | $d_1\mid N\pi$, squarefree, supported on these primes |
| Squarefree norm | $d_2^2\mid N\pi$ |
| $(v,N\pi)=1$ | $d_3\mid v,N\pi$ |

If the first sum differs from its exact value, $m$ has a divisor $d>B^\lambda$ supported on the small primes or $K$. With $\gamma=1/(2A)$ the sum of $1/d$ over those divisors is bounded by
$$
B^{-\lambda\gamma}\prod_{p\le Z\ \text{or}\ p\mid K}(1-p^{-1+\gamma})^{-1}
\le B^{-\lambda/(2A)+o(1)}.
$$
Indeed $\sum_{n\le Z}n^{-1+\gamma}=O_A(Z^\gamma)$ and $\omega(K)=o(\log B)$, using $\omega(K)$ here for the number of prime factors. For the second sum count $d^2\mid m$ with $d>B^\lambda$. For the third, a contributing omitted squarefree divisor divides both $v$ and $c$ by (2) and coprimality with $ab$. The last two errors are $O(B^{4-\lambda+o(1)})$. Truncating these sums in any order adds at most divisor factors to these error bounds.

## Separate a small period from the modulus

For fixed $d_1,d_2,d_3$, remove from $|ab|$ every full prime power whose prime divides $6K d_1 d_2 d_3$ or whose exponent is at least two. Denote their product by $u_0$. We may discard $u_0>B^{20\lambda}$ with total error $O(B^{4-7\lambda+o(1)})$. Indeed for fixed $d_i$ the sum of $1/u_0$ over these large values is at most $B^{-10\lambda+o(1)}$. Use a tilt $1/2-\epsilon$ for arbitrary fixed $\epsilon>0$, then let $\epsilon$ tend to zero in the exponent. At primes outside the specified support the first allowed positive power is two, giving a convergent product at that tilt. The primes on the support cost $B^{o(1)}$. For each $u_0$ the number of pairs $a,b$ with $u_0\mid ab$ is $\ll B^{2+o(1)}/u_0$ by factoring nonzero multiples. There are at most $B^{3\lambda}$ choices of the $d_i$.

Write $q_0=|ab|/u_0$. It is squarefree and coprime to $6K d_1 d_2 d_3 u_0$. At primes of $q_0$ use cubic reciprocity to replace the character by $\chi_p(\pi)=(\pi/p)_3$ for $p\mid b$, its conjugate for $p\mid a$. Together with the congruence these are the [completed functions](CubicSwitch.md#local-definitions) $F_{\chi_p}(v,\pi,j)$ on the locus $(N\pi,q_0)=1$, with the indicated orientation of $\chi_p$. Complete the functions on the axes and impose this last coprimality by one more Möbius sum over $d_4\mid N\pi,q_0$, truncated at $B^\lambda$. An omitted divisor satisfies $d_4\mid v,ab$ by (2). Summing over $d_4>B^\lambda$ costs $O(B^{4-\lambda+o(1)})$. Here all participating $d_i$ at a fixed original tuple are divisors of $m$ and give only $B^{o(1)}$ choices, even with the completed factors.

Move the primes of $d_4$ to the small part. Write
$$
a=a_0 a',\quad b=b_0' b',\quad a_0 b_0'=u_0 d_4\le B^{21\lambda},\qquad q=|a'b'|=q_0/d_4.
$$
Use positive $a_0,b_0'$ and keep the signs on $a',b'$. The power allocations of $u_0$ to $a_0,b_0'$ are fixed in this decomposition. Given the $d_i,a_0,b_0'$ consistent with it, the conditions on $a',b'$ are precisely squarefreeness of $q$ and coprimality with the period
$$
L= 9 K d_1 d_2^2 d_3 a_0 b_0'\le B^{28\lambda}.
$$
Here a prime of $d_4$ occurs exactly once in $a_0 b_0'$ and was outside $u_0$ and the other specified support. The bounds give $B^{2-24\lambda}\le q\ll B^2$ for sufficiently large $B$.

At fixed residues of $a',b'\bmod L$, all arithmetic factors other than the product $F_q$ of completed functions on $q$ are functions of $v,x,y,j\bmod L$, bounded by one for each fixed choice. Indeed (2) modulo $a_0 b_0'$ and the residue of $c\bmod K$ are read by first dividing the numerator by $a_0 b_0'$ and inverting $a'b'$ modulo $K$. The small prime symbols use reciprocity, including the [supplement at 3](CubicSwitch.md#encoding-the-local-factors). For a prime dividing a small rational factor use zero on nonunits in that symbol. At $d_4$ use the completed value and the condition $d_4\mid N\pi$. This leaves no unrecorded dependence on the factorization of $q$ in the small-period weight.

## Apply Poisson summation

Call the smooth weight after (2) $J(v,x,y,j)$, keeping its dependence on $a,b$. In variables scaled by $B,\sqrt G,\sqrt G,H$ it has fixed compact support and derivatives of order $i$ bounded by $O_i(B^{10\lambda i})$. This also holds for mixed derivatives including $a/B,b/B$. In fact
$$
c/B=\frac{(v/B)^3+(j/H)(N\pi/G)}{(a/B)(b/B)}
$$
and each denominator factor has absolute value $\gg B^{-\lambda}$ on the support. Differentiate this rational expression on the support of the cutoffs. Each first derivative of a composing factor costs at most $O(B^{4\lambda})$ including the initial weight or cutoff, and higher derivatives obey the displayed looser bound by the product and chain rules. Use a fixed smooth box cutoff in $j/H$ equal to one wherever needed.

For a residue $z_0\bmod L$ of the four variables let $u=(t,r,k,s)$ be the dual integer frequency. With the negative phase convention for the real Fourier transform, Poisson summation in that residue gives
$$
\frac1{q^2 L^4}
\sum_u e_L(q^{-1}u\cdot z_0)
\overline{F_q(-t/3,w,s)}
\,\widehat J\left(\frac{u}{q L}\right),
\quad W=r-k\omega,\quad w=(1-\omega)W/3 .
\tag{3}
$$
Here $e_L(x)=\exp(2\pi i x/L)$. Indeed the finite sum modulo $qL$ contributes the phase modulo $L$ and the transform at frequency $u/L$ modulo $q$. The common unit scaling by $1/L$ leaves the answer unchanged. The [exact transform](CubicSwitch.md#integer-frequency-coordinates) supplies $q^2$ and the trace coordinates. The additional arithmetic weight in this residue multiplies (3).

The scaled Fourier transform $\widehat J/(BGH)$ is bounded. We can restrict to
$$
|t|\le B^{1+100\lambda},\qquad
|r|,|k|\le B^{2+100\lambda}/\sqrt G,\qquad
|s|\le (G/B)B^{100\lambda}.
\tag{4}
$$
Outside these bounds at least one frequency argument in scaled coordinates is $\gg B^{72\lambda}$. Repeated integration by parts with the derivative bounds above makes the sum outside (4) smaller than any fixed negative power of $B$, including all choices of the other variables. The ranges in (4) are independent of $a',b'$.

For bookkeeping, keep $L^{-4}$ outside and average over its $L^4$ residues $z_0$. The factor $BGH/q^2=B^4/q^2$ costs at most $B^{48\lambda}$. The number of choices of $d_1,d_2,d_3,d_4,a_0,b_0'$ is $\le B^{25\lambda+o(1)}$. We can charge at most $B^{100\lambda+o(1)}$ in total for these choices and the size of the weight, without splitting $a',b'$ into residues yet.

## Read the dual support before estimating it

Write $M=NW=r^2+rk+k^2$. We have $M>0$ since $q>1$ and the completed transform vanishes at $W=0$. By (3) there is a unique integer $c'$ with
$$
t^3-9sM=a'b'c',\qquad
M\ll B^{4+200\lambda}/G,\qquad
|c'|\le B^{1+330\lambda}.
\tag{5}
$$
The last bound follows from (4) and the lower bound on $q$. A fixed $M$ has $B^{o(1)}$ representations. In the rest of the proof write $Y=B^{1+400\lambda}$. The four variables $(t,a',b',c')$ lie in the box of side $2Y$.

We first remove the following terms by absolute bounds. The costs in this section precede the common $B^{100\lambda+o(1)}$ factor.

* If $s=0$, $t\ne0$, factor $t^3$ in (5). The cost including all $W$ is at most $B^{3+300\lambda+o(1)}$. If $t=s=0$ use the free pair $a',b'$ and all $W$, at cost $B^{4-\delta+200\lambda+o(1)}$.
* If $s\ne0$ but $t=0$ or $c'=0$, then $M$ divides the nonzero integer $t^3-a'b'c'$. There are $O(Y^3)$ choices of the other three variables, followed by $B^{o(1)}$ choices of $M,W$, and $s$ is fixed.
* For $M<B^{4-\mu}/G$, count $W$, then $t,s$ by (4), and factor the nonzero left side of (5) into $a',b',c'$. This costs $B^{4-\mu+200\lambda+o(1)}$. We have already removed $c'=0$.

For the remaining terms put $m'=t^3-a'b'c'\ne0$. At a fixed tuple $M,W,s$ have $B^{o(1)}$ choices. Form the product $D$ of the **full** prime powers in $M$ whose primes divide $6L$, occur at least twice in $M$, or divide $q$. We may discard $D>B^{3\mu}$ with cost
$$
\ll Y^{4+o(1)} B^{-\mu/2+o(1)}.
$$
Indeed the part supported on $6L$ and the part made up of powers of exponent at least two each have a reciprocal tail $\le B^{-\mu/2+o(1)}$ above $B^\mu$, by the argument for $u_0$. Count their multiples in $m'$ using fixed $t$ and factorization of $t^3-m'\ne0$. Every remaining prime in $D$ divides both $q$ and $t$. If their product exceeds $B^\mu$, sum the common-divisor bound $Y^{4+o(1)}/d^2$ for $d\mid t,a'b'$. This proves the cost.

For each remaining $W$ record $D$ and set $d=M/D$. Then
$$
B^{-\!4\mu} B^4/G\le d\ll B^{4+200\lambda}/G,\qquad
(d,6LDq)=1.
$$
In particular $d>1$ for large $B$ and it is squarefree. Each prime of $d$ splits. There are at most $B^{o(1)}$ choices of $D$ for each $W$. Conditions on primes of $D$ which must divide $q$ are recorded as such. At primes of $d$ enforce coprimality with $q$ by the unit condition in the next step.

## Return the character to the smaller norm

Fix $W,D$. Factor $W=\pi_d W_0$ with $N\pi_d=d$, $\pi_d\equiv1\bmod3$, $NW_0=D$. The choice of the prime above each prime of $d$ is fixed by $W$. On the support of (5), the arithmetic weight in (3), including its small-period factors, has the form
$$
D_d(t,a',b',c')\ A_0(t,a',b',c'),
\tag{6}
$$
still subject to $q=|a'b'|$ squarefree. Here $D_d$ is the [single-character function](CubicSwitch.md#a-single-character-on-the-ordinary-cubic) with the characters specified by $\pi_d$, and $|A_0|\le1$. Its period divides
$$
R_0=(9LD)^4,\qquad (R_0,d)=1.
$$

We give the details since changing the modulus without tracking the axis terms could change the answer.

1. The congruence in (5) is $9M\mid t^3-a'b'c'$. Its part at $d$ belongs to $D_d$. The other part has modulus $9D$. On this support $s\bmod LD$ is read from $(t^3-a'b'c')/(9D)$ by multiplying by $d^{-1}\bmod LD$. Thus the phase in (3) and the required congruences are available modulo $R_0$.
2. Separate the primes of $q$ dividing $D$ according to whether they divide $a'$ or $b'$. These choices are known modulo $D$ since $q$ is squarefree. At these primes evaluate the full axis formula, using $s\bmod p$. Put $a_*=a'/\gcd(|a'|,D)$ and $b_*=b'/\gcd(|b'|,D)$. Their residues modulo $9D$ are known from $R_0$.
3. At the remaining primes of $q$ the argument $w$ is a unit. The conjugate of the original oriented character product equals $(w/a_*)_3\overline{(w/b_*)_3}$. The rational denominator 3 in $w$ has trivial character. For the factor $\pi_d$ use reciprocity to obtain $(a_*/\pi_d)_3\overline{(b_*/\pi_d)_3}$. Replacing $a_*,b_*$ by $a',b'$ changes this by a root of unity determined by their removed divisors of $D$, which is a function of the indicated residues. What remains is precisely the character of $a'/b'$ in (6).
4. For the fixed factor $(1-\omega)W_0$, a unit times its prime factorization, the symbols at the rational denominators $a_*,b_*$ depend only on them modulo $9D$. For the factors away from 3 this follows by reciprocity. For a unit and $1-\omega$, use $(\omega/u)_3=\omega^{(u^2-1)/3}$ for rational $u$ coprime to 3 and $(1-\omega)^2=-3\omega$. A rational numerator prime to the rational denominator gives one. These rules also cover repeated powers in $W_0$.

This proves (6). One may set $A_0$ to zero on residues excluded by the small-period conditions and extend it by any bounded values on the unused classes. The conditions that define $D$ are included. For primes of $M$ outside $D$, coprimality with $q$ follows from $D_d$ itself.

Remove the last squarefree condition by inserting
$$
\sum_{e\le B^\mu,\ e^2\mid a'b'}\mu_{\rm M}(e).
$$
An omitted term has $e>B^\mu$ with $e^2\mid a'b'$. The total error is $\ll Y^{4+o(1)}B^{-\mu}$ before the common factor, by counting nonzero multiples and factoring, since $M\mid m'\ne0$ and $D$ has divisor multiplicity. Here (6) on nonsquarefree inputs is simply the bounded periodic extension used in the inclusion-exclusion. For $(e,d)>1$ the summand is zero. Otherwise the period of the factor accompanying $D_d$ divides $R=R_0 e^2\le B^{20\mu}$ and is coprime to $d$.

## Estimate the transformed sum

For clarity about zeros, reinsert the omitted cases $s=0$, $t=0$ or $c'=0$ only in this final periodic sum so that Poisson summation can be applied on a whole grid. Their costs satisfy the first two absolute bounds following (5), with divisor multiplicity for $D,e$. In the case $t=s=0$ the choices of $D$ are divisors of $M$, and $e^2\mid a'b'\ne0$ still holds. The conditions on $M,D$ and the box (4) remain in force. Implement (4) with smooth cutoffs equal to one up to the displayed bounds and zero above twice those bounds. The tails are negligible by the preceding integration by parts.

After factoring out $B^{48\lambda}$, the smooth weight in the four variables on scale $Y$ has derivatives of order $i$ bounded by $O_i(B^{10\mu i})$. To check this, evaluate the real transform by integrating in the original four scaled variables. Its frequency arguments are $Bt/(qL)$, $\sqrt G(r,k)/(qL)$ and $Hs/(qL)$ up to the choice of ordering, each $O(B^{124\lambda})$ by (4). The arguments $a/B,b/B$ vary at rate at most $B^{421\lambda}$ on scale $Y$. Derivatives of the reciprocal $q^{-1}$ relative to its size cost at most $O_i(B^{425\lambda i})$ on that scale, using the lower bounds on the original $a,b$. For the last argument substitute $s=(t^3-a'b'c')/(9M)$, whose derivatives after scaling and dividing by $G/B$ cost at most
$$
O_i(Y^3 B/(MG))\ll_i B^{\mu+1200\lambda}
$$
for positive orders, vanishing above order three. These estimates and the chain rule give the stated bound, including the cutoff derivatives. The signs of $a',b'$ can be treated separately since their supports stay away from zero. A fixed cutoff at scale $Y$ can be inserted by (5).

In each residue class modulo $R$ scale down by $R$. The homogeneous function $D_d$ is unchanged by common unit scaling, so a translation gives the same estimate as in (5) of the [finite-transform proof](CubicSwitch.md#a-single-character-on-the-ordinary-cubic). Partition the scaled support with a smooth partition of unity into $O(B^{40\mu})$ boxes of side
$$
T_0=Y B^{-10\mu}/R\ge B^{1-30\mu}.
$$
After scaling each box to unit size the derivatives are uniformly bounded. Such a partition is obtained by translates of a fixed smooth bump with a positive periodic sum, divided by that sum. We have $d\ll B^{2-\delta+200\lambda}<T_0^2$ for large $B$. Thus each box costs $O_\epsilon(T_0^{2+\epsilon})$. Even charging all $R^4$ classes, for any fixed small $\epsilon>0$ this costs
$$
\ll_\epsilon B^{2+130\mu+2\epsilon}
$$
per $W,D,e$. There are $O(B^{2-\delta+200\lambda})$ choices of $W$, $B^{o(1)}$ choices of $D$ per $W$ and at most $B^\mu$ values of $e$. Including the common factor gives $O(B^{4-\delta/2})$ by taking $\epsilon<\delta/10$. The exceptional costs above, including that common factor where required, are smaller than $B^{4-\lambda/(4A)}$ by a fixed power. Summing over the intervals proves (1).

## Effect on the order-three plane count

Fix $A\ge1$ and $0<\delta<1/2$, and now choose $0<\eta\le\lambda/(100 A)$ in [the preceding estimate](DualCubicCount.md). Use its parameters $\tau=\eta/10000$, $h=\tau/(10^5A)$, $Q=B^{2-\eta}$, $D_*=B^{5/2-\eta}$ and $X=B^4$. Let $J_h^{\rm mid}(T)$ be the [four-variable sum](DualCubicCount.md#the-four-variable-term) with the further restriction $g\le B^{2+\delta}$. Then for some $\kappa>0$,
$$
\sum_{Q<q(T)\le D_*}\big(J_h(T)-J_h^{\rm mid}(T)\big)
\ll X B^{-\kappa}.
\tag{7}
$$
This is a **signed** sum over $T$.

Indeed, fix all the choices in $\alpha$ other than the $U$ primes, and let $P_0$ be the product of the additional $V,H$ primes. For $g>B^{2+\delta}$ the remaining conditions are $g\le D_*/P_0$, $g$ squarefree with primes above $Z$, and $(g,P_0)=1$. Every such $g$ determines $T$ uniquely with the fixed choices. The coefficient $\overline f_\alpha$ has period $K\le B^{13\tau}$, taken to include every prime of $P_0$ and otherwise only primes up to $Z$. Hence $(g,K)=1$ is exactly the needed restriction on this range. The sum of the suprema of these coefficients is at most $B^{4\tau+5h+o(1)}$ as proved in the preceding estimate.

The real factor $\Phi$ is bounded by $O(B^{2h})$ with line variations of this order. Smooth it by convolution at width $B^{-\lambda}$ in the scaled variables. By [the line variation argument](LongProducts.md#step-4-the-cubic-term-cancels), the total change on the primary grid is $O(B^{4+2h}(B^{-\lambda}+B^{-1}))$ before the coefficient norms and the divisor bound for $g\mid m$. We exclude $vabc m=0$ throughout (1), so no new determinant-zero contributions arise. Apply (1) with the smooth factor divided by $B^{2h}$ and each periodic coefficient divided by its supremum, skipping zero coefficients. The resulting bound is
$$
\ll X B^{4\tau+7h-\lambda/(4A)+o(1)},
$$
which proves (7).

Consequently the [formula for the exact symmetric count](DualCubicCount.md#the-remaining-signed-sum) becomes, possibly decreasing $\kappa$,
$$
\boxed{\begin{aligned}
R(X)=\frac{12}{\pi^2}X
&+\sum_{Q<q(T)\le D_*} J_h^{\rm mid}(T)\\
&+\sum_{Q<q(T)\le D_*} M_h^{\rm out}(T)\\
&+\sum_{q(T)>D_*} M_h(T)+O(XB^{-\kappa}).
\end{aligned}}
$$
In the first sum $B^{2-\eta}<g\le B^{2+\delta}$ and every prime of $g$ is $1\bmod3$. This is where switching $G$ to $B^4/G$ supplies no fixed improvement at the center. Making the exponent band narrow by choosing smaller fixed parameters does not by itself bound its contribution. The second sum has extra primes outside $m$ of product $>B^\tau$. The third still has the original weights beyond the range of the lattice calculation.

The underlying representation count uses [Carlo Pagano's work with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). A bound of $o(X)$ for the combined signed remainder would establish the predicted second moment of 3-torsion. The [registered problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) asks for the entire Sylow distribution at every odd prime.
