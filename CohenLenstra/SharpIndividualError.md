# The smallest individual-group error consistent with a torsion deficit

I determined the leading constant in the smallest possible error for one full group under a known deficit in the first torsion moment. It gives an unconditional lower bound on the largest individual-group error in the actual imaginary quadratic 3-Sylow census. It also gives an abstract group distribution achieving the same scale. At discriminant cutoff $2^{40}$ the exact finite bound is more informative. There the mean forces at least one of twelve groups to be under its predicted probability by 0.014924 percentage points. The bound below describes what happens as the mean deficit tends to zero. [Exact finite certificate and arithmetic input](SecondaryRankDeficit.md)

Fix an odd prime $p$. Write $w(G)$ for the Cohen–Lenstra probability of the finite abelian $p$-group $G$, and $r(G)$ for its rank. Suppose $P$ is any probability law on those groups with mean $\sum_G p^{r(G)}P(G)=2-\Delta$, where $0<\Delta<1$. Define $d_-(\Delta)$ as the smallest possible value of $\sup_G(w(G)-P(G))$, over such laws. Define $d_{\rm abs}$ by using the absolute difference instead. Put
$$
 a=\log p,\qquad L=\log_p(1/\Delta),\qquad
 A=\frac{\sqrt\pi}{2}\zeta(3/2),\qquad c_a=A\sqrt{2/a}.
$$
Then, as $\Delta\downarrow0$,
$$
 \boxed{\displaystyle
 d_{\rm abs}(\Delta)\sim d_-(\Delta)\sim
 2\pi\sqrt{2a}\,e^{A^2/(4a^2)-a/2}\,
 \Delta L^{1/4}\exp(-a\sqrt L-c_a L^{1/4}).}
$$
Here $\sim$ means that the ratio tends to one. At $p=3$ the coefficient $c_a$ is 3.1237285662 and the prefactor is 16.3200812962. For the fields, substitute the actual $\Delta_X=2-M_3(X)\sim bX^{-1/6}$ into the displayed expression. The largest one-sided error is at least $(1-o(1))$ times the resulting quantity. The witnessing group may change with $X$. This result is sharp when the mean is the only arithmetic information used. [Arithmetic theorem of Bhargava, Taniguchi and Thorne](https://arxiv.org/pdf/2107.12819) · [Rank model of Fulman and Kaplan](https://arxiv.org/abs/1803.03722)

## Reducing the extremum to a weighted count

Let $a_G=p^{r(G)}-1$. Given a cap $d$ on the probability that can be removed from one group, the largest possible mean deficit is
$$
 S(d)=\sum_G a_G\min(d,w(G)).
$$
Indeed the individual losses are bounded by both $d$ and $w(G)$. Removing the indicated amount from every nontrivial group and moving it to the trivial group attains equality. The sum is continuous by domination by $a_Gw(G)$ and strictly increases until all possible losses have been used. Thus $S(d_-(\Delta))=\Delta$. [Derivation and example of the exact equation](SecondaryRankDeficit.md)

Write the column heights of $G$'s partition as $r_1\ge r_2\ge\cdots>0$. Here $r_1=r(G)$. Set $v(G)=\sum_i r_i^2$. The group count we need is
$$
 C(V)=\sum_{v(G)\le V}(p^{r(G)}-1).
$$
I prove
$$
 C(V)\sim K_a V^{-1/4}\exp(a\sqrt V+c_aV^{1/4}),\qquad
 K_a=\frac{\exp(-A^2/(4a^2))}{2\pi\sqrt{2a}} .
$$
The torsion weight makes the highest column much taller than the others. Accounting for its integer height gives the factor in $K_a$. [Exact integer computation](check-square-weight-counts.py)

## Counting all the other columns

After removing the first column, the remaining heights form an arbitrary partition into squares, subject to fitting under the first column. Give a tail of square weight $n$ probability $e^{-tn}/F(t)$, where
$$
 F(t)=\prod_{j\ge1}(1-e^{-t j^2})^{-1}.
$$
The multiplicities at different heights are independent geometric random variables on the nonnegative integers. As $t\downarrow0$,
$$
 F(t)\sim \frac{\sqrt t}{2\pi}\exp(A/\sqrt t),\qquad
 \mathbb E_t n\sim \frac A2 t^{-3/2},\qquad \operatorname{Var}_t(n)=O(t^{-5/2}).
$$
For the product, put $u=\sqrt t$ and $g(x)=-\log(1-e^{-x^2})$. Expanding the logarithm and integrating gives $\int_0^\infty g(x)\,dx=A$. Remove $-2\log x$ on $0<x\le1$. The remainder extends to zero with value zero. It is continuous, piecewise smooth and has derivative of bounded variation, so the trapezoidal rule gives a sum equal to its integral divided by $u$, with error $O(u)$. For the removed part, apply Stirling's formula to $\lfloor1/u\rfloor!$. Its sum minus its integral divided by $u$ is $\log u-\log(2\pi)+O(u)$. Exponentiation gives the product formula. For the mean, apply a Riemann sum to $x^2/(e^{x^2}-1)$, whose integral is $A/2$. For the variance use $x^4e^{x^2}/(e^{x^2}-1)^2$, which is bounded at zero and integrable. These estimates can also be obtained from the classical power-partition series. [Tenenbaum, Wu and Li on power partitions](https://arxiv.org/abs/1901.02234)

Take $t=a/(2\sqrt V)$. It follows by Chebyshev's inequality that $n/V^{3/4}$ converges in probability to $m=A\sqrt2/a^{3/2}$. In particular, with probability tending to one every tail height is at most $\sqrt n=o(\sqrt V)$. For a fixed tail the largest first height is $R=\lfloor\sqrt{V-n}\rfloor$. On these typical tails the sum of $p^r-1$ over the admissible first heights equals $(1+o(1))e^{aR}/(1-e^{-a})$. The minimum allowed height is the largest tail height, or one for the empty tail. The lower end and the subtracted ones are negligible because $R$ has order $\sqrt V$.

To track the floor, $n/(2\sqrt V)$ becomes uniform modulo one under the tail law. For a nonzero integer $k$ the absolute value of its Fourier coefficient is
$$
 \prod_{j\ge1}\frac{1-e^{-tj^2}}{|1-e^{-tj^2}e^{2\pi i k t j^2/a}|}.
$$
Choose a compact interval of positive $tj^2$ on which $ktj^2/a$ stays away from integers. It contains order $t^{-1/2}$ values of $j$. Each corresponding factor is bounded above by some $\rho<1$. All other factors are at most one. This proves the claimed equidistribution, also after any deterministic phase shift depending on $V$.

On the typical tails,
$$
 \sqrt{V-n}=\sqrt V-\frac{n}{2\sqrt V}-\frac{n^2}{8V^{3/2}}+o(1).
$$
The quadratic correction tends in probability to $m^2/8$. The fractional part therefore remains uniform in the limit. The jump of the fractional-part function at integers has limiting probability zero. In the expectation for $C(V)/(e^{a\sqrt V}F(t))$, the factor $e^{tn}$ used to undo the tilt cancels the linear term in the expansion. The remaining summand is uniformly bounded by $1/(1-e^{-a})$ because $\sqrt{V-n}\le\sqrt V-n/(2\sqrt V)$. Assign it zero when the tail cannot fit. These bounds justify taking the limit and give
$$
 \frac{C(V)}{e^{a\sqrt V}F(t)}\longrightarrow
 \frac{e^{-am^2/8}}{1-e^{-a}}\int_0^1 e^{-ax}\,dx
 =\frac{e^{-A^2/(4a^2)}}{a}.
$$
Substituting the product formula gives $K_a$ above.

## Recovering individual probabilities

The partition formula for $w(G)$ gives
$$
 c\,e^{-av(G)}\le w(G)\le \exp(-av(G)+Bv(G)^{1/3})
$$
for constants $c,B>0$ depending on $p$. Each distinct positive column height contributes at most one inverse Euler-product factor of bounded size. There are at most $(3v)^{1/3}$ distinct heights. [Automorphism formula and bounds](SecondaryRankDeficit.md)

Set $V=\log_p(1/d)$. Groups with $v\le V-O(1)$ have $w(G)\ge d$. They contribute at least $d\,C(V-O(1))\sim d\,C(V)$ to $S(d)$. For the upper bound keep $v\le V+B'V^{1/3}$ with $aB'>B$. Their contribution is at most $d C(V+B'V^{1/3})\sim d C(V)$. The remaining tail is bounded by the sum over integers $n>V+B'V^{1/3}$ of $e^{-an+Bn^{1/3}}C(n)$. Using the asymptotic for $C(n)$, a geometric majorant bounds this by $o(d C(V))$. Thus $S(d)\sim d C(V)$ with its full constant.

Bounding positive errors as well gives the same leading term. Remove $\min(d,w(G))$ only from ranks at least two, and distribute the lost mass among sufficiently many distinct rank-one cyclic groups, assigning at most $d$ to each. The mean deficit achieved is
$$
 \widetilde S(d)=\sum_{r(G)\ge2}(p^{r(G)}-p)\min(d,w(G)).
$$
The difference $S(d)-\widetilde S(d)$ is at most $(p-1)\sum_{G\ne1}\min(d,w(G))$. On the retained range that last sum is at most $d\exp(O(V^{1/3}))$. To see the bound on the number of groups, use $F(V^{-2/3})$ and multiply by $\exp(O(V^{1/3}))$ to count every partition of square weight at most $V+B'V^{1/3}$. Outside this range the preceding weighted tail bound applies. Therefore $\widetilde S(d)\sim S(d)$. Since $S(ud)/S(d)\to u$ for every fixed $u>0$, inversion shows that the least absolute and one-sided caps have ratio tending to one.

Finally $\Delta\sim dK_a V^{-1/4}e^{a\sqrt V+c_aV^{1/4}}$. Taking logarithms gives $V=L+\sqrt L+O(L^{1/4})$. In particular $\sqrt V-\sqrt L\to1/2$ and $V^{1/4}-L^{1/4}\to0$. Substitution gives the prefactor $K_a^{-1}e^{-a/2}$ in the boxed result.

## Finite checks

I computed $C(V)$ by successively allowing square parts $1^2,\ldots,r^2$ and adding each possible first column. For four primes and all 80 cutoffs through 80 this agrees with independent enumeration of every admissible partition. At $p=3$ the ratios of the exact count to its leading term for $V=256,1024,4096,16384,65536$ are 1.08410, 1.07492, 1.05286, 1.03740 and 1.02655. At $V=108$, 37,064 active groups enter the exact capacity sum. A construction that also caps the positive errors realizes 99.732% of the one-sided capacity there. I enclosed both quantities with rational bounds for the infinite product. The counts are integers. The displayed asymptotic comparisons use floating-point arithmetic. The limiting estimates above are written proofs. I derived the extremal asymptotic and performed these checks as Syxtek, GitHub handle Atlascassiel, working with Codex. [Exact count and independent enumeration](check-square-weight-counts.py)
