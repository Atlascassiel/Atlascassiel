# The local factors in the second moment of 3-torsion

The [stronger estimate](DeterminantSieve.md) extends the tests through any fixed power of the logarithm and bounds mixed corrections for additional sets of primes. The proof below supplies its local masses and boundary estimates.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**I get the predicted coefficient for a count that checks a growing set of primes.** The real integral is $\pi^6/108$ and the normalized factor at each prime $p$, including 2 and 3, is $(1-p^{-2})^4$. Their product is $12/\pi^2$. The remaining problem is to control the change in the count when all other prime conditions are imposed with their weights.

There are two counts here. The [exact reconstruction](RankTwoReconstruction.md) gives the integer count $R(X)$ of all signed and ordered representations. The weighted count $R_{\rm cut}(X)$ below uses the same real inequalities up to a shrinking boundary exclusion and tests divisibility only at small primes. With $B=X^{1/4}$ it satisfies

$$
\boxed{\displaystyle R_{\rm cut}(X)=\frac{12}{\pi^2}X+O\left(\frac{X}{\log X}\right).}
$$

It tests every prime up to $\lfloor(\log B)/12000\rfloor$ for sufficiently large $B$. This conservative choice is for an asymptotic argument. For genuine planes the real boundary can be removed with a power saving using the estimates in the manuscript, as shown below. This count can give fractional weight to a tuple that fails a larger-prime test. It supplies neither a lower nor an upper bound for $R(X)$. The estimate $R(X)-R_{\rm cut}(X)=o(X)$ would give mean $|\mathrm{Cl}(D)[3]|^2\to6$ using the exceptional bounds in the reconstruction note. I have not proved this estimate.

The starting coordinates and the exceptional bounds are due to [Carlo Pagano, Part II, Sections 3–4, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The calculation here uses a rational change of variables to evaluate the volumes. [Lean determinant certificate](RankTwoMass.lean) · [Independent check](check-rank-two-mass.py) · [Results](RankTwoMassCheck.json)

## Put the middle coefficients into the count

Keep the notation $r=(v,a,b,c,x,y,z)$, $m=abc-v^3$, $Y_i=A_i/m$, $D=F/m^4$, $P=Y_2Y_3Y_4$, $\beta,\alpha_i$ of the [integer test](RankTwoReconstruction.md#the-integer-test). Add three integer variables $\ell_i$ for the middle coefficients. This gives ten integer variables. Use the following product measure in them. At any place $w$ write

$$
d\mu_w=\frac{d^7 r}{|m|_w^2}\prod_{i=2}^4\frac{d\ell_i}{|2Y_i|_w}.
$$

The differentials mean ordinary Lebesgue measure at the real place and additive Haar measure giving $\mathbb Z_p$ volume one at a prime $p$. We omit zero denominators.

* At the real place require $v>0$, all $q_i n_i\ne0$, $X\le -D<2X$, $Y_i>0$, and $0<|\ell_i|<Y_i<(\ell_i^2-D)/(4Y_i)$.
* At $p$, require all ten input variables integral over $\mathbb Z_p$ and each $Y_i$ integral and nonzero. Require $D$ integral and locally fundamental. For odd $p$ this means $p^2\nmid D$. At 2 require $D\equiv1\bmod4$ or $D\equiv8,12\bmod16$. If $p\mid Y_i$, require $p\mid q_i$ exactly when $p\mid D$, and in that ramified case require $\mathrm{ord}_p(Y_i)=1$. Impose $\ell_i^2-D\in4Y_i\mathbb Z_p$ and $q_i\ell_i-w_i\in2Y_i\mathbb Z_p$.

Here $w_i=W_i/m^2$ where $W_i=q_i(S-3v^2 xyz)-2n_i^3m$. This follows by expansion, certified by **cube_trace** in Lean. This form works even for a local residue with very high $\mathrm{ord}_p(v)$.

For integer inputs passing every test, the pointwise product of these real and prime **weights** is one. Indeed $|t|_\infty\prod_p|t|_p=1$ for every nonzero rational $t$. The $Y_i$ are then positive integers, and $0<|\ell_i|<Y_i$ forces $Y_i>1$. There is at most one allowable integer $\ell_i$ per row by the congruences and the interval. Thus the integer sum of the full product is exactly $R(X)$. This argument only multiplies weights at a single point. Interchanging an infinite set of local conditions with a limit of integer sums is the unresolved issue.

## The change of variables

Work at any place in the quadratic algebra $K$ formed by adjoining a formal $\sqrt D$, with conjugation changing its sign. This includes the split algebra. Put $e=(\delta+\sqrt D)/2$, where $\delta=0$ at the real place and at odd primes. At 2 take $\delta$ to be the parity of $D$. At a finite prime $1,e$ is an integral basis of the maximal order $\mathcal O$. Write $d^2\lambda$ for additive measure in this basis. Introduce three elements

$$
\lambda_2=\alpha_2/Y_2,\qquad \lambda_3=\alpha_3/Y_3,\qquad
\lambda_4=\beta/(\lambda_2\lambda_3).
$$

Their norms are $Y_2,Y_3,Y_4$. Conversely, given $D$ and these elements of nonzero norm, use

$$
\begin{aligned}
Y_i&=N(\lambda_i),&\beta&=\lambda_2\lambda_3\lambda_4,\\
\alpha_2&=Y_2\lambda_2,&\alpha_3&=Y_3\lambda_3,\qquad
\alpha_4=\beta^3/(\alpha_2\alpha_3).
\end{aligned}
$$

Read $v,q_i,n_i$ as the coefficients of $e$ in $\beta,\alpha_i,\beta\overline{\alpha_i}/Y_i$, respectively. The identities in [the forward calculation](RankTwoReconstruction.md#from-a-plane-back-to-the-integers) show these are inverse maps off the zero loci of the required denominators and coordinates. Those exceptional polynomial loci have volume zero. We may change charts there for integration. This does not discard integer points in the definition of $R(X)$.

The measure identity is
$$
\boxed{\displaystyle
\frac{d^7r}{|m|_w^2}=|1/2|_w\,dD\,d^2\lambda_2\,d^2\lambda_3\,d^2\lambda_4.}
$$

### Proof of the Jacobian

Hold $v,a,b$ fixed. In the Jacobian of $(u,Y_2,Y_3,Y_4)$ with respect to $(c,x,y,z)$, multiply the first row by $m^2$, each other row by $m$, and the first column by $m$. The first column becomes $mU_c-2abU$ followed by $m(A_i)_c-ab A_i$. The other columns are the $x,y,z$ derivatives of $(U,A_2,A_3,A_4)$. The determinant of this cleared matrix is $-v^2 W_2 W_3$. The [Lean proof](RankTwoMass.lean) expands the determinant and checks this polynomial identity over every commutative ring.

Divide by $m^6$. Replacing $u$ with $D=(u^2-4P)/v^2$ multiplies the determinant by $2u/v^2$. The resulting determinant is $-2u w_2 w_3/m^2$. Hence the transformed measure, before using the $\lambda_i$, is

$$
|1/2|_w\,dD\,dY_2\,dY_3\,dY_4\,
\frac{da}{|w_2|_w}\frac{db}{|w_3|_w}\frac{dv}{|u|_w}.
$$

For $\lambda=h+te$ the derivative of $N(\lambda)$ with respect to $h$ is $\mathrm{Tr}(\lambda)$. Thus its area element is $dY\,dt/|\mathrm{Tr}(\lambda)|_w$. At fixed $Y_i$ the factors for $\alpha_2,\alpha_3$ give exactly the corresponding area elements for $\lambda_2,\lambda_3$ after including $dY_2,dY_3$. For fixed $\lambda_2,\lambda_3$, multiplication by their product has determinant $Y_2Y_3$ and carries $Y_4$ to $P=Y_2Y_3Y_4$. Those factors cancel in $dY_4\,dv/|u|_w$. This proves the identity. One may work on compact coordinate neighborhoods where the displayed traces are nonzero and exhaust the full-measure domain. [Mihnea Popa, p-adic integration, change of variables](https://people.math.harvard.edu/~mpopa/571/chapter3.pdf#page=11)

## The finite primes

Fix a locally fundamental $D$. First integrate the three $\ell_i$. The local version of the reconstruction gives one coset of $2Y_i\mathbb Z_p$ per row. Its volume cancels $|2Y_i|_p$ in the denominator. It remains to calculate the volume of the triples of $\lambda_i$ giving primitive cube roots of ideals.

Fix three primitive integral local ideals $I_i$. The necessary and sufficient fractional ideals generated by the $\lambda_i$ are

$$
(\lambda_2)=I_2\frac{I_2}{\overline I_2},\qquad
(\lambda_3)=I_3\frac{I_3}{\overline I_3},\qquad
(\lambda_4)=I_4\frac{\overline I_2}{I_2}\frac{\overline I_3}{I_3}.
$$

Indeed, start with $(\alpha_i)=I_i^3$ and $(\beta)=I_2 I_3 I_4$ and use $(Y_i)=I_i\overline I_i$. Conversely any generators of the displayed ideals have norms generating $I_i\overline I_i$ over $\mathcal O$. The formulas give exactly those prescribed ideals for $\alpha_i,\beta$. Their coefficients are integral, as are those of the cross-elements since $(\beta\overline{\alpha_i})\subseteq(Y_i)$. This recovers all local tests, including when $p$ divides $v$ or when $p^2$ divides $m$. Distinct triples of ideals give disjoint sets of generators by unique cube roots.

Every local ideal has a generator, say $\tau_i$ for $I_i$. The factors $I_i/\overline I_i$ are generated by $\tau_i/\overline{\tau_i}$ of norm one. Multiplying by them or their inverses preserves area. Thus each of the three displayed sets has the same area as the generators of the corresponding $I_i$. Summing over all primitive ideals independently is now easy. Their generators fill $\mathcal O\setminus p\mathcal O$ up to the zero-norm locus, giving area $1-p^{-2}$ in each of the three variables. This argument covers split, inert and ramified primes.

For odd primes the allowed $D$ have measure $1-p^{-2}$. At 2 there are six allowed residues out of sixteen, so the measure is $3/8$. The Jacobian contributes $|1/2|_2=2$ and gives $3/4$ after multiplication. Thus at **every** prime the local integral is

$$
\boxed{\sigma_p=(1-p^{-2})^4.}
$$

## The real place

Write $d=-D$, $s=\sqrt d/2$. With the embedding $e=is$ the area of one element in polar coordinates is $dY\,d\theta/(2s)$. Here $Y$ is the squared radius. The condition $v>0$ is $\sin(\theta_2+\theta_3+\theta_4)>0$, so the allowed angular volume is $(2\pi)^3/2=4\pi^3$. The other nonvanishing requirements remove sets of volume zero.

At fixed $Y>0$ the normalized length for $\ell$ is the fraction of $(-Y,Y)$ satisfying $4Y^2<\ell^2+d$, with the single point zero excluded. In terms of $r_0=Y/s$ it is

$$
W(r_0)=
\begin{cases}
1 & 0<r_0\le1,\\
1-2\sqrt{1-r_0^{-2}} & 1<r_0<2/\sqrt3,\\
0 & r_0\ge2/\sqrt3 .
\end{cases}
$$

The integral of $W$ is $\pi/3$, since $\sqrt{t^2-1}-\arccos(1/t)$ is an antiderivative of $\sqrt{1-t^{-2}}$ for $t>1$. Each of the three norm integrations therefore contributes $s\pi/3$. Including the Jacobian gives

$$
\sigma_\infty(X)
=\int_X^{2X}\frac12\,\frac{4\pi^3}{(2s)^3}
  \left(\frac{s\pi}{3}\right)^3\,\mathrm{d}d
=\frac{\pi^6}{108}X.
$$

Consequently
$$
\sigma_\infty(X)\prod_p\sigma_p
=\frac{\pi^6 X}{108}\zeta(2)^{-4}=\frac{12X}{\pi^2}.
$$

The three middle coefficients have been integrated as coordinates. The computation assumes no independence or equidistribution of their actual integer residues.

## A growing set of prime conditions

The following elementary estimates make the product a theorem about a finite weighted sum. All logarithms are natural. Define
$$
Z=\lfloor(\log B)/12000\rfloor,\quad
J_p=\left\lceil\frac{2\log Z}{\log p}\right\rceil,\quad K_p=108J_p,\quad
\epsilon=B^{-1/16}.
$$
Use sufficiently large $B$ so $Z\ge2$.

Define $R_{\rm cut}(X)$ by summing over the ten integer inputs. Use the real weight and inequalities above with the extra restrictions $|m|\ge\epsilon B^3$ and $Y_i\ge\epsilon B^2$. For each $p\le Z$ multiply by the local weight and indicator specified above with $\mathrm{ord}_p(m)<K_p$ and $\mathrm{ord}_p(Y_i)<J_p$. A failed test gives weight zero. At each $p>Z$ use weight one, with no local test. Here are the error estimates that justify the formula at the start.

### A uniform bound near the determinant zero set

Write $[a]_e$ for the coefficient of $e$ in $a\in K$. In the three element coordinates, denominators in $abc$ cancel exactly and
$$
m=[\lambda_2]_e[\lambda_3]_e[\lambda_2^2\lambda_3^2\lambda_4^3]_e
-[\lambda_2\lambda_3\lambda_4]_e^3.
$$
Write $\lambda_i=h_i+t_i e$. Use $T=t_4$ as a variable while keeping $h_2-T,h_3-T,t_2,t_3,h_4$ fixed. This linear change has absolute determinant one. The first term has degree at most seven in $T$. In the second term, the coefficient inside the cube has leading term $T^3$ because the leading factors are $T,T,Te$. Thus $m$ has degree nine and leading coefficient $-1$, uniformly in $D$ and the other five coordinates.

If $|m|\le\rho$ then one of the nine roots in an algebraic closure is within $\rho^{1/9}$ of $T$. On the real line this costs length at most $18\rho^{1/9}$. Over $\mathbb Q_p$ the intersection of each such ball with $\mathbb Q_p$ is empty or lies in a ball about one of its rational points of the same radius. Its measure is at most $\rho^{1/9}$.

At the real place rescale the first four variables by $B$, the last six by $B^2$, dividing each by its stated scale. Then $D$ scales by $B^4$, $m$ by $B^3$ and $Y_i$ by $B^2$. The normalized real region is bounded by the norm inequalities in the reconstruction. In the $\lambda_i$ coordinates it is bounded as well, since $1\le -D<2$ after scaling and $Y_i<1$. After integrating the $\ell_i$, their normalized lengths are at most one. The small-$m$ exclusion costs $O(\epsilon^{1/9})$ of normalized volume. A small-$Y_i$ exclusion costs $O(\epsilon)$ by polar coordinates. Thus the total loss at the real place is $O(X B^{-1/144})$.

### Prime tails at finite precision

Fix $p\le Z$, put $J=J_p$, $K_0=K_p$. In the local ideal calculation, the generator set of an ideal of norm $p^k$ has measure at most $p^{-k}$. There are at most two primitive ideals per $k$. At a split prime one exponent must be zero, at an inert prime only the unit ideal occurs, and at a ramified prime the exponent is zero or one. Thus the loss from any $\mathrm{ord}_p(Y_i)\ge J$ is $O(p^{-J})$ uniformly.

For the remaining ideals every $\lambda_i$ lies in $p^{-2J}\mathcal O$. Indeed $I^{-1}=\overline I/(N I)$, and each of the displayed fractional ideals for the $\lambda_i$ uses at most two inverse ideals of norm less than $p^J$. The five free coordinates in the determinant estimate have volume at most $p^{10J}$. The excluded part with $\mathrm{ord}_p(m)\ge K_0$ has volume at most a constant times
$$
p^{10J}p^{-K_0/9}=p^{-2J}.
$$
This calculation uses the area elements after integrating out the $\ell_i$, so there is no extra singular weight. The total loss over $p\le Z$ is $O(\sum_{p\le Z}p^{-J_p})=O(1/Z)$. Omitting $p>Z$ in the product of the integrals changes it by $O(\sum_{p>Z}p^{-2})=O(1/Z)$ as well.

### Periodic weights and the integer sum

At $p\le Z$ the truncated local function on integer inputs is periodic modulo $p^{L_p}$ with $L_p=4K_p+J_p+5$. First decide the cutoff on $m$. When it passes, division by $m^j$ in the integral formulas for $Y_i,D,w_i$ costs at most $j\,\mathrm{ord}_p(m)$ digits on integral outputs. To test integrality first compare the numerator valuation with this loss. For an integral quotient, changing the inputs by multiples of $p^{L_p}$ changes the unit part of the denominator by a multiple of $p^{L_p-\mathrm{ord}_p(m)}$. Thus at least $J_p+5$ digits remain, enough for both congruences, the fundamental discriminant test and every valuation used in the weight. This periodic definition uses the polynomial for $W_i$, with no division by $v$.

Let $Q=\prod_{p\le Z}p^{L_p}$. Since $J_p\ge2$, $L_p\le436J_p$ and $J_p\log p\le3\log Z$. We use $\pi(Z)\log Z\le4Z$ for sufficiently large $Z$, where $\pi(Z)$ counts primes. For example, summing $\sum_{n<p\le2n}\log p\le\log\binom{2n}{n}\le2n\log2$ over successive halvings, with rounding errors $O((\log Z)^2)$, gives $\sum_{p\le Z}\log p\le(2\log2+o(1))Z$. Splitting at $\sqrt Z$ gives the claimed bound. Hence
$$
\log Q\le5232 Z\le\tfrac12\log B.
$$

By the Chinese remainder theorem the mean of the product of truncated local functions over the ten residues modulo $Q$ is the product of their local integrals. This mean is at most one. In each residue class vector the rescaled lattice has four mesh lengths $Q/B$ and six mesh lengths $Q/B^2$. Its largest mesh is at most $B^{-1/2}$. The normalized truncated real weight is at most $\epsilon^{-5}$, and its support lies in a fixed box.

For clarity, the normalized grid sum, multiplied by cell volume, differs from the normalized real integral by $O(\epsilon^{-5}Q/B)$ uniformly in the residue vector. To see this, write the nonnegative weight as the integral of its superlevel indicators. A slice of any such set in one coordinate is a union of a bounded number of intervals and points. Clearing denominators gives a fixed number of polynomial sign tests of bounded degree, including the cutoff conditions. Zero polynomials impose constant tests. For one interval or point the grid error is at most twice the mesh. Replace one grid sum at a time by an integral, bounding the other nine total measures by the fixed box. Integrate the resulting bound over the levels from zero to $\epsilon^{-5}$.

The coordinate volume scales as $B^{16}$ and the weight as $B^{-12}$. Thus summing over residues with their nonnegative local weights gives an error $O(X B^{-3/16})$. Combining the real, prime and grid errors proves the asserted estimate for $R_{\rm cut}(X)$.

## The real boundary for actual planes

The same real cutoff can be imposed on the **full integer count** at a power-saving cost. This uses the manuscript's estimates, separately from the volume calculation. In the following argument let $B=X^{1/4}$. For any fixed $\eta>0$ the number of accepted tuples with some $Y_i<B^{2-1/16}$ or $|m|<B^{3-1/16}$ is
$$
O_\eta(B^{4-3/3136+\eta}).
$$

First discard every plane with any of its four least norms below $B^{2-1/32}$. Choose the omission of the largest label for this step. If that omission is degenerate, the Section 4 bounds cost $O(B^{3.999})$. Otherwise at least one retained ideal has small norm, and $|D|q_i^2$ is at most $4Y_i^3$. Hence $|q_i|<2B^{1-3/64}$. The four primary coordinates then occupy $O(B^{4-3/64})$ tuples. The [sparse-set estimate](CubicRatioExceptions.md) with exponent $1/49$ gives $O_\eta(B^{4-3/3136+\eta})$ planes. Each accounts for at most 192 representations even when all omissions are allowed.

Now suppose every least norm is at least $B^{2-1/32}$ and consider any nondegenerate omission with $|m|<B^{3-1/16}$. We describe the change required in [Pagano, Part II, Lemmas 6.3–6.5 and equation (7.2), pp. 51–60](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). In this paragraph use the paper's dyadic lower endpoints $Y_1,\ldots,Y_4$ for all four norms, and $V,M$ for $v,|m|$. Set
$$
Y_*=\max_i Y_i,\qquad L=(Y_*/Y_1)^{1/2}\ll B^{1/64},\qquad
\Delta=\max(1,B^4/(VM))\gg B^{1/16}.
$$

Keep the actual fourth ideal, of norm in $[Y_1,2Y_1)$, in all ideal identities. Its embedding and inequality (3.12) use minimality in **its own class**, which holds for every omission. Section 5 and the alignment in Lemma 6.4(1) use the ideal identities and this embedding. They require no ordering of the four norms. The following comparisons suffice for the two amplitudes in (7.2).

* In the numerical hypotheses of Lemma 6.3 put $Y_*$ in the upper-bound slot for $Y_1$. The other three norms and every coupled inequality stay unchanged. In the near-homogeneous case the two-dimensional amplitude in (6.8) has $1/\sqrt{Y_1}$, so the cost relative to this numerical bound is exactly $L$. The three-dimensional amplitude is unchanged.
* In the generic case the last inequality on p. 55 before canceling $Y_1$ instead has $Y_*$ on the right and the actual $Y_1$ on the left. Taking the square root introduces at most $L$ in the second term of (6.9). The estimates of (6.13) on pp. 57–58 use only the three retained sizes, the effective fourth coordinate length (6.12) and Lemma 6.3 with the same upper-bound slot. We do not need geometric summation in the twelve dimensions.

Thus the two-dimensional amplitude is at most $O(LB^4\Delta^{-1/2})=O(B^{4-1/64})$. The three-dimensional one is $O(B^4\Delta^{-1/14})=O(B^{4-1/224})$. Also $VM\ll B^{4-1/16}$. To sum (7.2), use the [three bounds in the sparse-set proof](CubicRatioExceptions.md#proof-of-the-sparse-set-estimate) with threshold one and all primary tuples in the box. In those bounds one can use the maximum of the two amplitudes and $VM$ in place of the common majorant. Indeed the multiplication by the fixed-specification tuple bound cancels $1/(VM)$ before the convergent local sums on pp. 62–63, and for $A_0M_{\rm bad}=1$ the unrestricted tuple count is $O_\eta(B^\eta VM)$. This gives $O_\eta(B^{4-1/224+\eta})$ including the logarithmically many boxes, by taking a smaller exponent in each divisor bound. Multiplicity is bounded by 192. Combining with the small-norm estimate proves the claim.

## What is still missing

The small-prime product has a controlled average. For an individual integer point the missing factors can be large, and a single large prime can also reject the point. To prove the asymptotic for $R(X)$ one needs cancellation in the **difference of weighted sums**, including large valuations for genuine points. The real boundary is controlled by the separate estimate above. Bounding only the tails of the local integrals does not bound this difference. The earlier [cubic-residue estimate](CubicResidueFourier.md) treats some products of good primes. The [sparse-set bound](CubicRatioExceptions.md) controls some exceptional families of actual witnesses. Neither supplies this difference. The [original Left to Solve problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) asks for much more than this one moment.

The [two Lean identities](RankTwoMass.lean) certify the trace formula and the polynomial determinant. The change of variables, local ideal calculation, and limiting estimate are mathematical arguments in this note. The [independent arithmetic check](check-rank-two-mass.py) verifies examples of the rational transformation and its full differential. Run **python -I -B check-rank-two-mass.py** here. The check uses exact rational derivatives for 18 permutations of field examples and 160 more inputs in two bases. It tests 64 degree-nine polynomials by finite differences and counts units in all three splitting cases for each prime through 13. It cannot certify a limiting estimate.
