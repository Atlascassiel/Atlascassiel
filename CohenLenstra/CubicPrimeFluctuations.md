# A prime-splitting test for the second 3-rank moment

Fix a prime $q>X$ and consider cubic fields of negative fundamental discriminant $D$ with $|D|\le X$. A field scores **2** if $q$ splits completely, **0** for splitting type $(2,1)$, and **−1** if $q$ is inert. Let $S_X(q)$ be the total and $M$ the number of these cubic fields up to isomorphism. I obtained an equivalent test for the conjectured average number of surjections onto $C_3\times C_3$. It is

$$
\frac{1}{M}\ \underset{Y<q\le2Y}{\operatorname{average}} S_X(q)^3
\ \longrightarrow\ 2
\qquad\text{if}\qquad
\frac{\log Y}{(\log X)^2}\ \longrightarrow\ \infty .
$$

The average gives every rational prime in the interval equal weight. In this same range $S_X(q)/\sqrt M$ converges in distribution to the standard normal, unconditionally. The value 2 in the cubic test is a finer assertion and remains open. [General cyclic-quotient argument](CyclicPrimeCumulants.md) · [Earlier degree-nine formulation of the same missing estimate](NonicSecondMoment.md)

## Mean, variance and third moment

A separate calculation reduces this same missing mean to a squarefree quadratic-twist mean square on a polynomial interval. It uses linear counts of cubic fields twisted by their discriminants. [Integer-twist proof and the remaining estimate](QuadraticTwistEnergy.md)

Write $N$ for the number of quadratic fields in the sample, $T_D=|\mathrm{Cl}(K_D)[3]|$, and $m_D=(T_D-1)/2$. Hasse's correspondence gives $m_D$ cubic fields of discriminant $D$, so $M=\sum_Dm_D$. Davenport–Heilbronn gives $M\sim N/2\sim 3X/(2\pi^2)$. The three scores are the number of residue-degree-one prime ideals in the cubic field minus one. [Bhargava, Taniguchi and Thorne, Theorem 1.2](https://arxiv.org/pdf/2107.12819)

First fix $X$ and average over primes with the prime bound tending to infinity. Conditional on the quadratic splitting signs, the block at $D$ is zero for an inert sign. For a split sign, it is $T_D-1$ with probability $1/T_D$ and $-1$ otherwise. The split blocks are independent. Their individual means are zero, their variances are $T_D-1$, and their third centered moments are $(T_D-1)(T_D-2)$. Averaging signs gives

$$
\mathbb E S_X=0,\qquad \mathbb E S_X^2=M,\qquad
\mathbb E S_X^3=M+\tfrac12\sum_D(T_D-1)(T_D-3).
$$

The last product counts the choices of two independent characters modulo 3, hence the surjections to $C_3^2$. At $D=-4027$, $T_D=9$. The four cubic fields there contribute variance 4 and third moment 28. The excess $28-4=24$ is half the 48 surjections. Treating the four cubic scores as independent gives the incorrect third moment 4. [Class-field independence argument and trace formula](CyclicPrimeCumulants.md)

## A quantitative normal approximation in the fixed-cutoff prime law

Given the signs, put $V=\sum_{D\ {\rm split}}(T_D-1)$. Distinct signs are pairwise independent. Thus $\mathbb EV=M$ and $\mathrm{Var}(V)=\tfrac14\sum_D(T_D-1)^2$. Heath-Brown and Pierce give $\sum_DT_D^2\ll_\epsilon X^{23/18+\epsilon}$. In the conditional sum, the third absolute moment of each variable is at most $2T_D^2$. On $V\ge M/2$, the independent-variable Berry–Esseen inequality therefore gives a uniform distribution-function error $O_\epsilon(X^{-2/9+\epsilon})$ after division by $\sqrt V$. The complementary event has probability $O_\epsilon(X^{-13/18+\epsilon})$. To replace $\sqrt V$ by $\sqrt M$, the distance between the two normal distribution functions on $V\ge M/2$ is at most a constant times $|V/M-1|$, by differentiating in the scale. Its expectation is $O_\epsilon(X^{-13/36+\epsilon})$. The Kolmogorov distance for $S_X/\sqrt M$ is consequently $O_\epsilon(X^{-2/9+\epsilon})$. This rate is for the prime-density law at each $X$. [Heath-Brown and Pierce, Corollary 1.4](https://arxiv.org/pdf/1409.3177) · [Berry's independent-variable theorem](https://doi.org/10.1090/S0002-9947-1941-0003498-3)

## One growing interval of rational primes

For example, take $Y=\exp((\log X)^2\log\log X)$. Here are the uniformity details needed to let both bounds grow. Fix a moment order $k$. Expand $S_X^k$ in ordered tuples of $k$ cubic fields. Let $E$ be the compositum of their Galois closures, $F$ the compositum of the distinct quadratic resolvents and $H=\mathrm{Gal}(E/F)$. The degree of $E$ is at most $6^k$. Its discriminant is at most $X^{O_k(1)}$ because each closure is unramified of degree three over its quadratic field, and the root discriminant of a compositum is at most the product of the root discriminants. The same bounds hold with constants depending on $p,J,k$ for the fixed cyclic levels in the general trace formula.

The tuple score vanishes off $H$, since each cubic standard character vanishes at a reflection. On $H$ it is a product of sums of two opposite linear characters. Its mean $b$ over $H$ is a nonnegative integer, the multiplicity of the trivial character. For each contributing conjugacy class in $H$, apply Thorner–Zaman, Theorem 1.4 with the same abelian subgroup $H$. Each Hecke conductor norm in that theorem is bounded by the relative discriminant norm by the conductor–discriminant formula, hence by $X^{O_k(1)}$. The error after normalizing by $\mathrm{Li}(2Y)-\mathrm{Li}(Y)$ is $O_{k,A}(X^{-A})$ for every fixed $A>0$. Indeed its two exponentials have exponents at least constant multiples of $\log Y/\log(2X)$ and $\sqrt{\log Y}$, respectively. The bound applies at both endpoints. The prime number theorem gives the same normalization accuracy for the number of rational primes in the interval. [Thorner and Zaman, Theorem 1.4](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=6)

The possible exceptional character on $H$ is real and therefore trivial because $|H|$ is odd. Any exceptional zero here belongs to $\zeta_F$. Its factor is common to every class in $H$. Thus the tuple average is $b/[F:\mathbf Q]$ times $1-\eta$, up to the above absolute error, where $\eta=0$ in the absence of a zero. Otherwise,

$$
\eta=\frac{\mathrm{Li}((2Y)^\beta)-\mathrm{Li}(Y^\beta)}
           {\mathrm{Li}(2Y)-\mathrm{Li}(Y)}
\ \le\ Y^{-(1-\beta)}.
$$

This follows by differentiating the numerator as a function of the prime bound. The absolute errors still vanish after summing over $O_k(X^k)$ tuples. A tuple with $b=0$ contributes only that error. The product-kernel argument shows $b=0$ whenever a discriminant appears only once.

For $k=2,3$, only a single discriminant can survive. Then $F=K_D$ and $\zeta_{K_D}=\zeta L(s,\chi_D)$. By Landau–Page, for all but at most one $D$ we have either no exceptional zero or $1-\beta\gg1/\log(2X)$. Their total error decays faster than every power of $X$. The possible remaining discriminant contributes $O(T_D^2)\ll_\epsilon X^{2/3+\epsilon}=o(X)$ by the known pointwise 3-torsion bound. The same-discriminant coefficients are nonnegative, so this bound applies to the sum of all its affected tuples. The interval second moment is therefore $M+o(X)$ and the third is $M+\tfrac12\sum_D(T_D-1)(T_D-3)+o(X)$. This proves the claimed equivalence. [Landau–Page in Ford, Green, Konyagin, Maynard and Tao, Lemma 7.1](https://www.ams.org/journals/jams/2018-31-01/S0894-0347-2017-00876-2/S0894-0347-2017-00876-2.pdf#page=32) · [Pointwise 3-torsion bound, equation (1.2)](https://arxiv.org/pdf/1409.3177#page=2)

For the simultaneous normal law, group the $k$ tuple positions into $s$ discriminant blocks of sizes $\ell_i\ge2$. At one discriminant the sum of the nonnegative constant coefficients over all cubic choices in a block is the $\ell_i$-th conditional raw moment of its total trace. It is at most $2(T_D-1)T_D^{\ell_i-2}$. Summed over the discriminants, the contribution of that grouping is $O_k(X^s B^{k-2s})$, where $B=\max_D T_D\ll_\epsilon X^{1/3+\epsilon}$. If any block has size greater than two, this is $o(M^{k/2})$.

For pairs, the constant coefficient is 2 for identical cubic fields and zero for two different fields of the same discriminant. Choose the field in each pair independently and uniformly from the $M$ cubics. Its discriminant has maximum probability $\max_D m_D/M\ll_\epsilon X^{-2/3+\epsilon}$. For a nonempty subset of these pairs, prescribing the product of their primitive quadratic characters forces the final character once the others are fixed. Thus the probability of a repetition, a sign relation, or a subset product equaling the unique possible Landau–Page character of conductor at most $X^{O_k(1)}$ is $o(1)$. Here the conductor bound follows by multiplying the quadratic discriminants. For all other paired choices, $[F:\mathbf Q]=2^s$ and all factors of $\zeta_F$ are free of the exceptional zero in that region. Each tuple then has mean $1+O_{k,A}(X^{-A})$. The omitted paired tuples have bounded means. The normalized even moments tend to $(k-1)!!$, and the odd moments tend to zero. The standard normal is determined by its moments. This proves convergence in distribution on the simultaneous interval.

## A bounded test for the missing coefficient

A prime with a very large score contributes its cube to the preceding test. I also obtained an equivalent test using a single bounded function. In the fixed-$X$ prime-density law and for each fixed real $t$,

$$
\sqrt M\,\mathbb E\sin(t S_X/\sqrt M)
 =-\frac{t^3e^{-t^2/2}}6\,\frac{\mathbb E S_X^3}{M}
   +O_{t,\epsilon}(X^{-1/12+\epsilon}).
$$

Thus at $t=1$ the $C_3^2$ arithmetic mean tends to one exactly when the left side tends to $-1/(3\sqrt e)$. Since $\mathbb E S_X^3\ge M$, the limsup of the left side is unconditionally at most $-1/(6\sqrt e)$. Ordinary weak convergence to a normal gives $\mathbb E\sin(S_X/\sqrt M)\to0$. The scaling by $\sqrt M$ extracts the missing coefficient.

To prove the estimate, condition on the quadratic signs again. Put $u=t/\sqrt M$, let $K_3$ and $K_4$ be the third and fourth conditional cumulants, and keep the conditional variance $V$. Each split block $Z$ has $\mathbb E|Z|^\ell\le 2T_D^{\ell-1}$ for $\ell\ge2$. Also $|u|\max T_D=o(1)$. Taylor expansion of the logarithm of the characteristic function about zero gives

$$
\log \mathbb E(e^{iuS_X}\mid{\rm signs})
  =-u^2V/2-iu^3K_3/6+u^4K_4/24
      +O_t(|u|^5\sum_D T_D^4).
$$

For the remainder at a single block, the characteristic function is bounded away from zero along the segment since $|u|\max T_D=o(1)$. Its fifth logarithmic derivative is bounded by a constant times $\mathbb E|Z|^5$ because each product of ordinary moments of total degree five has this bound by Hölder. These estimates are uniform in the signs.

Heath-Brown–Pierce gives $\sum T_D^2\ll X^{23/18+\epsilon}$, $\sum T_D^3\ll X^{14/9+\epsilon}$ and $\sum T_D^4\ll X^{11/6+\epsilon}$. Hence $|u^3K_3|\ll X^{-2/9+\epsilon}$, $|u^4K_4|\ll X^{-4/9+\epsilon}$, and the remainder is $O(X^{-2/3+\epsilon})$. On exponentiating and taking imaginary parts, the cubic of $u^3K_3$ and its product with $u^4K_4$ have that same error. What remains is $-e^{-u^2V/2}u^3K_3/6$. Replacing $V$ by $M$ in this factor costs at most $O(X^{-2/9+\epsilon}\,\mathbb E|V/M-1|)=O(X^{-7/12+\epsilon})$. Finally $\mathbb E K_3=\mathbb E S_X^3$ because the conditional means vanish. Multiplying by $\sqrt M$ proves the claim. [Heath-Brown and Pierce, Theorem 1.2 and Corollary 1.4](https://arxiv.org/pdf/1409.3177#page=4)

For a single explicit interval the bounded test, with the same asymptotic error, holds for example at $Y=\exp(\exp(X^2))$. Here one can control the whole distribution. There are $M=O(X)$ cubic Galois closures, so their compositum and all its subcomposita have degree at most $6^M$ and log discriminant at most $\exp(O(X))$. Resolve the signs as in the all-target argument by inclusion–exclusion. For each specified collection of split fields, its rotation subgroup is odd and abelian. Theorem 1.4 gives class-count errors bounded by $\exp(-\exp(cX^2))$ after prime normalization for some $c>0$. Any exceptional zero belongs to the zeta function of a multiquadratic sign field. Its quadratic Dirichlet characters have conductors at most $X^{O(X)}$ and the elementary real-zero bound $1-\beta\gg q^{-1/2}/\log^2(2q)$ makes its contribution smaller than the same bound after decreasing $c$. Expanding over at most exponentially many sign patterns, subsets and Galois elements still gives total variation error smaller than every power of $X$. This conservative range for the bounded test is much larger than the proven range for the cubic raw moment. [Uniform Chebotarev estimate](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=6) · [Real-zero bound in the proof of Lemma 7.1](https://www.ams.org/journals/jams/2018-31-01/S0894-0347-2017-00876-2/S0894-0347-2017-00876-2.pdf#page=32)

As a numerical check on the sign and normalization, the exact probability model for the five discriminants in the finite-pool experiment has $(M,\mathbb E S_X^3)=(8,32)$. For 65,536 independent repetitions of that finite model, the scaled sine at $t=1$ differs from $-4e^{-1/2}/6$ by less than $0.00000016$. This control uses repetitions of a finite probability model. The actual prime intervals and their sizes are listed separately. [Finite characteristic-function check](check-cyclic-prime-cumulants.py) · [Actual prime pools](CyclicPrimeCumulants.md#evaluating-a-finite-prime-pool-exactly)

There is a precise obstruction to deducing the coefficient from the known mean and Gaussian limit alone. In a finite-group probability model, assign torsion sizes $1,3,9$ with respective proportions $1/2+3a,\ 1/2-4a,\ a$, for rational $0\le a\le1/8$. Realize these groups with ranks zero, one and two. Every such population has mean torsion 2 and $M/N=1/2$. Take independent signs and rotations per group. Repeating a population gives the standard normal limit by the central limit theorem, while its mean number of $C_3^2$ surjections is exactly $48a$ and its cubic coefficient is $1+48a$. Taking $a=0,1/48,1/24$ gives coefficients 1, 2 and 3. These are finite-group controls. Determining the arithmetic value requires information about which groups occur together with actual quadratic discriminants.

## The two-factor test at any odd prime

Use the general traces at fixed levels $a\le b\le c$ and retain the **ordinary** prime sign. The same tuple calculation applies since the difference of the two permutation characters is a sum of primitive linear characters on rotations and is zero on reflections. For orders two and three, total conditional coefficients at one $D$ are $T_{D,a}-1$ and $(T_{D,a}-1)(T_{D,b}-2)$, respectively. The number of cyclic companions is $O_{p,J}(X^{3/2}\log(2X))$, so the sum of the uniform tuple errors stays negligible.

For general $p$, control the exceptional field by its class number $h_D$. Put $\lambda=1-\beta$. The class number formula and the zero give $h_D\ll \sqrt X\,\lambda(\log(2X))^2$ when $\lambda\ll1/\log(2X)$. Indeed $L(1,\chi_D)$ is at most $\lambda$ times the maximum derivative on $[\beta,1]$. Truncate the differentiated Dirichlet series at $X^2$. Absolute values bound the initial sum, which is $O(\log^2(2X))$ since $n^\lambda=O(1)$ there. Partial summation with $|\sum_{n\le u}\chi_D(n)|\le |D|$ bounds the tail by $O(X(X^2)^{-\beta}\log(2X))$. It follows that

$$
h_D^2\eta\ll X(\log(2X))^4\,\lambda^2 e^{-\lambda\log Y}
\ll X\frac{(\log(2X))^4}{(\log Y)^2}=o(X).
$$

Thus the **unnormalized** second and mixed third expectations in the growing interval have absolute error $o(X)$ against the prime-density formulas for every fixed odd $p$ and all fixed levels. Recursion from the second moments and the mixed third moments recovers $\sum_DT_{D,a}T_{D,b}$ with that error. This gives simultaneous prime tests for all Hom targets with at most two cyclic factors. The class-number estimate covers these targets even when a uniform pointwise saving over $\sqrt{|D|}$ for their torsion remains unknown.

## Why small primes give a different answer

For this paragraph, set a cubic field's score to zero when $q$ ramifies. With $q\ge5$ and $q\le X^{1/6-\delta}$ for fixed $\delta>0$, the aggregate score is negative of order $X^{5/6}q^{-1/3}$. In Bhargava–Taniguchi–Thorne's local counts, twice the leading completely split mass equals the inert mass. For $u=q^{-1/3}$, the local secondary difference, apart from its positive common factor, is $2(1+u)^3/6-(1+u^3)/3=u+u^2$. The global secondary coefficient is negative since $\zeta(1/3)<0$. The common local factor and the product imposing no total ramification at other primes are bounded above and below by positive constants uniformly in $q$. The error $O_\epsilon(X^{2/3+\epsilon}q^{2/3})$ is smaller throughout the stated range on choosing $\epsilon<\delta$. This identifies a systematic bias in substituting a small prime into the large-prime test. [Local cubic densities, Theorem 1.3 and Table 1](https://arxiv.org/pdf/2107.12819#page=3)

My PARI census through $|D|=5{,}000$ found 1,524 quadratic fields and 508 cubic fields. For all 46 primes through 199, 67,605 unramified field-prime comparisons matched independent ideal-class coordinates. PARI used maximal-order factorization in 121 polynomial-index cases. Exactly three quadratic fields had $T_D=9$. The limiting prime variance for this finite sample is 508 and its third moment is 580. The 144 surjections account for the difference. At the primes 2, 3, 5, 7 and 11 the actual scores, with ramified fields omitted, were $-88,-97,-103,-117,-93$. [Reproduce the census](check-cubic-prime-fluctuations.gp)

The correspondences and analytic estimates above are due to their cited authors. I combined them to get these prime laws and the explicit equivalent test. To prove the first unknown moment, the cubic score still needs a third-moment estimate $2M+o(X)$ by a method independent of the unknown surjection count. The full conjecture also requires the other targets. — Syxtek
