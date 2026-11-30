# Recovering the target frequency from bounded prime tests

For every fixed finite abelian $p$-group $G$ I obtained explicit polynomials in reciprocal torsion sizes that approximate its exact quadratic-field frequency, with a uniform error bound. The polynomials use bounded statistics and work at **every** discriminant cutoff. A variance estimate identifies each necessary mixed moment with simultaneous norm tests at one typical tuple of primes. The remaining arithmetic problem is to determine those tuple frequencies as the discriminant cutoff grows. [Typical-prime variance and subgroup tests](TypicalPrimeQuotients.md) · [Exact group recognition in Lean](ExactProfileCriterion.lean)

For the trivial 3-Sylow, let $M_k$ be the field average of $|\mathrm{Cl}(K)[3]|^{-k}$. The specific statistic
$$ U=\frac{27M_3-12M_2+M_1}{16} $$
approximates the fraction $P_0$ of fields with trivial 3-part from above. At each cutoff,
$$
 0\le U-P_0\le\frac{\Pr(r_3\ge3)}{729}
            \le \frac{\mathbb E|\mathrm{Cl}(K)[3]|-1}{18954}.
$$
The last upper bound tends to $1/18954$, about $0.00528$ percentage points, by Davenport–Heilbronn. Higher-degree polynomials give arbitrarily small error. In all 9,125 imaginary quadratic fields through absolute discriminant 30,000 this cubic polynomial recovered the **exact** count of 5,835 trivial groups, because no field in that range has 3-rank three. Here $r_3$ is the number of cyclic factors of the 3-Sylow. [Exact field computation](check-reciprocal-rank-nodes.gp) · [Mean 3-torsion, Theorem 1.2](https://arxiv.org/pdf/2107.12819)

## Interpolation at the reciprocal powers of a prime

Write $q=1/p$ and let $a\ge0$. To select the value $u=q^a$ from among $1,q,q^2,\ldots$, use any even $h\ge0$ and the polynomial
$$
 L_{a,h}(u)=\frac{u}{q^a}
 \prod_{\substack{0\le k\le a+h\\k\ne a}}\frac{u-q^k}{q^a-q^k}.
$$
It equals one at $q^a$ and zero at the other listed nodes. It also vanishes at zero. At each omitted node $u=q^n$, $n>a+h$, every sign is positive in the product as a whole, since exactly $h$ ratios are negative. Its largest omitted value occurs at $n=a+h+1$. Indeed the ratio of successive positive values is
$$
 q\frac{1-q^{n+1}}{1-q^{n-a-h}}\frac{1-q^{n-a}}{1-q^{n+1-a}}
 < \frac{q}{1-q} \le\frac12 .
$$
Put $d=h+1$. At that first omitted node its value is
$$
 q^{d(d+1)/2}\prod_{j=1}^a\frac{1-q^{d+j}}{1-q^j}
 \ \le\ \frac{1}{\prod_{j=1}^d(p^j-1)}=:\varepsilon_{p,h}.
$$
For the inequality, cancel the finite products to write the extra factor as $\prod_{j=1}^d(1-q^{a+j})/(1-q^j)$. For $a=0$ the exact peak is $q^{d(d+1)/2}$. Thus the polynomials are nonnegative and at most one on the entire discrete domain. For $p\ge3$, $h=2$ gives error at most $1/416$ for every target coordinate. At $p=3$, $a=0$ the sharper peak is $1/729$. [Lean proofs at the interpolation nodes](ReciprocalNodeWeights.lean) · [Exact peak and decay checks](check-reciprocal-rank-nodes.gp)

Let the target have exponent dividing $p^e$ and set $a_j=\log_p|G[p^j]|$ for $1\le j\le e+1$. For the trivial group use $e=0$. In a field $K$ put $u_j(K)=1/|\mathrm{Cl}(K)[p^j]|$. The finite-group profile theorem says that all the equalities $u_j=q^{a_j}$ hold exactly when the Sylow is $G$. The last coordinate checks that the profile has stopped. Form the product of the corresponding polynomials. It is one on the target group. On any other group a mismatched coordinate contributes at most $\varepsilon_{p,h}$ and all other factors are at most one. Averaging gives
$$
 0\le\mathbb E_X\!\prod_{j=1}^{e+1}L_{a_j,h}(u_j)
          -\Pr_X(\mathrm{Syl}_p\simeq G)\le\varepsilon_{p,h}.
$$
The bound is independent of both the rank and the order of $G$. The polynomial degree at level $j$ is $a_j+h+1$. For the trivial 3-target at $h=2$ it is $(27u^3-12u^2+u)/16$. Only fields with $r_3\ge3$ can contribute an error. Each such field has at least 26 nonzero elements killed by three. This proves the preceding sharper estimate. [Profile proof](TorsionProfiles.lean) · [Kernel-checked product inequality](ReciprocalNodeWeights.lean)

## What would settle the original statement

For all fixed lists $j_1,\ldots,j_k$, compute the fraction of fields in which a typical tuple of split primes has its $i$th ideal class a $p^{j_i}$-th power. Multiply by $2^k$ to account for splitting. By the pair-of-fields variance theorem this differs by $o(1)$ in probability over the choice of tuple from $\mathbb E_X\prod_i u_{j_i}$. The exact Cohen–Lenstra law is equivalent to these quantities converging in probability, for every fixed list, to
$$
 \sum_A \frac{\eta_\infty}{|\mathrm{Aut}(A)|}\prod_i |A[p^{j_i}]|^{-1},
 \qquad \eta_\infty=\prod_{b\ge1}(1-p^{-b}).
$$
The sum ranges over isomorphism types of finite abelian $p$-groups. Forward, the proposed masses sum to one by Hall's mass formula, and bounded functions on this countable set respect pointwise convergence of probability masses to a probability law. Backward, expand the explicit product polynomial as a finite combination of mixed monomials. Its limiting mean is the model mean under the hypotheses just stated. Apply the same interpolation bound to fields and to the model and let even $h\to\infty$. Since both approximations are one-sided with the same error, their difference from the respective target probabilities tends to zero. No arithmetic estimate of the predicted mixed moments is assumed in the interpolation calculation itself. [Bounded target-recognition theorem](BoundedProfiles.md) · [Typical prime tuple identity and quantitative variance](TypicalPrimeQuotients.md)

There is an explicit model baseline even for a single test. The predicted rank probability is $\eta_\infty p^{-r^2}/\eta_r^2$, where $\eta_r=\prod_{i=1}^r(1-p^{-i})$. Thus the predicted fraction of fields where a typical rational prime splits and has ideal class a $p$-th power is
$$
 \frac{\eta_\infty}{2}\sum_{r\ge0}\frac{p^{-r(r+1)}}{\eta_r^2}.
$$
It lies in $[0.3511744135,0.3511744136]$ for $p=3$, and $[0.4039680511,0.4039680512]$ for $p=5$. I bounded the Euler product after 30 terms using the geometric tail and the rank sum after $r=6$ using $\eta_r\ge1/2$. These are predictions for the fields. The finite interpolation identities and the prime variance estimate are unconditional. [Rank distribution of Fulman and Kaplan](https://arxiv.org/pdf/1803.03722) · [Rational computations](check-reciprocal-rank-nodes.gp)

## Why a fixed number of moments cannot prove the exact law

Even if every tested bounded moment equalled its predicted value exactly, a fixed maximum degree would leave ambiguity. Fix $k\ge1$ and put
$$ F(z)=\prod_{t=-1}^{k}(z-p^{-t})=\sum_{r=0}^{k+2}a_r z^r . $$
Place the signed weight $a_r$ at the elementary group $(C_p)^r$. At every level $j\ge1$ its reciprocal torsion size is $p^{-r}$. Consequently every mixed inverse moment of total degree $t\le k$ changes by $F(p^{-t})=0$. The same holds for the mean positive torsion size, since its change is $F(p)=0$. The $t=0$ identity preserves total mass. But the mass at the trivial group changes by $a_0\ne0$. The Cohen–Lenstra law gives each of the finitely many selected types positive mass. Adding a sufficiently small positive or negative multiple of these signed weights therefore gives two probability laws that share **the model values of every specified moment** and have different trivial-group masses.

There is also an explicit quantitative example with mean torsion exactly two. Normalize the positive and negative parts of the coefficients separately. Their normalizing constants are the same and equal half of $\prod_{t=-1}^k(1+p^{-t})$, since the coefficients alternate. Each normalized law has torsion mean $(1+p^{k+1})/(1+p^{-1})$, by evaluating the absolute-coefficient polynomial at $p$ and at 1. Mix each law with the same point mass on the trivial group to bring the mean down to two. Their trivial probabilities then differ by
$$
 \frac{p}{(p^{k+2}-1)\prod_{j=1}^k(1+p^j)}.
$$
For $p=3$ and $k=3$ the difference is $3/271040$. These two concrete laws share their inverse moments with one another. The small perturbations in the preceding paragraph additionally match the model values. PARI checked the former example by independent interpolation weights on the six ranks. [Exact moment and gap calculation](check-reciprocal-rank-nodes.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex. Hall, Cohen and Lenstra, and Fulman and Kaplan supply the model weights and rank law. The explicit interpolation bounds above apply independently of the choice of distribution on actual groups.
