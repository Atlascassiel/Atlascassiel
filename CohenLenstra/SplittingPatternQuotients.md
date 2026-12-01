# Can the absence of a cubic field detect the trivial 3-class group?

Yes, at each growing discriminant cutoff. Take a common list of about $\log_2 X$ primes. Prescribe half the splitting signs to be positive and the others negative. The probability that **no** cubic field of negative fundamental discriminant up to $X$ matches the prescription determines, up to an error tending to zero, the fraction of imaginary quadratic fields with class number indivisible by three. The argument uses the original class groups throughout. Computing the limiting probability from cubic fields independently remains open. [Exact Left to Solve statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

The argument below also recovers an arbitrary finite abelian $p$-group from a finite list of tests for the existence of unramified extensions. Four Lean lemmas check the partition calculation in this second result. The analytic argument about primes is a written proof. The field counts at the end give a separate finite check. [Lean source](SplittingPatternQuotients.lean)

## One arithmetic question at three

Let $\mathcal D_X$ be the negative fundamental discriminants of absolute value at most $X$, and $N=|\mathcal D_X|$. Each discriminant indexes one imaginary quadratic field. Choose $k$ so $B=2^k$ is comparable to $N$. Write $\lambda=N/B$ and assume $0<c\le\lambda\le C<\infty$. The choice $k=\lfloor\log_2 N\rfloor$ always works for large $X$. Sample $k$ primes independently and uniformly from $(X,2X]$. Each discriminant $D$ has a word of $k$ signs, one Legendre symbol $(D/q)$ per prime. There are $B$ possible words.

For a cubic field of discriminant $D$, the positive sign at $q$ allows either total splitting or an inert prime. The negative sign means one degree-one and one degree-two factor. These are the signs of the Frobenius permutations of its three embeddings. For example, $x^3-x-1$ has discriminant $-23$. It has one root modulo 5 and no roots modulo 13. Its signs there are minus and plus. Those signs also equal $(-23/5)$ and $(-23/13)$.

Fix one word with $\lfloor k/2\rfloor$ plus signs. Let $v_X$ be the probability over the prime list that no cubic field with discriminant in $\mathcal D_X$ matches this word. Let $P_{0,X}$ be the fraction of $D$ with class number indivisible by three. Then

$$
v_X=\exp[-\lambda(1-P_{0,X})]+o(1).
$$

Thus the trivial-group case at three in the exact conjecture is equivalent to

$$
v_X-\exp[-\lambda(1-\gamma_3)]\longrightarrow0,
\qquad \gamma_3=\prod_{j\ge1}(1-3^{-j}).
$$

Equivalently, the target at three and the trivial group holds exactly when $v_X^{B/N}\to\exp(\gamma_3-1)\approx0.6441176250$ along the full sequence of cutoffs. The conjectured fraction of quadratic fields with class number indivisible by three is approximately $0.5601260779$. Testing the criterion along a single subsequence only gives the corresponding subsequential conclusion. [Cohen and Lenstra](https://doi.org/10.1007/BFb0099440)

## The expected number of matching cubic fields

One arithmetic quantity in this same critical-size test can be evaluated independently. For a fixed word $b$ containing either $\lfloor k/2\rfloor$ or $\lceil k/2\rceil$ plus signs, let $Z_b$ be the number of matching cubic fields. For probes in $(X,2X]$, with or without replacement,

$$
\mathbb E Z_b=\frac{\lambda}{2}-\frac{\lambda a}{2}X^{-1/6}
+O_\epsilon(X^{-1/3+\epsilon}).
$$

Here $a>0$ is the secondary constant in the mean size of quadratic 3-torsion, normalized by $N$. Thus for all sufficiently large $X$ the expected count for **each** balanced word falls strictly below $\lambda/2$. The correction has the same coefficient as the global count. The calculation below also gives a one-sided finite inequality for the average of two complementary words when the sampling allows replacement. [Constant and normalization](SecondaryRankDeficit.md#what-the-known-arithmetic-mean-implies) · [Bhargava, Taniguchi and Thorne, Theorem 1.2 and equation (3)](https://arxiv.org/pdf/2107.12819)

Let $m_D$ count cubic fields of discriminant $D$, $M=\sum_Dm_D$, $t=\lfloor k/2\rfloor$, and $\beta_D$ be the mean of $(D/q)$ over the $Q$ primes in $(X,2X]$. Thus the single-prime split probability is $(1+\beta_D)/2$. For independent probes the exact match probability equals $B^{-1}(1-\beta_D^2)^t$ when $k$ is even. For odd $k$ multiply this by $1+\beta_D$ or $1-\beta_D$ according to the extra sign. Averaging the two complementary words cancels this last term. Denote the averaged expected count by $\overline E$. Bernoulli's inequality gives

$$
0\le M/B-\overline E
=B^{-1}\sum_D m_D\bigl[1-(1-\beta_D^2)^t\bigr]
\le (t/B)\sum_Dm_D\beta_D^2 .
$$

Heath-Brown's quadratic large sieve gives $\sum_D\beta_D^2\ll_\epsilon X^\epsilon$. Indeed, write the signed squarefree radicand as $-2^j e$ with $j=0,1$ and $e$ odd and squarefree. Split $e$ by its residue modulo four. Quadratic reciprocity expresses $(D/q)$ as $(q/e)$ times a sign depending only on $q$ in each resulting family. Apply the sieve with coefficients of absolute value one at the $Q$ probe primes and zero elsewhere. Before division by $Q^2$ the bound is $O_\epsilon(X^{1+\epsilon}Q)$. Use $Q\asymp X/\log X$ and absorb logarithms. The pointwise 3-torsion bound of Ellenberg and Venkatesh gives $\max_D m_D\ll_\epsilon X^{1/3+\epsilon}$. The paired mean therefore differs from $M/B$ by $O_\epsilon(X^{-2/3+\epsilon})$. [Heath-Brown's quadratic large sieve, Theorem 1](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/72/3/108575/a-mean-value-estimate-for-real-character-sums) · [Pointwise bound, equation (1.2)](https://arxiv.org/pdf/1409.3177)

For an odd-length word, the remaining difference from the paired mean is at most $B^{-1}\sum_Dm_D|\beta_D|$. Heath-Brown and Pierce's second-moment bound gives $\sum_Dm_D^2\ll_\epsilon X^{23/18+\epsilon}$. Their radicand cutoff includes every discriminant in this sample. Cauchy–Schwarz and the large sieve now give $O_\epsilon(X^{-13/36+\epsilon})$ for the difference. Both errors are smaller than the $O_\epsilon(X^{-1/3+\epsilon})$ remainder in the normalized fundamental-discriminant cubic count. Since $M/B=\lambda(1-aX^{-1/6})/2+O_\epsilon(X^{-1/3+\epsilon})$, the displayed asymptotic follows. [Heath-Brown and Pierce, Corollary 1.4](https://arxiv.org/pdf/1409.3177)

The paired estimate also admits the bound $O_\epsilon(X^{\kappa-1+\epsilon})$. Substitute Chan and Koymans's pointwise exponent $\kappa\approx0.3193$ into the same weighted sum. [Ellenberg and Venkatesh, Proposition 2](https://doi.org/10.1093/imrn/rnm002) · [Chan and Koymans, Theorem 1.1](https://arxiv.org/abs/2505.00611)

For sampling without replacement, condition on the absence of a repeated prime. The unconditioned word probability for one field is at most $2/B$. A repetition between two positions with opposite required signs contributes zero. With identical required signs the joint probability of the repetition and a word match is $1/Q$ times the probability for a word with one occurrence of that sign deleted. The latter is at most $8/B$ since at least $t-1$ plus-minus pairs remain. The union bound over positions and the conditioning denominator show that the difference for one field is $O(k^2/(QB))$. Summing over the $M=O(X)$ cubic fields changes the expected count by $O_\epsilon(X^{-1+\epsilon})$. [Three Lean lemmas for the complementary-word identity and weighted inequality](BalancedCubicMeans.lean)

The zero-match probability still requires information about repeated cubic discriminants. As a check on an attempted inference, two earlier synthetic assignments preserve the true cubic sums in every fixed progression through the secondary term and have mean one for each of $C_3,C_3^2,C_9$ as surjection targets. Their trivial-group fractions are $9/16$ and $27/52$. The splitting-pattern formula therefore gives different normalized zero-match limits, approximately $0.6456485264$ and $0.6183075876$. These assignments test what follows from those statistics alone. The arithmetic question concerns genuine class groups. [Construction and exact inputs](ProgressionRearrangements.md)

## Why the splitting patterns work

For deterministic weights $0\le w_D\le1$, let $\sigma(D)$ be the sign word and form

$$
V_X(w)=\frac1B\sum_b\prod_{\sigma(D)=b}(1-w_D).
$$

The product of an empty set of factors is one. For an indicator weight this is the fraction of words containing no marked discriminant.

**Claim.** As $X$ tends to infinity, $V_X(w)-\exp(-\sum_D w_D/B)$ tends to zero in mean square over the prime list. The bound is uniform in the deterministic weights for fixed $c,C$. For a single prescribed balanced word, its expected product has the same approximation. Sampling distinct primes gives both results as well.

**1. Remove the quadratic characters with large bias.** Write $-d$ for the unique signed squarefree representative of $D$, with $1\le d\le X$. There are $N\asymp X$ such representatives, all distinct. Fix an integer $L\ge2$, the largest order of inclusion–exclusion that will be used. For a nonidentity signed squareclass $t$ of absolute squarefree representative at most $X^L$, write $m_X(t)$ for the mean of $(t/q)$ over the sample interval. Call $t$ exceptional at this cutoff if $|m_X(t)|>(\log X)^{-2}$.

For any fixed $\eta>0$, every such exception belongs, for all sufficiently large $X$, to a fixed set with $O_\eta(U^\eta)$ representatives of absolute value at most $U$ for $U\ge2$. Apply Lemke Oliver and Smith's Theorem 1.9 with degree two and its parameter sufficiently small relative to $\eta$. Outside its fixed exceptional set, Proposition 1.10 at $X$ and $2X$ gives error $O(\exp(-c_\eta\sqrt{\log X}))$ in the interval mean. The discriminants here are bounded by $4X^L$, so the theorem's lower threshold, a fixed power of $\log(4X^L)$, is satisfied. The possible ramified primes of a single squareclass in the interval contribute $O_L(1)$ terms. For any fixed nonidentity squareclass the effective prime number theorem in its fixed modulus gives $m_X(t)=o((\log X)^{-2})$. Thus the least absolute value of a cutoff exception tends to infinity, with the minimum interpreted as infinity for an empty set. [Lemke Oliver and Smith, Theorem 1.9, Proposition 1.10 and §6.1](https://arxiv.org/html/2405.08383v1#S1.SS2)

Delete any field whose own signed squareclass is exceptional at this cutoff. Delete both fields of every distinct pair whose product squareclass is exceptional. The first operation deletes $O_\eta(X^\eta)$ fields. For a fixed positive squarefree product class $t>1$, write $d=gu$, $e=gv$ with $uv=t$ and $g=\gcd(d,e)$. There are at most $X\tau(t)/\sqrt t$ ordered pairs, since $\max(u,v)\ge\sqrt t$. For $\eta<1/4$, the sum of $\tau(t)/\sqrt t$ over the fixed exceptional set converges by the divisor bound and a dyadic sum. Only its tail contributes at large $X$. The total number deleted is $o(X)$.

Restoring the deleted fields changes the empirical average over words by at most their count divided by $B$. For a fixed balanced word a deleted field with single-prime plus probability $u$ matches with probability $u^{\lfloor k/2\rfloor}(1-u)^{\lceil k/2\rceil}\le2/B$. Thus restoring fields changes that word's expected product by $o(1)$ as well. These bounds apply even if several cubic fields share the same quadratic discriminant.

**2. Control relations among the remaining signs.** Fix $\ell\le L$ distinct retained fields with one prescribed word per field. Their signed squareclasses span a vector space $T$ over $\mathbb F_2$, of dimension $r$. Let $W$ be the span of all cutoff exceptions in $T$. Put $h=\dim W$ and $d_0=r-h$. At one probe prime the desired signs have probability zero if inconsistent with a relation in $T$. For consistent signs character orthogonality gives

$$
2^{-r}\sum_{t\in T}\epsilon_t m_X(t),
\qquad \epsilon_t\in\{-1,1\},\quad \epsilon_1=m_X(1)=1.
$$

Every prime in the probe interval is coprime to every retained field, so each observed sign really is in $\{-1,1\}$. If $r=\ell$ and $h=0$, the probability of all the specified words is $B^{-\ell}(1+O_L(k/(\log X)^2))$. The estimate is uniform in the words and the fields.

Here are details for the remaining tuples. They are necessary at $k\asymp\log X$, where a small number of dependent signs can change a rare-event probability substantially.

* Choose a basis of $W$ from cutoff exceptions, in $O_L(X^{C_L\eta})$ ways for some fixed $C_L$. Choose $d_0$ of the fields forming a basis modulo $W$, in $O_L(X^{d_0})$ ways. Once these are chosen, every other signed squareclass in the tuple has at most $2^r$ choices.
* If $W$ contains a nonidentity class with bias at most $(\log X)^{-2}$, then $h\ge1$. The sum of the absolute means in $W$ is at most $2^h-1+O_L((\log X)^{-2})$. Outside $W$ all the means are small. The per-prime probability is at most $2^{-d_0}(1-2^{-h-1})$ for large $X$. Raising this bound to the $k$th power saves $X^{-\delta_L}$ beyond $B^{-d_0}$ for some $\delta_L>0$. Choose $\eta$ so $C_L\eta<\delta_L/2$. These tuples contribute $o(1)$ in total.
* Suppose every nonidentity element of $W$ is a cutoff exception, including the case $W=0$. Our deletions make the images of the retained fields modulo $W$ nonzero and distinct. When $\ell>d_0$, an extra field is a sum of at least two basis images modulo $W$. Some $t\ge3$ among the resulting $d_0+1$ fields have product equal to a fixed class in $W$. For fixed $W$ there are $O_L(1)$ choices for this relation and its right-hand side. In absolute representatives the product equals $a m^2$ for a fixed squarefree $a\ge1$. For each $m\le X^{t/2}/\sqrt a$ the divisor bound gives $O_{L,\epsilon}(X^\epsilon)$ ordered factorizations. Choosing the other $d_0+1-t$ fields freely gives $O_{L,\epsilon}(X^{d_0+1-t/2+\epsilon})$ choices. The remaining entries then have boundedly many choices. The per-tuple probability is at most $B^{-d_0}(1+O_L(k/(\log X)^2))$. Taking $C_L\eta+\epsilon<1/2$ shows that these tuples also contribute $o(1)$. If $\ell=d_0$, then $r=\ell$ and $h=0$, the case already counted.

In each remaining case the unweighted number of tuples is also $o(X^\ell)$. This follows from the same counts, with $d_0\le\ell-1$ and $C_L\eta<1/2$. Hence in any fixed ordered sum with per-field weights in $[0,1]$, the generic tuples give the product of the corresponding total weights divided by $B$ in each slot, up to $o(1)$. Repeated entries in the unrestricted product account for $O_L(X^{\ell-1})$ tuples before normalization.

**3. Pass from finitely many signs to empty words.** Expand the product for one word by inclusion–exclusion through order $L$. On the retained fields its $j$th elementary sum differs by $o(1)$ from $(\sum w_D/B)^j/j!$. Bonferroni's inequalities apply also to weights in $[0,1]$, for example by independently retaining each matched field with probability $w_D$. For two distinct words with weights $w,v$ the factors take the form $1-w_D1_{\sigma(D)=b}-v_D1_{\sigma(D)=b'}$. The same calculation gives the terms of $\exp[-(\sum w_D+\sum v_D)/B]$. The truncated exponential errors tend uniformly to zero as $L$ increases because the parameter is at most $2C$. Take $X\to\infty$ first. The removals may depend on $L$.

Average these one-word and two-word bounds on the retained fields. The diagonal pair of identical words contributes at most $1/B$. Restore the removed fields using step 1. This proves the mean-square assertion and the balanced-word assertion. Independent sampling repeats a prime with probability at most $\binom{k}{2}/(\pi(2X)-\pi(X))=o(1)$. Conditioning the experiment on having no repeat gives the version with distinct primes.

### Using smaller probe primes

The same statements hold for probes in $(Y,2Y]$ whenever $\sqrt{\log Y}/\log\log X\to\infty$. A field whose discriminant is divisible by any probe does not match a word. The scale $B$ still uses the full set of fields. This permits $Y=\sqrt X$ and even $Y=\exp((\log\log X)^{2+\delta})$ for any fixed $\delta>0$.

Here are the changes in the proof. Use interval means over $(Y,2Y]$ and the same bias threshold $(\log X)^{-2}$. The condition on $Y$ puts it beyond every fixed power of $\log X$ and makes the Chebotarev error $\exp(-c_\eta\sqrt{\log Y})$ smaller than the threshold. The same holds for the fixed-character error. For a tuple of at most $L$ fields, its product of absolute representatives is at most $X^L$. At most $L\log X/\log Y$ probe primes divide it. Their fraction of the interval's primes is $O_L(\log X/Y)=o((\log X)^{-2})$. Away from them the exact character expansion is valid. Omitting them incurs at most that error in the one-prime probability, including in the dependent-tuple estimate, since $r\le L$ is fixed. For one balanced word, a removed field still matches with probability at most $2/B$ because its single-prime plus and minus probabilities sum to at most one. Finally $k^2/(\pi(2Y)-\pi(Y))=o(1)$. The preceding inclusion–exclusion proof now applies. For each particular prime list, the number of fields lost to ramification is also bounded by $kX/Y=o(N)$.

## What else can be read from the cubic fields?

Write $r_D=\dim_{\mathbb F_3}\mathrm{Cl}(D)/3\mathrm{Cl}(D)$ and let $P_{r,X}$ be its actual frequencies. Hasse's correspondence gives $m_D=(3^{r_D}-1)/2$ cubic fields of discriminant $D$. All these fields have the same signs at every probe. Let $Z_b$ count cubic fields in word $b$, keeping every field even if several share a discriminant. For $0\le z\le1$, apply the claim to $w_D=1-z^{m_D}$, using $0^0=1$. It gives

$$
\frac1B\sum_b z^{Z_b}
-\exp\!\left(\lambda\sum_{r\ge0}P_{r,X}\bigl(z^{(3^r-1)/2}-1\bigr)\right)
\ \longrightarrow\ 0
$$

in mean square. This is the generating function of a sum of independent Poisson counts, with a jump of size $(3^r-1)/2$ at rate $\lambda P_{r,X}$ for each $r\ge1$. The ordinary field counts determine all of the rank frequencies from these coefficients. If $H_j$ is the fraction of words with exactly $j$ cubic fields, $1+\log H_0/\lambda=P_{0,X}+o_{\Pr}(1)$. The logarithm can be assigned any finite value when $H_0=0$, an event with probability tending to zero. [Hasse correspondence in Bhargava and Varma](https://arxiv.org/abs/1401.5875)

More precisely, the empirical and the indicated compound Poisson distributions approach each other in total variation, in probability. Both have first moment $\sum_Dm_D/B=O(1)$ by Davenport–Heilbronn, hence both have uniformly small tails beyond a sufficiently large integer. Any contradicting subsequence admits a further subsequence with a limit for the model and almost sure convergence of the generating-function differences on a countable dense subset of $(0,1)$. Tightness and uniqueness of generating functions then force the same point masses, giving the assertion. The coefficient of $z^{(3^r-1)/2}$ in the logarithm gives $\lambda P_{r,X}$ up to $o_{\Pr}(1)$ for each fixed $r\ge1$. This coefficient is a continuous function of finitely many probabilities wherever the constant term is bounded away from zero. [Davenport–Heilbronn mean and modern estimates](https://arxiv.org/abs/2107.12819)

Because the first possible positive jumps are $1,4,13$, the following two relations require no conjectural class-group frequencies at all:

$$
2H_0H_2-H_1^2\ \longrightarrow\ 0,\qquad
6H_0^2H_3-H_1^3\ \longrightarrow\ 0
$$

in probability. For comparison, marking **all quadratic fields** gives an unconditional empty fraction $e^{-\lambda}+o_{\Pr}(1)$. In the cubic experiment the Davenport–Heilbronn mean gives $\sum_Dm_D/N\to1/2$. It gives the bound $v_X\ge e^{-\lambda/2}-o(1)$ because $1_{m_D>0}\le m_D$. The precise limit depends on how often several cubic fields share a discriminant.

## Recovering the full group at any odd prime

Fix $p$ and write $A_D$ for the $p$-Sylow class group of the quadratic field. For a finite abelian $p$-group $H$, mark $D$ if an unramified abelian extension of this quadratic field with Galois group $H$ exists. By class field theory this is equivalent to the existence of a surjection $A_D\twoheadrightarrow H$. Let $V_H$ be the fraction of words containing no such extension and $T_X(H)$ the fraction of quadratic fields admitting one. Then

$$
-\lambda^{-1}\log V_H=T_X(H)+o_{\Pr}(1).
$$

One may instead use the probability, over primes, that one prescribed balanced word contains no such extension. The corresponding error is deterministic $o(1)$. For the trivial target every base field qualifies.

Represent a group by its decreasing sequence of cyclic-factor exponents $g=(g_0,g_1,\ldots)$, padded with zeros. A group with sequence $a$ has a quotient of type $g$ exactly when $a_i\ge g_i$ for all $i$. In one direction use the coordinate quotient maps. In the other, a surjection must induce surjections on $p^{j-1}A/p^jA$ for every $j\ge1$. Their dimensions count rows of length at least $j$ and force the indicated coordinate inequalities.

Put $C(g)=\{0\}\cup\{i\ge1:g_{i-1}>g_i\}$. Each $S\subseteq C(g)$ raises the chosen entries by one to another partition $g+1_S$. If $a\ge g$ is different from $g$, at least one corner has $a_i>g_i$. Indeed, the first row of any constant block already dominates every later row of $a$ in that block. The eligible subsets form a nonempty set's powerset in this case, so their alternating sum vanishes. Therefore

$$
1_{a=g}=\sum_{S\subseteq C(g)}(-1)^{|S|}1_{a\ge g+1_S},\qquad
\Pr_X(A_D\simeq G)
=-\lambda^{-1}\sum_{S\subseteq C(g)}(-1)^{|S|}\log V_{g+1_S}
+o_{\Pr}(1).
$$

This is inclusion–exclusion on the partition order, also called Young's lattice. The finite expansion in quotient-existence indicators is unique when it is required to work for every source group. In a vanishing finite linear combination, evaluation at a minimal target with nonzero coefficient gives that coefficient alone. Four Lean lemmas prove that raising corners preserves the order of the rows, characterize the allowed raises, show that equal corner values force equal partitions, and verify the exact alternating sum. The written group classification and prime estimates are separate inputs. [Stanley's description of Young's lattice](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf) · [Four Lean lemmas](SplittingPatternQuotients.lean)

For example, for $G=C_3$ the four tests ask whether the discriminant admits an unramified extension of type $C_3,C_9,C_3^2,C_9\times C_3$. The intersection of the middle two tests is exactly the last one. The estimate for the fraction of fields of exact type $C_3$ is

$$
\lambda^{-1}\log\frac{V_{C_9}V_{C_3^2}}{V_{C_3}V_{C_9\times C_3}}.
$$

Let $T_{\rm CL}(H)$ be the sum of the normalized Cohen–Lenstra weights over groups admitting quotient $H$. The original conjecture for all groups at $p$ is equivalent to the balanced-word void estimate $v_X(H)=\exp[-\lambda T_{\rm CL}(H)]+o(1)$ for every fixed $H$. For sufficiency apply the finite inversion. For necessity the predicted group masses sum to one. Pointwise convergence to these masses implies convergence for every set of group types by first restricting to a finite set carrying arbitrarily high model mass. This also proves the claimed tail convergence. Establishing the indicated void estimates independently is the remaining arithmetic problem. [Original group weights](https://doi.org/10.1007/BFb0099440)

## Numerical check

PARI/GP enumerated complex cubic fields and kept those with fundamental discriminant. For each cubic it computed the Frobenius sign by polynomial factorization at the first 13 primes above 40,000, with a prime-ideal fallback at a polynomial-index divisor. It separately computed quadratic class numbers by binary quadratic forms and certified the full quadratic class groups whenever the class number was divisible by three. The Python check compared both routes at every discriminant and every prime. It then sampled 96 reproducible prime lists for each cutoff. [PARI census](check-splitting-patterns.gp) · [Python checks and random seed](check-splitting-patterns.py)

| Absolute discriminant cutoff | Quadratic fields | Cubic fields | Exact fraction with trivial 3-part | Mean estimate from empty words | Mean absolute error |
|---|---:|---:|---:|---:|---:|
| 10,000 | 3,043 | 1,062 | 2,002/3,043 = 0.6579034 | 0.6611008 | 0.0080623 |
| 40,000 | 12,160 | 4,637 | 407/640 = 0.6359375 | 0.6378137 | 0.0046610 |

At 40,000 the exact $C_3$ fraction was $377/1520=0.2480263$. The four-test estimate averaged $0.2462407$ with mean absolute error $0.0042753$. There were 8,192 words per list. For $j=0,1,2,3,4$, the mean observed fractions were respectively $0.5842628$, $0.3072942$, $0.0825539$, $0.0149765$, $0.0070546$. The compound Poisson prediction using the **actual finite-cutoff rank frequencies** gave $0.5825121$, $0.3098151$, $0.0823892$, $0.0146065$, $0.0069197$. Among the 1,716 balanced words per list, the mean empty fraction was $0.5822103$. The complete all-quadratic control gave $0.2327194$ against $e^{-\lambda}=0.2266439$. The finite computations place no bound on the error as $X\to\infty$.

I also tested 96 lists of 13 distinct smaller primes in $(200,400]$ at $X=40{,}000$. An average of 555.677 of the 12,160 quadratic fields per list had a ramified probe and matched no word. The mean trivial-group estimate rose to $0.6506696$ and its mean absolute error to $0.0147321$. This measures the larger finite-cutoff error for the smaller probes.

For the expected count I also summed the exact rational match probabilities over **every** probe prime. At $X=40{,}000$ there are 3,634 primes in $(40{,}000,80{,}000]$. A fixed 13-sign word with six plus signs had expected cubic count $0.5662595532$ with independent sampling. Its complement gave $0.5642960638$. The paired mean was $0.5652778085$, compared with $M/B=4637/8192=0.5660400391$. Its exact loss rounded to $0.0007622306$, below the finite upper bound $0.0007634681$. Sampling distinct primes gave expectations $0.5671978238$ and $0.5652245930$. The Python code uses integer powers for independent draws and falling factorials for distinct draws. It also checks 84 small cases by explicitly enumerating the prime labels. Three additional Lean lemmas verified the averaging identity and both sides of the weighted finite loss bound with the same three foundational axioms. [Lean inequalities](BalancedCubicMeans.lean) · [Exact computation](check-splitting-patterns.py)

The check covered 60,281 independently computed cubic splitting signs, 4,170 exact partition-indicator cases against a surjection-count formula, and 40 exact character expansions, including dependent squareclasses. An independent integer sieve checked the complete list of negative fundamental discriminants. To reproduce the tables with Python, run `python check-splitting-patterns.py splitting-pattern-census.txt` in this directory. The saved data have one line per cubic or quadratic field, plus the prime list and final counts. To regenerate the data with PARI/GP, run `gp -q check-splitting-patterns.gp > field-census.txt` with UTF-8 output. The Lean file compiled with the project's Lean 4.33.1 and Mathlib. Each of the four partition lemmas used only `propext`, `Classical.choice` and `Quot.sound`. [Complete field census](splitting-pattern-census.txt)

Syxtek (GitHub **Atlascassiel**), with Codex. Cohen and Lenstra formulated the target. Hasse supplied the cubic correspondence. Davenport and Heilbronn proved the first-moment theorem. Lemke Oliver and Smith supplied the exceptional-field estimates. The PARI group and Mathlib contributors provided the computational tools. On Left to Solve, @perturbedmuffin's Activity note 825176 emphasized the missing information beyond the first 3-torsion moment. [Problem Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
