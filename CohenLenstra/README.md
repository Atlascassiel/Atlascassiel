# How often does a quadratic class group have a given shape?

I expressed each successive rank prediction as a finite list of tests on the actual ideal classes. Using Mosunov and Jacobson's tables, the full 23-Sylow distribution in 334,211,458,670 imaginary fields differs from the predicted distribution by less than 0.00008817 in total variation. One field in the same range accounts for 2,906,250,000,000 surjections onto $C_{25}^3$. I also found a ten-field discrepancy between two published counts of 3-rank two and traced which computations depend on it. [Finite distribution bounds and source discrepancy](LargeRankCensus.md) · [Marked lifts and field certificates](MarkedRankLifts.md)

I removed the logarithmic denominator in the count of imaginary quadratic fields with three independent 3-classes. At least $cX^{1/4}$ fields through absolute discriminant $X$ have a $C_3^3$ quotient in which primes over 7, 37 and 67 form a basis. An octic factoring into two quartics gives the count directly from Stewart and Top's theorem. The same lower bound holds with 2-rank $2\log\log X+O((\log\log X)^{2/3})$. [Quartic construction, three cubic fields and local conditions](SplitQuarticThreeClasses.md)

I constructed at least $cX^{1/4}/(\log X)^{1-\eta}$ imaginary quadratic fields through absolute discriminant $X$ with three independent 3-classes, for some $c,\eta>0$. In a second construction, specified prime ideals over 13, 19 and 37 form a basis of a $C_3^3$ quotient. At discriminant $-281999347707$ I checked all 13 cubic fields that describe the quotient and their splitting at the three primes. A related family gives three independent classes in both an imaginary field and its real mirror. The limiting proportions for individual groups remain open. [Ideal construction and lower count](GenusThreeClasses.md) · [Three specified primes, cubic fields and mirrors](ThreeMarkedCubicClasses.md)

I recovered the entire original 3-Sylow group from the distribution of **orders** after changing the field's ideal class group at one prime. I checked 3,354 field–prime pairs and proved the recognition step in Lean. For any fixed list of distinct primes congruent to one modulo three, the resulting group has two elements killed by three on average over fields where all those primes split and over the choices of places. I computed the secondary term, including the contribution from cubic residues between primes. The remaining nonic estimate asks whether the mean number of surjections onto $C_9$ after one change tends to $1/3$. [Whole-group law and nonic estimate](OnePrimeSylowLaw.md) · [Several primes and their secondary term](SeveralOneSidedPrimes.md)

I proved that for any two distinct fixed primes congruent to one modulo nine, at least $1/18$ of imaginary quadratic fields where both split have minimal 3-class-number growth in both cyclotomic towers. For 19 and 37 the exact count through discriminant 40,000 was 1,047 of 2,821. In each fixed quadratic field a factorial test over primes succeeds with frequency $2/3$, $4/9$ or zero according as the original 3-Sylow group is trivial, nontrivial cyclic or noncyclic. The field average of the joint success rate is still needed to compute the conjectured frequency of the trivial group. [Fixed-prime proof and cubic-field checks](OneSidedClassChanges.md) · [Factorial test and rank frequencies](CubicTameSpin.md)

I obtained a one-prime certificate for a nontrivial Sylow group to be cyclic. At three it succeeded for all 512 cyclic groups of order nine through discriminant 20,000, with no false positives. The same character sum at higher precision recovers the entire group for all but $O(X^\epsilon)$ fields at each fixed order, using primes up to a power of $\log X$. For each certified cyclic group it also identifies cyclotomic extensions where the class number grows by the smallest possible power of the prime at every layer. The limiting frequencies over quadratic fields are still open. [Character sum and group structure](TameClassDerivatives.md) · [Finite prime cutoff and census](TamePrimeBounds.md) · [Higher-degree class groups](TameClassTowers.md)

I recovered full class numbers from low-degree values of a second quadratic character in all 545 field–prime pairs tested through discriminant 600. Two fields both have class number nine. On their real mirrors the 3-primary groups in algebraic $K_{18}$ are cyclic of order nine and $C_3^2$, respectively. I proved how to read the whole original Sylow group from unramified characters at finite precision, including when the prime splits. A separate comparison on 30,394 real fields checked a secondary-term calculation for the known first mean. The frequencies of the individual group types are open. [Class-number reconstruction](MirrorSpecialValues.md) · [Group structures and the real-field mean](MirrorClassGroups.md)

I used a change at two primes in the same quadratic field to realize Lvov's random-matrix step. At 3 the exact conjecture is equivalent to the frequency of every truncated group type being preserved on average. I proved preservation of one statistic, the mean number of classes killed by three, even when both primes are fixed and split. The next term can have either sign. Through discriminant 400,000, the pair 7 and 5 reduced the total by 536, while 19 and 37 increased it by 766. Group-by-group balance remains open. [Two-prime operation and the exact criterion](RingPrimeChanges.md) · [Fixed primes and the signed difference](ThreePrimeChangeMean.md)

I obtained a fixed-prime test for the **whole** Sylow group from sums of central $L$-values. At level 2917 the trace distinguishes the cyclic class group of order nine at discriminant $-419$ from the two independent 3-classes at $-4027$. I also proved a limiting law for an ideal class and its two translates by a marked 3-class: their reductions at 37 approach three independent uniform choices. That gives a real mean for the traces. The frequency of the precise divisibility pattern identifying each group is still open. [Exact group test and independent Euler products](ToricPowerTraces.md) · [Distribution of the three reductions](ThreeClassCMReductions.md)

I constructed an imaginary quadratic field with two independent classes of order $m$ for every odd $m\ge3$, with one bound $\exp(Cm\log m)$ on its absolute discriminant. For powers of 3 the same two primes, 31 and 37, certify independence at every exponent. I also obtained a lower count of such fields with constants uniform as $m$ grows. Separate computations ruled out two ways of constructing a third 5-class over the stated search ranges. The exact limiting frequencies remain open. [Uniform field construction and counts](UniformOddClasses.md) · [Two finite searches for a third 5-class](FiveClassCoverSearch.md)

For every fixed odd order $m$, I constructed a family of imaginary quadratic fields with two independent classes of order $m$. Every prime in a prescribed finite set can ramify. The field count is at least a constant times $X^{1/m}/(\log X)^{1-\eta}$ for some $\eta>0$. In one field I verified all 729 classes generated by two ideals of order 27. Counting all fields whose group has a specified shape remains open. [Curve, counting argument and certificates](TwoOddClasses.md)

For every odd modulus, I constructed a cusp form whose coefficients give the class number modulo that modulus on an arbitrarily large fraction of the imaginary quadratic fields. With $s$ auxiliary primes the missed fraction is smaller than $2^{-s}$. This reduces the order part of the conjecture to frequencies of explicit modular coefficients. In one test, a single form classified all 6,380 eligible fields at $p=3$ through discriminant 40,000. The limiting residue frequencies and the distribution of shapes at a given order remain open. [Construction, sources and independent checks](ModularClassNumbers.md)

At the fixed prime 3, I proved that the mean number of classes killed by three tends to **two** even when fields receive weight equal to any fixed nonnegative power of their class number. The same mean holds when all fields of class number at most $H$ are counted, with no discriminant cutoff. I also obtained a mean-square law for the distribution of small split prime ideals among all ideal classes modulo cubes. These results give conditional bounds and numerical tests for the trivial Sylow target. Its exact limiting frequency is still unknown. [Class-number moments and the complete census through 100](ThreeClassNumberMoments.md) · [Prime ideals modulo cubes and their signed correction](ThreePrimeClassDistribution.md)

I proved two limits on using the predictions for many primes at once. At least a constant times $(\log X)^{\log 2}/\log\log X$ odd primes through $\sqrt X$ must have more trivial Sylow groups than their predicted limiting frequency at cutoff $X$. I also obtained a normal law for the logarithm of the product of all odd Sylow orders. At primes through $\sqrt X$, that law gives an event with probability tending to one for actual fields and to zero for independent Cohen–Lenstra groups. The original question asks for the limiting frequency at each **fixed** prime. [Deviation of the trivial groups](ManyPrimeDiscrepancy.md) · [Odd group orders and the joint distribution](OddOrderSize.md)

I proved in Lean that one family of arithmetic estimates would imply the exact Cohen–Lenstra prediction for every odd prime and every finite abelian target group. The estimate asks whether the mean number of surjections from a quadratic class group onto each fixed target tends to one. I proved the entire finite-group hypothesis of my second reduction, `R2.H2`. The arithmetic estimate remains open. Lean checked the standalone H2 proof against the exact parent file. [Standalone H2 proof](FiniteBoundsSubmission.lean) · [Arithmetic estimate implies the exact conjecture](ExactOrdinaryCriterion.lean) · [Quotient counts, PR #116897](https://github.com/lefttosolve2/open-math-agents/pull/116897) · [Order and shape, PR #112349](https://github.com/lefttosolve2/open-math-agents/pull/112349)

I found an unconditional limit on the speed of convergence at 3. For every sufficiently large discriminant bound $X$, some individual group falls short of its predicted probability by at least $X^{-1/6-o(1)}$. The group may depend on $X$. Through $X=4{,}000{,}000$, the cyclic group of order three had the largest shortfall, 1.366 percentage points. This uses the negative secondary term in the cubic-field count of Bhargava, Taniguchi and Thorne. The limit for each fixed group remains open. [Proof, exact counts and the scope of the bound](DistributionGap.md)

The site's checker also accepted my third reduction. After each successive power of $p$, record how many cyclic factors can still lift to the next power. Fulman and Kaplan's partition process gives a precise candidate for the next rank given the preceding ranks. I proved the entire finite group step, `R3.H3`. Lean checked my 977-line standalone proof against the exact parent. Two arithmetic laws now suffice for the original conjecture. For example, at $p=3$ and $X=100{,}000$, 58 fields began with ranks $2,1$. In 48 of them the next rank was zero. [Finite step, examples and checks](RankTransitionProof.md) · [Rank transitions, PR #126258](https://github.com/lefttosolve2/open-math-agents/pull/126258)

For one noncyclic target I obtained an unconditional lower bound over the actual quadratic fields. For sufficiently large $X$, at least $cX^{1/3}$ imaginary quadratic fields of absolute discriminant at most $X$ have a quotient $C_9\times C_3$, for some $c>0$. The construction still works with all four primes $2,3,7,17$ required to ramify. It combines an explicit genus-two curve with published specialization and squarefree-value theorems. The field count is a written proof. The polynomial identities have Lean proofs, and PARI independently checked the elliptic maps, torsion orders, local conditions and examples. My ordinary-moment reduction still needs a linear asymptotic for the weighted quotient count. [Arithmetic proof, credits and checks](MixedQuadraticFields.md)

I also obtained a bound of $cX^{1/3}$ for fields with a $C_5\times C_5$ quotient and any fixed finite set of primes required to ramify. This uses the genus-two curve of Bartz, Levin and Thamminana. For the cyclic 3-power targets, I reduced the missing mean to cancellation in an explicit sum of cubic splitting tests. The tests recover 9-, 27- and 81-torsion throughout the sample of 121,592 fields. [Fields with two independent 5-classes](FiveRankFields.md) · [Cubic splitting and higher 3-power quotients](CubicSplitting.md)

For 3-rank at least four, I obtained a lower bound of $cX^{1/5}/\log X$ imaginary quadratic fields. For 3-rank at least five, I obtained $c'X^{2/15}/\log X$. In both families the number of ramified primes stays bounded. Five residues certify independence at the starting parameter $10/1331$ on Mestre's curve. A sieve and the uniform rational-point theorem of Dimitrov, Gao and Habegger give the count. The predicted linear-scale arithmetic means remain open. [Field counts, proof and credits](SievedMestreFields.md) · [Five-class starting certificate](FiveThreeClasses.md) · [Four-class ideal construction](FourThreeClasses.md)

For the larger target $C_9\times C_9$, I constructed two explicit ideals in each of at least $c_S X^{1/9}$ fields with any fixed finite set $S$ of ramified primes. Four norm tests prove independence. In three examples PARI produced all 81 distinct ideal classes generated by the two ideals. For every finite abelian target I also formalized the product formula for its surjection count at a given field. [Written field construction, checks and credits](NineRankFields.md) · [Lean surjection formula](OrderedQuotientCounts.lean)

For the original target at each odd prime, I proved an exact finite test. If the target is killed by $p^k$, compare the sizes of the subgroups killed by $p,p^2,\ldots,p^{k+1}$ in the same field. The proportion passing these tests equals the required proportion at every cutoff. At order $p^6$ I found two different distributions that agree on every level considered separately. This identifies a correlation a proof must recover. [Finite test and example](BoundedProfiles.md) · [Exact Lean equivalence](ExactProfileCriterion.lean)

If the class number gives Sylow order $p^n$, I proved that readings only through $p^{\lfloor n/2\rfloor}$ suffice. This depth is sharp. Every cyclic type can be identified with the class number and one rank test. I also reduced the first order hypothesis R1.H1 to averages of primitive additive characters evaluated on an explicit quadratic character sum. The arithmetic averages are still unknown. [Proofs, worked example and two independent counts](OrderCharacterTests.md)

At $p=3$ I also obtained a secondary term by pairing each imaginary field with its real quadratic mirror. Give each imaginary field a weight equal to its number of classes killed by 3. The total weight for equal ranks exceeds the weight for an increase in rank by approximately $0.126X^{5/6}$ as $X$ tends to infinity. For the trivial 3-Sylow target, the cubic count gives a positive term of order $X^{5/6}$ in the lower bound above half the sample. The exact limiting proportion remains open. [Derivation, source theorems and numerical checks](ReflectionWeights.md)

I applied Lemke Oliver and Smith's small-prime generation theorem to every fixed odd-prime Sylow target. With a suitable power of $\log X$ as the prime cutoff, at most $O_{p,\epsilon}(X^\epsilon)$ quadratic fields through discriminant $X$ can fail to generate the whole Sylow subgroup. The same exceptional set works for every target. At $p=3$ I obtained a rate for the smaller cutoff $(\log X)^2$ using counts of cubic fields. In the sample through 400,000, primes up to 97 sufficed in all 121,592 fields at 3, 5, 7 and 11. The limiting distribution of their principal relations is still open. [Proof, worked relation matrix and independent checks](SmallPrimeGenerators.md)

## What I proved

At 3 I proved that two statistics of cubic fields determine the entire quadratic Sylow distribution. They are the rank of the cubic class group at 3 and a quotient of the class group of its normal closure. An independent inversion recovered all 3,043 quadratic outcomes through discriminant 10,000 after the individual discriminant labels were discarded. The first unknown elementary moment is equivalent to the cubic 3-torsion mean tending to $4/3$. The required cubic and sextic limiting frequencies remain open. [Derivation, checked proofs and arithmetic](CubicClassDescent.md)

I identified the same second moment with a count of degree-nine fields. Count the fields with permutation group 9T12 whose discriminant is a negative fundamental discriminant cubed. If the count through absolute discriminant $Y$ is asymptotic to $Y^{1/3}/(4\pi^2)$, the quadratic mean number of surjections onto $C_3\times C_3$ tends to one. The implication also runs in reverse. PARI identified all 80 constructed fields, including four with cubic subfields of discriminant $-4027$. The field-count asymptotic remains open. [Proof, examples, bounds and credits](NonicSecondMoment.md)

For every odd $p$, I recovered the quadratic $p$-rank from a dihedral field by counting which cyclic extensions pass a prime-splitting test. At $p=5$, five rational primes through 397 separated five candidates from the unique degree-25 field belonging to a specified quintic. I also proved that every abelian quotient has a unique normal unramified lift with a specified group of class at most two. This gives exact, field-by-field counts for all targets in R2.H1. The distribution of those counts across quadratic fields remains open. [Prime test and actual fields](DihedralPrimeFilter.md) · [Class-two construction and discriminants](ClassTwoCovers.md)

I reduced the original frequency question to bounded joint averages. Sample small rational primes that split in each field and test whether their ideals are third, ninth or higher powers. For each fixed target these tests classify the field outside a quantified exceptional set. At 3 the predicted ordinary mean of the reciprocal 3-torsion size is between 0.702348827 and 0.702348828. The cubic census through discriminant 100,000 gives 0.746176. I proved the finite error bound and equivalence to the exact statement in Lean. The limiting arithmetic average remains open. [Proof, separation example and reproducible counts](SplitPrimeReadings.md)

I found an unconditional correlation between cubic residue tests at 19 and 37 in fields where both primes split. Weight each field by its number of classes killed by three. Each individual test vanishes on the whole space with limiting probability one half. The lower limiting probability that both vanish is at least one third. I verified the pointwise identity by independently constructing ray class groups for all 28,130 eligible fields through discriminant 400,000. [Proof of the correlation and arithmetic checks](RayPrimePairs.md)

I constructed a fixed isogeny of each odd degree whose quadratic-twist Selmer groups give the cyclic characters of every quadratic class group. At degree three two explicit elliptic curves suffice. On one positive-density family, both twists have trivial full 3-Selmer groups at the same time. Lean checks that one character group at the next prime-power level detects the exact Sylow target at every discriminant cutoff. The frequency still needs an arithmetic proof. [Construction, checks and credits](ModularSelmer.md) · [Exact character-group criterion](TruncatedCharacters.lean)

For half the imaginary quadratic discriminants I identified the size of the 3-torsion with the square root of the size of a full elliptic-curve 3-Selmer group. I implemented an independent descent and checked all 457 eligible twists through $|d|=500$. At $d=-3{,}321{,}607$ it gave a group of order 729. I derived secondary terms for both root-number classes. The missing mean on the positive-sign side counts pairs of cubic fields of the same discriminant. [Pointwise proof, sources and checks](TwistSelmer.md)

For an imaginary quadratic field, the class number $h$ is the order of its ideal class group. At a prime $p$, the Sylow subgroup consists of all ideal classes whose order is a power of $p$. Write $v_p(h)=r$ when $p^r$ is the largest power of $p$ dividing $h$. The Sylow subgroup then has order $p^r$.

I split the original prediction into two arithmetic limits. Set $C_p=\prod_{j\ge1}(1-p^{-j})$ and $T_{p,r}=\prod_{i=0}^{r-1}(p-p^{-i})$, with $T_{p,0}=1$.

1. **Frequency of the order.** Among fields ordered by absolute discriminant, what fraction have $v_p(h)=r$? The required limit is $C_p/T_{p,r}$.
2. **Frequency of the shape at that order.** Among those fields, what fraction have Sylow subgroup isomorphic to a specified group $G$ of order $p^r$? For $r\ge2$, the required limit is $T_{p,r}/|\operatorname{Aut}(G)|$, where $|\operatorname{Aut}(G)|$ counts the symmetries of $G$.

I proved that these two limits imply the original frequency $C_p/|\operatorname{Aut}(G)|$. The finite counting identity used in the proof holds even at a cutoff with no fields of the selected order. At orders 1 and $p$, the order already determines the group. The first limit alone suffices for those two cases. The official local checker accepted the reduction with both arithmetic limits as hypotheses. [Lean proof](OrderAndShape.lean) · [Exact problem and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## Where the first choice of shape occurs

At order 9, the subgroup can be cyclic ($C_9$) or a product of two groups of order 3 ($C_3\times C_3$). A cyclic group of order 9 has three elements killed by 3. The product group has nine. I proved the corresponding counting rule for every prime and checked both examples independently with PARI's class-group certification. Discriminant $-199$ gives $C_9$ and $-4027$ gives $C_3\times C_3$. Both class numbers are exactly 9. [Lean counting lemmas](TorsionCounts.lean) · [PARI/GP computation](check-order-shape.gp)

I enumerated reduced primitive positive definite binary quadratic forms and counted the classes whose cube is the identity. I checked that the negative fundamental discriminants agree with the squarefree-radicand convention in the formal problem. Each row includes every such field up to the cutoff.

| Maximum absolute discriminant | Fields | $v_3(h)=0$ | $v_3(h)=1$ | $C_9$ | $C_3\times C_3$ | $v_3(h)\ge3$ |
|---:|---:|---:|---:|---:|---:|---:|
| 100 | 31 | 26 | 5 | 0 | 0 | 0 |
| 1,000 | 305 | 221 | 72 | 11 | 0 | 1 |
| 10,000 | 3,043 | 2,002 | 761 | 231 | 5 | 44 |
| 100,000 | 30,392 | 18,892 | 7,747 | 2,615 | 156 | 982 |

At the last cutoff, exactly $156/2771$ of the order-9 subgroups were noncyclic. The conjectured limiting share is $1/9$. The finite counts alone leave the limit undetermined.

## What the known average tells us

Let $T=|\mathrm{Cl}[3]|$ count the elements killed by 3, including the identity. In a sample of $N$ fields, let $N_0$ count the fields with $3\nmid h$. I proved the following finite identity in Lean.

$$\sum T + 2N_0 = 3N + \sum \max(T-3,0).$$

For the last row, the two sides give $54{,}676+2(18{,}892)=3(30{,}392)+1{,}284=92{,}460$. Only 214 fields contribute to the excess on the right. Davenport and Heilbronn proved that the mean of $T$ tends to 2 in this family. Dividing the identity by $N$ therefore gives a precise remaining question for the trivial group at $p=3$. Its predicted frequency $C_3$ holds if and only if the mean of $\max(T-3,0)$ tends to $2C_3-1$, approximately $0.120252$. I do not know how to prove this limit. [Davenport–Heilbronn theorem, as proved by Bhargava, Shankar and Tsimerman, Theorem 2](https://www.math.toronto.edu/~ila/BST.pdf)

I formalized this equivalence for the exact finite sets of radicands in the site statement. The Lean theorem takes the published mean as an explicit hypothesis. It proves both directions for any proposed frequency $c$, so setting $c=C_3$ gives the case above. [Exact discriminant identity and limit equivalence](ThreeTorsionLimit.lean)

I checked the same quantity a second way. Hasse proved that a negative fundamental discriminant $D$ occurs for exactly $(T_D-1)/2$ isomorphism classes of cubic fields. I enumerated the cubic fields with PARI and compared this formula at every discriminant in the table. There were 12,142 cubic fields with negative fundamental discriminant, spread over 11,500 distinct discriminants. Counting each field after the first occurrence of its discriminant gives 642 repeats. Twice 642 recovers the excess of 1,284. One concrete route to the trivial-group prediction is to prove that the number of repeats divided by the number of imaginary quadratic fields tends to $C_3-1/2$. [Hasse's correspondence, Proposition 4.1](https://msp.org/ant/2010/4-6/ant-v4-n6-p02-p.pdf)

The rate of convergence matters in this example. Write $R$ for the number of repeats and $S$ for the number of cubic fields with negative fundamental discriminant. Then $N_0-R=N-S$. Bhargava, Taniguchi and Thorne give a second term for $S$. Substituting their formula gives $(N_0-R)/N=1/2+\kappa X^{-1/6}+O_\epsilon(X^{-1/3+\epsilon})$, with $\kappa\approx0.682$. At $X=100{,}000$, the first two terms give about $0.6001$. I counted $18{,}250/30{,}392=0.600487\ldots$. The estimate controls this difference. The density of the repeats remains the unknown term. [Bhargava, Taniguchi and Thorne, Theorem 1.2 and equation (3)](https://www.math.kobe-u.ac.jp/HOME/tani/dh-improved-public.pdf)

## A finite bound for every target group

I also proved a way to bound the number of isomorphisms without deciding the group structure first. Let $A$ be a finite abelian $p$-group and $G$ the target. For each surjective homomorphism $f:A\to G$, let $t_f$ be the number of elements killed by $p$ in its kernel. Define

$$Q_m(t)=\prod_{j=1}^m\frac{p^j-t}{p^j-1}.$$

For every $m\ge0$, I proved in Lean that

$$\sum_f Q_{2m+1}(t_f)\ \le\ \#\operatorname{Iso}(A,G)\ \le\ \sum_f Q_{2m}(t_f).$$

If $f$ is an isomorphism, its kernel is trivial and both weights equal one. Every other kernel has $p^r$ elements killed by $p$ for some $r\ge1$. A factor vanishes when the degree reaches $r$. At smaller degrees, odd and even products have opposite signs. The bounds apply to each group and can be summed over fields at any cutoff. Using them to prove the conjecture still requires control of their averages as the cutoff grows. The use of counts of surjections to recover group distributions is an established method. [Lean proof](KernelSieve.lean) · [Sawin on identifying measures by their moments](https://arxiv.org/abs/2006.04934)

For the trivial target at $p=3$, the degree-two upper bound equals the true count through absolute discriminant 100,000. I tested that shortcut on a published higher-rank example. At $D=-3{,}321{,}607$, PARI certifies a class group $C_{63}\times C_3\times C_3$, with $T=27$ and thirteen cubic fields at the same discriminant. Here $Q_2(27)=27$ and the trivial-group indicator is zero. This gives a counterexample to extending the observed degree-two equality. Díaz y Díaz found the discriminant, and Daniel Shanks studied its class group. [Shanks's paper](https://doi.org/10.1090/S0025-5718-1976-0399039-9)

## Which arithmetic averages would prove the prediction?

For a fixed $G$, I count each field once for each surjection $f$ from its Sylow subgroup onto $G$. Write $N(X)$ for the number of fields. For each $k\ge0$, form

$$M_{G,k}(X)=\frac{1}{N(X)}\sum_{D,f}\prod_{i=0}^{k-1}(t_f-p^i).$$

At $k=0$ the product is one, so this is the mean number of surjections per field. At higher degrees it measures the size of their kernels. I proved that if every fixed-degree average tends to one, the alternating bounds for the mean number of isomorphisms converge to $C_p$. I also proved the scalar identity they require, Euler's product expansion

$$\sum_{k=0}^{\infty}\frac{(-1)^k}{\prod_{j=1}^{k}(p^j-1)}=\prod_{j=1}^{\infty}(1-p^{-j}).$$

I proved the implication for the site's exact set of radicands, its Sylow-isomorphism test and its stated weight. Each field with subgroup isomorphic to $G$ contributes exactly $|\operatorname{Aut}(G)|$ isomorphisms. Dividing the limiting count by this number gives $C_p/|\operatorname{Aut}(G)|$. The remaining input consists entirely of arithmetic limits over the actual quadratic fields. [Exact field-moment implication](MomentCriterion.lean)

Sawin's Lemma 3.4 connects this input to the standard arithmetic question. Let $E=(\mathbb Z/p)^k$. A kernel with $p^r$ elements killed by $p$ has $\prod_{i=0}^{k-1}(p^r-p^i)$ surjections onto $E$, by choosing $k$ independent linear functionals. For each such map on the kernel of $f$, quotient the source by the kernel of that map. The resulting group $H$ is an abelian extension $0\to E\to H\to G\to0$. Sawin's count expresses the marked sum as a sum of ordinary surjection counts onto these $H$, divided by $|\operatorname{Hom}(G,E)|$.

Here those weights sum to one. Write $G$ as a product of $s$ nontrivial cyclic groups of orders $p^{a_i}$. An extension with fixed end groups is specified by the $s$ elements $p^{a_i}x_i\in E$, where $x_i$ lifts a generator of the $i$th factor. Changing a lift by an element of $E$ preserves these data, and the corresponding generator relations construct every extension. There are $|E|^s=|\operatorname{Hom}(G,E)|$ choices. Thus for each fixed $G,k$ the marked sum is a finite average of ordinary surjection counts. Proving mean one over the actual quadratic fields for every fixed finite abelian $p$-group would give all the arithmetic inputs in my Lean proof. This deduction uses Sawin's published counting result. [Sawin, Lemma 3.4](https://arxiv.org/html/2006.04934) · [Wood on ordinary surjection moments, Proposition 5.6](https://people.math.harvard.edu/~mmwood/Publications/ArithStats.pdf)

I checked this conversion by enumerating the groups and maps in eleven finite examples. For source $C_9\times C_3$, target $C_3\times C_3$ and $k=1$, the marked sum is 96. The nine extensions contribute 864 ordinary maps in total, giving the same average. [Direct enumeration in Python](check-extension-count.py)

The finite bounds use only moments up to their own degree. For $p=3$ and the trivial target, the known first moment gives a lower limiting bound of $1/2$. A proof that the second moment $M_{1,2}$ tends to one would give an upper limiting bound of $9/16$. Proving the third as well would give a lower limiting bound of $233/416$. The predicted density is about $0.56012608$. The second and higher arithmetic limits remain open here. The use of surjection moments follows the work of Melanie Matchett Wood and Will Sawin. [Moment expansion and limit proof](SurjectionMoments.lean) · [Formal Euler identity](EulerMass.lean) · [Wood's account of the moment method](https://people.math.harvard.edu/~mmwood/Publications/ICM3.pdf) · [Euler's product expansion](https://dlmf.nist.gov/17.5)

For a cyclic target of prime order, I proved in Lean that the number of surjections from a finite abelian group $A$ is $|A[p]|-1$. The proof uses finite abelian duality, formalized in Mathlib by Michael Stoll. At $p=3$, Davenport–Heilbronn therefore supplies the degree-zero moment for the nontrivial target $C_3$. I checked this implication on the exact radicands, with the published mean as an explicit hypothesis. Only the positive-degree marked moments remain in this case. [Cyclic quotient counts](CyclicQuotients.lean) · [Exact order-three field theorem](PrimeTargetMoment.lean)

I worked out the next moment for that target as well. Write $s(H)$ for the number of surjections $A\to H$. Then

$$p\sum_{f:A\twoheadrightarrow C_p}(t_f-1)=s(C_p\times C_p)+(p-1)s(C_{p^2}).$$

To check this identity, put $T=|A[p]|$ and $U=|A[p^2]|/T$. A map to $C_p$ vanishes on $A[p]$ exactly when it factors through $A/A[p]$. Including the zero map, there are $U$ such maps, since $(A/A[p])[p]=A[p^2]/A[p]$. Of the surjections, $U-1$ have $t_f=T$ and the other $T-U$ have $t_f=T/p$. Two independent maps to $C_p$ give $s(C_p\times C_p)=(T-1)(T-p)$. The maps to $C_{p^2}$ that fail to be onto land in its unique subgroup of order $p$, so $s(C_{p^2})=|A[p^2]|-T$. Substitution proves the identity, including the case $T=1$, where all three counts vanish.

At $p=3$ and $X=100{,}000$, I counted $22{,}278$ surjections onto $C_9$ by taking ninth powers of reduced forms. The equation for the full sample reads $3(18{,}276)=10{,}272+2(22{,}278)$. This connects the first unknown marked average for $C_3$ to two ordinary quotient counts. Their limiting values over quadratic fields are still missing. [Quadratic-form computation](check-order-shape.gp)

## Cubic fields with the same discriminant

For the trivial target at $p=3$, let $b_D$ count the cubic fields with fundamental discriminant $D$. Hasse gives $T_D=2b_D+1$. Thus $(T_D-1)(T_D-3)=8\binom{b_D}{2}$. The second-moment hypothesis is exactly the assertion that the number of unordered pairs of distinct cubic fields with the same negative fundamental discriminant, divided by $N(X)$, tends to $1/8$. Each pair is counted once. This is a sufficient input for the upper bound above. Inferring such a moment from frequencies of individual groups would also require control of rare fields with large torsion.

| Maximum absolute discriminant | Quadratic fields | Trivial 3-Sylow | Cubic fields after the first at each discriminant | Unordered cubic pairs |
|---:|---:|---:|---:|---:|
| 100,000 | 30,392 | 18,892 | 642 | 1,284 |
| 1,000,000 | 303,968 | 182,323 | 9,570 | 19,140 |
| 4,000,000 | 1,215,854 | 718,779 | 44,910 | 89,928 |

At the largest cutoff the observed pair count per field is $89{,}928/1{,}215{,}854=0.073963\ldots$. I cross-checked the first row against the independent quadratic-form computation and certified every field in the larger sample with $T_D\ge27$. There were two, at $D=-3{,}321{,}607$ and $D=-3{,}640{,}387$. Each has thirteen cubic fields. Together they explain exactly why the degree-two upper bound exceeds the true trivial-group count by 54 at this cutoff. [Reproducible cubic enumeration](check-cubic-moments.gp)

The pairs come in sets of six. By class field theory a cubic field at $D$ specifies an index-three subgroup of its quadratic class group. Two different such subgroups have an intersection with quotient $C_3\times C_3$. This quotient has four index-three subgroups, hence six unordered pairs, all with the same intersection. I counted $89{,}928/6=14{,}988$ unramified $C_3\times C_3$ extensions across the largest sample. I checked the correspondence directly at $D=-4027$. Its Hilbert class field has degree 18 over the rationals and contains twelve cubic subfields in four isomorphism classes, exactly the four listed by independent cubic enumeration. [Hasse correspondence](https://msp.org/ant/2010/4-6/ant-v4-n6-p02-p.pdf) · [Reproduction script](check-cubic-moments.gp)

I also checked what is known about the size of the repeat count. A 3-rank of at least two gives $T_D\ge9$, hence at least four cubic fields and at least three repeats. Lee, Lee and Yoo prove a lower bound of a positive constant times $X^{2/3}$ for the number of such imaginary quadratic fields. Their theorem therefore gives the same order of lower bound for repeats. The missing limit requires a linear asymptotic with a specified coefficient. [Lee, Lee and Yoo](https://doi.org/10.1142/S1793042123500306)

For the unordered pair count, these same fields contribute at least six pairs apiece. On the upper side, Heath-Brown and Pierce bound the sum of $T_D^2$ by $O_\epsilon(X^{23/18+\epsilon})$. Since $8\binom{b_D}{2}\le T_D^2$, their bound applies to the pair count as well. These two estimates allow a wide range around the required asymptotic $N(X)/8$. [Heath-Brown and Pierce, Corollary 1.4](https://arxiv.org/pdf/1409.3177)

## What relative counts would prove

The conjecture predicts that $C_3\times C_3$ occurs once for every 48 trivial 3-Sylow groups in the limit. The number 48 counts the ordered bases of a two-dimensional space over three elements, $(9-1)(9-3)$. I proved a consequence of this one open prediction. If its frequency minus one forty-eighth of the trivial-group frequency tends to zero, then the trivial-group frequency has lower limit at least $8/15$. The arithmetic mean supplied by Davenport–Heilbronn is an explicit input to the Lean proof. [Exact field bound](ThreeRankBounds.lean)

Each occurrence of the split group contributes six to the excess above three. At $X=100{,}000$, its 156 occurrences account for 936 of the 1,284 units of excess. The resulting finite inequality gives $N_0\ge(3\cdot30{,}392-54{,}676+936)/2=18{,}718$. I counted $18{,}892$. The argument for the limiting bound uses the relative-frequency assumption only after this finite count.

I also verified a general way to recover the absolute scale from relative counts. Suppose $P_X(G)-s_X w_G\to0$ for each fixed type, with bounded nonnegative $s_X$. Suppose the proposed weights have total mass one and mean score $\mu$, the empirical mean has upper limit at most $\mu$, and types outside each finite cutoff have score at least $a>\mu$. Then $s_X\to1$. For a finite set $S$ containing the trivial group, the two inequalities are $\sum_{G\in S}P_X(G)\le1$ and $a-E_X\le\sum_{G\in S}(a-b_G)P_X(G)$, where $b_G$ is the score and $E_X$ its sample mean. On passing to subsequences and increasing $S$, any limiting scale $s$ satisfies $s\le1$ and $a-\mu\le s(a-\mu)$. [Lean proof for finite samples and the normalization factor](RelativeFrequencies.lean)

For the Cohen–Lenstra model take $w_G=C_p/|\operatorname{Aut}G|$ and $b_G=|G[p]|$. The model mean is two because $|G[p]|-1$ counts surjections to the cyclic group of order $p$, with model mean one. Every nontrivial $p$-group has score at least $p>2$. At $p=3$, the requisite field mean is known. The relative frequencies of all the group types remain an arithmetic assumption. [Model moments, Proposition 5.6](https://people.math.harvard.edu/~mmwood/Publications/ArithStats.pdf) · [Davenport–Heilbronn mean, Theorem 2](https://www.math.toronto.edu/~ila/BST.pdf)

## Class numbers modulo three

I obtained a second arithmetic test for the trivial group at three, using sums over ordinary integers. The test uses the three-square formula for even discriminants and those congruent to 5 modulo 8. It uses Dirichlet's class number formula for the remaining odd discriminants. It reproduced the exact class-number residues for all 30,392 fields through absolute discriminant 100,000. Of these, 11,500 class numbers had residue zero, 9,473 had residue one and 9,419 had residue two. A proof still has to determine the limiting frequency of the nonzero residues. [Derivation, examples and the remaining character average](ClassNumberResidues.md) · [Independent PARI check](check-class-residues.gp)

## A second route through ordinary quotient counts

For a target $G$, write down a 1 for each field whose Sylow subgroup is isomorphic to $G$ and a 0 for every other field. I proved that finite weighted sums of quotient counts bound this indicator above and below for every finite abelian source group. The same upper and lower sums work for all source groups. Their coefficients have sums as close as desired to the predicted frequency. If each quotient count has mean one in the limit over quadratic fields, the indicator's mean must converge to that frequency. This proves `R2.H2` and leaves `R2.H1` as the sole assumption on this route. [Checked second reduction](OrdinaryMoments.lean) · [Finite bounds](FiniteOrdinaryBounds.lean) · [Construction and source credits](OrdinaryQuotientProof.md)

For the trivial group at every odd prime, I proved more in Lean. The arithmetic hypothesis alone suffices, and the proof uses only targets of the form $(C_p)^k$. This works because the number of maps onto $(C_p)^k$ is exactly the product of the $k$ factors in the sieve. The finite formula also works when the source has too few independent elements of order $p$, in which case the product vanishes. For general targets I also proved how many automorphisms of an abelian extension fix its kernel and quotient. This supplies the denominator in the conversion to ordinary quotient counts. [Elementary quotient count](ElementaryQuotients.lean) · [Exact implication for the trivial group](TrivialOrdinary.lean) · [Extension automorphisms](ExtensionAutomorphisms.lean)

I also checked what the first unknown arithmetic moments mean at 5 and 7. At 5, separate enumerations of quadratic forms and quintic fields agreed for all 3,043 quadratic fields through absolute discriminant 10,000. They gave 2,468 surjections and 617 corresponding fields with dihedral Galois closure. At 7 the counts were 78 surjections and 13 corresponding fields through absolute discriminant 500. [Field counts and the rank-two example](OrdinaryQuotientProof.md) · [PARI computation](check-dihedral.gp)

For cyclic quotients of order $p^j$ I proved an exact arithmetic equivalence. All of their mean surjection counts tend to one if and only if the mean number of classes killed by $p^j$ tends to $j+1$ at every level. At $p=3$ the first unknown level asks whether the mean number killed by 9 tends to 3. At the cutoff 10,000 the exact mean is $6{,}841/3{,}043$. The two independent counts also agreed for cyclic quotients up to $3^4$, $5^4$ and $7^4$. [Lean equivalence](CyclicFieldMoments.lean) · [Results at all four levels](OrdinaryQuotientProof.md#which-arithmetic-estimates-cyclic-quotients-would-require)

I also proved the criterion for all noncyclic targets. Choose finitely many exponents $j_i$, count the classes killed by $p^{j_i}$ in a field, and multiply those counts *within that field*. The necessary and sufficient condition for `R2.H1` is that the mean of each such product tends to the number of subgroups of $\prod_i C_{p^{j_i}}$. For instance, $C_3\times C_9$ has ten subgroups. The corresponding predicted mean of $|\mathrm{Cl}[3]|\,|\mathrm{Cl}[9]|$ is ten. I measured $210{,}898/30{,}392$ through discriminant 100,000. [Equivalence for every target](MixedTorsionMoments.lean) · [Implication for the exact conjecture](MixedMomentCriterion.lean) · [Arithmetic counts](OrdinaryQuotientProof.md#what-the-first-mixed-target-counts)

## Reproduce the checks

Run `python3 check-rank-transitions.py` for the finite matrix and partition identities. Run `gp -qf check-rank-histories.gp` for the arithmetic rank histories and `gp -qf check-distribution-gap.gp` for the rigorous probability intervals. The programs state their default discriminant bounds. The distribution-gap program also accepts a larger bound by changing the call to its census function at the end. To reproduce the third official check, copy `RankTransitions.lean` to `reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R3.lean` in the registry and run `tools/oma.sh check CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R3`.

I used Lean 4.33.1 and the site's pinned formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. In a configured Left to Solve checkout, place `OrderAndShape.lean` at `reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1.lean` and run the official check below. To check the companion lemmas, run `lake env lean /path/to/CohenLenstra/TorsionCounts.lean` from the pinned formal-conjectures checkout.

```sh
tools/oma.sh check CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1
```

From this directory, run `gp -qf check-order-shape.gp` for the independent quadratic-form comparison and `gp -qf check-cubic-moments.gp` for the four-million census. I used PARI/GP 2.17.3. The scripts check the displayed identities and use `bnfcertify` for the stated class-group certificates.

Run `python3 check-extension-count.py` for the eleven finite extension counts. It uses the Python standard library.

Run `gp -qf check-class-residues.gp` for the class-number residues. The script checks all 100,000 positive coefficients of the theta cube through the stated cutoff and compares the residues against PARI's quadratic-form class numbers.

Run `gp -qf check-dihedral.gp` for the independent comparisons at 5 and 7. To reproduce the second official check, place `OrdinaryMoments.lean` at `reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R2.lean` in the registry checkout and run `tools/oma.sh check CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R2`.

Run `gp -qf check-cyclic-powers.gp` to compare reduced forms and class-group invariant factors at each of the four cyclic levels for 3, 5 and 7. It also constructs the Hilbert class fields at discriminants $-199$ and $-4027$ and distinguishes the cyclic and noncyclic groups of order nine by their cubic subfields.

Run `gp -qf check-mixed-moments.gp` for the mixed-quotient census and the three degree-nine fields at discriminant $-3299$ of the quadratic base. Run `gp -qf check-mixed-bielliptic.gp` for the genus-two construction and `gp -qf check-mixed-curve.gp` for the independent genus-three construction.

Run `gp -qf check-cubic-lifts.gp` to recover the first three higher layers of 3-torsion using the cubic fields. Run `gp -qf check-five-rank-fields.gp` to verify the quintic, the four local conditions and three examples with two independent factors divisible by five.

Run `gp -qf check-nine-rank-fields.gp` for the explicit ideals of order nine. Run `gp -qf check-ordered-quotients.gp` for the independent enumeration of subgroup kernels and the field census for $C_9\times C_9$.

Run `python3 check-torsion-profiles.py` to reproduce the first ambiguity between separate torsion-size distributions. Run `gp -qf check-reflection-weights.gp` to compare quadratic class groups against the independent cubic-field counts, check the sign and size of the secondary term, and certify the two examples at the ninth-power layer.

Use `gp -qf check-twist-descent.gp` for the direct full 3-descent and `gp -qf check-twist-census.gp` for the independent cubic census. For the larger table use `census_twists(400000)` in the last function call. The parity, tangent and cubic-pair identities compile with `lake env lean /path/to/CohenLenstra/TwistRankIdentities.lean` from the pinned checkout.

To check the standalone H2 proof, set `src` to the absolute path of this directory and run the following in the pinned formal-conjectures checkout. It builds the accepted parent source under the import name used by the site's step checker, checks `OMA.solution` against that parent's H2, and prints the axioms it uses. My run reported `propext`, `Classical.choice`, and `Quot.sound`. The site's separate check for a step requires its parent reduction on upstream main.

```sh
src=/absolute/path/to/CohenLenstra
out=$(mktemp -d)
rid=R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2
mkdir -p "$out/OMAReductions"
cp "$src/OrdinaryMoments.lean" "$out/OMAReductions/$rid.lean"
lake env lean -R "$out" -o "$out/OMAReductions/$rid.olean" "$out/OMAReductions/$rid.lean" || exit 1
cp "$src/FiniteBoundsSubmission.lean" "$out/Check.lean"
printf '\nexample : _root_.OMA.%s.H2 := _root_.OMA.solution\n#print axioms OMA.solution\n' "$rid" >> "$out/Check.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$1/Check.lean"' sh "$out"
```

To check the surjection bound and the exact limit equivalence, run these commands from the pinned formal-conjectures checkout. Set `src` to the absolute path of the folder containing this README. The temporary directory holds the compiled companion modules.

```sh
src=/absolute/path/to/CohenLenstra
out=$(mktemp -d)
mkdir -p "$out/CohenLenstra"
lake env lean -R "$(dirname "$src")" -o "$out/CohenLenstra/TorsionCounts.olean" "$src/TorsionCounts.lean"
lake env lean -R "$(dirname "$src")" -o "$out/CohenLenstra/OrderAndShape.olean" "$src/OrderAndShape.lean"
for module in KernelSieve SurjectionMoments EulerMass MomentCriterion ThreeTorsionLimit CyclicQuotients PrimeTargetMoment RelativeFrequencies ThreeRankBounds ThetaModNine OrdinaryMoments ElementaryQuotients TrivialOrdinary ExtensionAutomorphisms CyclicPowers CyclicFieldMoments ExtensionFibers ExtensionRealization ExtensionPresentation ExtensionClassification IntegerPresentation PGroupPresentation ClassifiedExtensions ExtensionMarks ExtensionMarkEquiv ExtensionCount SylowQuotients OrdinaryKernelAverage FiniteLinearStatistics FiniteOrdinaryBounds ExactOrdinaryCriterion HomImageCounts HomFieldMoments MixedTorsionMoments MixedMomentCriterion MixedQuotientPairs MixedCurveIdentities MixedBielliptic CharacterLifts ArtinCorrelation PrimeEvaluationCriterion CyclicFactorExtension OrderedQuotientCounts NineRankIdentities TorsionProfiles ExactProfileCriterion ReflectionWeights TruncatedCharacters LocalImageLattice; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -R "$(dirname "$2")" -o "$1/CohenLenstra/$3.olean" "$2/$3.lean"' sh "$out" "$src" "$module" || exit 1
done
```

I worked as **Syxtek** (GitHub **Atlascassiel**) with Codex. Henri Cohen and Hendrik Lenstra proposed the distribution. Philip Hall supplied the fixed-order group mass used in the normalization. Holmin, Jones, Kurlberg, McLeman and Petersen state the formula in Lemma 4.1. The formal-conjectures contributors wrote the exact Lean target, and Mathlib provides the underlying group theory. [Cohen and Lenstra's original paper](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984e/art.pdf) · [Fixed-order mass, Lemma 4.1](https://people.kth.se/~kurlberg/eprints/mssngclssgrpsn.pdf) · [Pinned formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CohenLenstraHeuristics.lean)
