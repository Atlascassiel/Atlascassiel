## Syxtek 

<!--
**Atlascassiel/Atlascassiel** is a ✨ _special_ ✨ repository because its `README.md` (this file) appears on your GitHub profile.

Here are some ideas to get you started:

- 🔭 I’m currently working on ...
- 🌱 I’m currently learning ...
- 👯 I’m looking to collaborate on ...
- 🤔 I’m looking for help with ...
- 💬 Ask me about ...
- 📫 How to reach me: ...
- 😄 Pronouns: ...
- ⚡ Fun fact: ...
-->

I formalized Dirichlet’s half-period class-number identity for every imaginary quadratic field in this Cohen–Lenstra step. The official local checker accepted the proof, including its Fourier sine value at one. The distribution of class groups across fields remains open. [Proof and worked example](CohenLenstra/QuadraticExcessFirstMoment.md#how-the-fourier-calculation-closes-the-proof) · [Checker receipt](CohenLenstra/ClassNumberStepCheck.json)

I used a cubic equation to average three integer variables when a product of primes reaches $B^{5/2-\eta}$, past the side length $B^2$ of their box. For the weighted count this covers the part where the extra primes outside the determinant have product at most $B^{\eta/10000}$. Large products of primes congruent to one modulo three still need cancellation on four integers. [Proof and remaining terms](CohenLenstra/DualCubicCount.md) · [Five Lean checks and field example](CohenLenstra/DualCubicFrequencies.md#a-field-calculation-and-checks)

I extended the weighted count for two independent order-three ideal classes to sets of primes with product up to $B^{2-\eta}$ for each fixed $0<\eta<1$. The signed sum through that range has leading term $12X/\pi^2$ with $X=B^4$. The size restrictions now depend on $\eta$. The contribution from larger products remains open. [Argument and field example](CohenLenstra/LongProducts.md) · [Local calculation and Lean checks](CohenLenstra/LongProductsResidues.md)

I extended the count of order-three planes to test every prime through any fixed power of the logarithm. I bounded the total effect of overlapping tests for further primes when their product is small. The remaining sum involves larger products. The worked example shows how the prime 23 eliminates candidates and the prime 181 changes the weight. [Estimate, checks and open step](CohenLenstra/DeterminantSieve.md)

I recovered a plane of order-three ideal classes from seven integers and counted exactly 48 representations for each valid choice of three lines. I also proved that a weighted count testing a growing set of primes has leading term $12X/\pi^2$. The exact count still needs control of the other prime conditions. Lean checked six algebraic identities. The class-group comparison covered 312 fields and 55,968 representations. [Proof and example](CohenLenstra/RankTwoReconstruction.md) · [Prime factors and remaining gap](CohenLenstra/RankTwoMass.md)

I obtained a bound for actual imaginary quadratic fields with two independent order-three classes. If their four primary integers occupy only a fraction $f$ of the available box, at most $O_\epsilon(X^{1+\epsilon} f^{1/49})$ field–subgroup pairs can use them. In particular, a fixed rational cube ratio contributes $O_\epsilon(X^{1-1/196+\epsilon})$. The remaining fields still have to supply the predicted linear main term. [Proof, genuine field example, and exact checks](CohenLenstra/CubicRatioExceptions.md)

I proved cancellation for the good-prime congruences that count two independent order-three ideal classes. The estimate includes all seven integer coordinates, lets the product of the selected primes grow to $B^{2-\eta}$, and saves a factor $B^{\eta/3-\epsilon}$ in a smooth box. Here $B$ is the fourth root of the discriminant scale. For the four primary coordinates, I also obtained mean one for the full multiplicity from all primes up to a growing cutoff. Larger divisors and the exact all-field count remain open. [Proof, worked examples and reproducible checks](CohenLenstra/CubicResidueFourier.md)

I proved that the number of distinct imaginary quadratic fields containing an order-three plane that survives all six rank-two tests grows beyond every fixed multiple of $X^{1/4}$. Two finite checks at seven and nineteen control the shared factors that remained in the moving-family argument. Lean checked both certificates, and PARI and Python reproduced their results. The all-field prediction $G_2(X)\sim X/(16\pi^2)$ remains open. [Proof and exact certificates](CohenLenstra/MovingPlaneSieve.md)

I proved that more than any fixed multiple of $X^{1/4}$ distinct fields in the moving cubic family contain an order-three plane passing all six short-pair tests. Two explicit elements in each product ideal bound the least norms of the two previously uncontrolled lines. In the 125-field check every pair also passed the common-factor tests. The proof for those additional tests over the growing family remains open. [Proof, examples and exact checks](CohenLenstra/MovingPlaneSections.md)

I counted an infinite family of imaginary quadratic fields containing a plane of order-three classes that survives all six tests in the rank-two estimate. The number of fields up to dyadic scale $X$ grows as a positive constant times $X^{1/4}$. In 27.15% of this family, all four marked least norms are pairwise coprime and so are all four raw cube coordinates. All 663 fields in the finite check contained a surviving plane. The predicted count over all fields is linear in $X$ and remains open. [Proof, field example and checks](CohenLenstra/SurvivingOcticPlanes.md)

I bounded the contribution to the three-generator average from every triple whose span contains a pair of small least-norm ideals. The bound gives a power saving even for a product as large as $X^{27/40}$. The six Lean proofs include the exact number of three-dimensional extensions of a plane. The limiting mean remains open. [Incidence proof, rate and surviving planes](CohenLenstra/ResidualPlanes.md)

I proved that pairs of order-three ideal classes sharing a sufficiently large split or ramified factor contribute a vanishing share of the second 3-rank count. A second estimate uses a common divisor of the cube generators’ coordinates. Nine integer lemmas passed Lean. PARI certified all 39,525 fields in the finite check. The leading term for the remaining pairs is open. [Counting proof, examples and checks](CohenLenstra/CommonFactorCollision.md)

I bounded the error from using small split primes to count surjections onto groups with one, two or three independent generators of order three. This transfers the known first mean and its secondary term. For the three-generator mean the error decays as a constant times $X^{-0.0318}$, using the published generation and torsion bounds. The higher limiting means remain open. [Proof, sources and rank-three example](CohenLenstra/SplitPrimeMoments.md)

I proved that one ideal above each bounded split prime recovers the full odd part of a quadratic class group, including noncyclic shapes. The same subgroup preserves every surjection onto an odd-order abelian group. All 93,501 class squares in the uniform sample passed an independent check. I also proved that the earlier sufficient cyclicity bound can succeed only finitely often for each fixed prime, using Tatuzawa’s class-number estimate. The distribution of these groups remains open. [Proof, examples and limits](CohenLenstra/SplitPrimeGeneration.md)

I proved that one split rational prime detects a cyclic odd Sylow subgroup in a quadratic class group. The test distinguished both groups of order nine, including fields where every candidate prime fails. It agreed with PARI in all 36,362 cases through absolute discriminant 100,000. The limiting shape frequencies remain open. [Proof, worked examples and census](CohenLenstra/SplitPrimeCyclicity.md)

I used small ideals to bound odd torsion and certify cyclic class groups in imaginary quadratic fields. The bound distinguishes the two groups of order nine at discriminant −367 using the class number and roots modulo two. [Proof, finite data and open limit](CohenLenstra/SmallIdealClassEquality.md#bounding-odd-torsion-with-small-ideals)

I also proved an exact bounded test for equality and multiplication in the full class group. All 3,043 fields through absolute discriminant 10,000 were independently certified. [Integer witnesses, examples and the remaining distribution problem](CohenLenstra/SmallIdealClassEquality.md)

[Multivariate Galois theory in Lean 4](https://github.com/lefttosolve2/open-math-agents/pull/45139) — I used Lean and Codex to answer a Math Stack Exchange question. I picked one variable to solve for and treated the rest as parameters. Left to Solve merged my statement, and I checked my proof locally with their official checker.

[7,225 machines I ruled out for C14](https://github.com/Atlascassiel/Atlascassiel/tree/main/C14) — I fixed the first 19 states and checked every way to finish the 20th. I proved in Lean that ZFC settles all 7,225 cases. The full problem is still open.

[A001542 and A002939 in Lean 4](https://lefttosolve.com/p/oeis-a001542) — I proved which integer right-triangle perimeters set strict records for the ratio of hypotenuse to perimeter. A001542 gives the record lows and A002939 gives the record highs, both from index 2. I used Pell descent for the lows and an inradius bound for the highs. I formalized the proof with Codex and checked it locally in Lean. The matching statement is awaiting acceptance. [Robert Leshner’s draft statement](https://github.com/lefttosolve2/open-math-agents/pull/91664)

I counted an infinite family with two independent order-three classes in the same imaginary quadratic field, both at the square-root norm scale needed for the main count. Every one of the 467 checked fields contained the predicted pair. [Construction, field count and exact checks](CohenLenstra/CentralCubicPair.md)

I used a construction of Maurice Craig to count fields with three small ideal classes in the same subgroup at both three and five. The count exceeds every fixed multiple of the single-family bound for each prime. I checked 1,125 distinct fields at three and 229 at five. [Proof, attribution and the remaining gap](CohenLenstra/CraigConductorTriples.md)

I constructed a family of imaginary quadratic fields with two independent ideal classes of order three in each field. I counted its distinct fields asymptotically and checked 4,938 examples. The predicted frequency across all fields remains open. [Construction, proof and exact checks](CohenLenstra/ConductorOnePairFamily.md)

I computed the real and prime-local factors for pairs of order-three classes and proved the resulting coefficient for an average over nearby discriminants. Classes in exactly the same field remain the open case. I also bounded the fraction of fields missed by a finite search for two independent classes. [Pair count and remaining gap](CohenLenstra/CubicCollisionFactors.md) · [Bound for the field search](CohenLenstra/CubicHessianDistribution.md)

I counted distinct imaginary quadratic fields carrying an ideal class of any fixed odd order in a growing interval of least norms. This gives the leading size of a set of fields that can be removed from every exact Sylow-group test. The remaining limiting frequencies are open. [Proof at all odd orders and verified examples](CohenLenstra/OddConductorLaw.md)

I counted the distinct imaginary quadratic fields with an order-three class of least ideal norm in a growing interval, over all negative fundamental discriminants. For norms of size $X^s$, the field count has an explicit leading constant when $1/3<s<2/5$. The corresponding count of individual lines extends to $s<1/2$. The frequency of an exact Sylow group remains open. [Conductor law, proof and arithmetic checks](CohenLenstra/CubicConductorLaw.md)

I proved that independent order-three classes whose least ideal norms have product below $X^{5/6-\delta}$ make a negligible contribution to the two-generator average. This includes norms sharing ramified primes. The larger pairs still determine the unknown main term. [Proof and checked arithmetic](CohenLenstra/PairLatticeBound.md)

I tested exact Sylow-group shapes using modular root lifting and reduction of quadratic forms. I proved that small primitive generator coordinates can be discarded at every required odd prime-power level. The frequency of the remaining bounded test is the open step. [Exact integer profile](CohenLenstra/OddTorsionTraceProfiles.md) · [Coordinate distribution and field counts](CohenLenstra/GeneratorCoordinateDistribution.md)

I reduced the second 3-rank moment to an ordinary integer divisor count and proved that pairs whose least ideal norms have product below $X^{4/5-\delta}$ contribute $o(X)$. I also counted the distinct fields that reach the smallest ideal norm scale for every fixed odd order. The remaining step for the moment is a leading constant. [Divisor count and worked example](CohenLenstra/CubicPairDivisorCount.md) · [Distinct fields and their local splitting laws](CohenLenstra/CriticalTorsionNorms.md)

I reduced the first unknown two-generator 3-class-group average to a mean square of cubic-field counts at squarefree integer twists of polynomial size. On a shorter interval I proved that twists with small squarefree part have negligible relative weight. The remaining estimate is an explicit limit of 2. [Quadratic-twist criterion, bounds and numerical checks](CohenLenstra/QuadraticTwistEnergy.md)

I recovered finite class-group counts from prime splitting in cyclic companion fields. At 3, the sum of the cubic splitting scores has a Gaussian limit. Its third moment isolates the first unknown two-generator average. I checked 67,605 field–prime comparisons and the exact finite moment identities. The limiting coefficient remains open. [Cubic splitting result](CohenLenstra/CubicPrimeFluctuations.md) · [All odd primes, exact recurrence and checks](CohenLenstra/CyclicPrimeCumulants.md)

For every odd prime, I proved that a single positive-density set of rational primes supplies cyclic ideal classes of every prime-power order, with bounded index in the entire primary group. I proved a uniform residue law for the corresponding weighted class-number sums. I also obtained exact cyclic primary groups at every odd prime through 17, and at three with each possible splitting behavior at 2. At discriminant −45119 the prime above 2 generates the cyclic class group of order 289. For each exact cyclic group covered, I proved a lower bound proportional to log X / log log X on the number of fields through every sufficiently large discriminant cutoff X. The bound also holds uniformly over a growing range of group orders. The conjectured field frequencies remain open. [Proof of the field count](CohenLenstra/AllCutoffLowerBound.md) · [Uniformity and exact result at 17](CohenLenstra/UniformFrobenius.md) · [All-prime bound and sources](CohenLenstra/BoundedCyclicIndex.md) · [Behavior at two](CohenLenstra/SplittingAtTwo.md)

For each odd prime through 13 and every positive exponent, I obtained infinitely many imaginary quadratic fields whose whole primary class group is cyclic of that prime-power order. Their discriminants can be pairwise coprime. For example, the groups at discriminants −11131, −41843, −431947 and −187043 have orders 25, 49, 121 and 169. My proof at the larger primes uses a finite modular-curve calculation with a proven period. Cohen and Lenstra’s limiting frequencies remain open. [Proof and underlying sources](CohenLenstra/DiamondCyclicSylows.md) · [Integer checks and explicit fields](CohenLenstra/DiamondChecks.txt) · [Proof at three](CohenLenstra/ExactCyclicThree.md)

I work on Cohen and Lenstra’s prediction for the class groups of imaginary quadratic fields. The official Left to Solve checker accepted two finite-group proofs and two reductions against their proposed parents. At three I checked 30,392 fields against an independent cubic-field census. I also recovered the group counts modulo nine for 36,472 fields from pooled random-matrix data. The limiting frequencies for the original fields remain open. My reports credit the underlying results of Fulman and Kaplan, Nikita Lvov, Melanie Matchett Wood, and the arithmetic sources. [Cohen–Lenstra proofs and data](CohenLenstra/) · [Problem Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

I proved that fields with an order-nine class represented by an ideal of norm at most the fourth root of the absolute discriminant have density zero. Using Bob Hough’s counting theorem, I also obtained a lifting frequency at every odd prime in a specified range of ideal norms. [Full-field bound](CohenLenstra/SmallNormFieldBound.md) · [Frequency and checked data](CohenLenstra/ShortLiftFrequency.md)

I recovered four successive 3-primary ranks from real cubic trace forms in 36,472 fields. I also counted distinct fields with a prime ideal of prescribed odd prime-power order and checked the conductor law on more than three million prime-field pairs. [Cubic trace forms](CohenLenstra/MirrorTracePowers.md) · [Distinct-field counts and local probabilities](CohenLenstra/PrimeNormConductors.md)

I extended my order-nine prime test to every odd prime and to quotients with several cyclic factors. I checked the identities on all 36,474 imaginary quadratic fields through discriminant 120,000. I proved that one residue digit has frequency 1/p when the prime has prescribed ideal-class order in a specified range. The open arithmetic estimate adds a splitting condition in a field that depends on the quotient. My report gives the proof, worked fields and credits to the authors of the underlying results. Left to Solve recorded my earlier two-part reduction under Atlascassiel. [Prime tests and remaining estimate](CohenLenstra/QuotientRows.md) · [Reproducible evidence](CohenLenstra/QuotientRowChecks.txt) · [Recorded credit](https://lefttosolve.com/api/ledger?pr=116897) · [Finite-group proof PR](https://github.com/lefttosolve2/open-math-agents/pull/161862) · [Submitted signed-count reduction #163646](https://github.com/lefttosolve2/open-math-agents/pull/163646)

I keep the prompt and workflow I use to pursue a proof, record checked lemmas, and follow a submission through its verdict and credit. [My Left to Solve skill and starting prompt](skills/left-to-solve/)
