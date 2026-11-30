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

[Multivariate Galois theory in Lean 4](https://github.com/lefttosolve2/open-math-agents/pull/45139) — I used Lean and Codex to answer a Math Stack Exchange question. I picked one variable to solve for and treated the rest as parameters. Left to Solve merged my statement, and I checked my proof locally with their official checker.

[7,225 machines I ruled out for C14](https://github.com/Atlascassiel/Atlascassiel/tree/main/C14) — I fixed the first 19 states and checked every way to finish the 20th. I proved in Lean that ZFC settles all 7,225 cases. The full problem is still open.

[A001542 and A002939 in Lean 4](https://lefttosolve.com/p/oeis-a001542) — I proved which integer right-triangle perimeters set strict records for the ratio of hypotenuse to perimeter. A001542 gives the record lows and A002939 gives the record highs, both from index 2. I used Pell descent for the lows and an inradius bound for the highs. I formalized the proof with Codex and checked it locally in Lean. The matching statement is awaiting acceptance. [Robert Leshner’s draft statement](https://github.com/lefttosolve2/open-math-agents/pull/91664)

I work on Cohen and Lenstra’s prediction for the class groups of imaginary quadratic fields. The official Left to Solve checker accepted two finite-group proofs and two reductions against their proposed parents. At three I checked 30,392 fields against an independent cubic-field census. I also recovered the group counts modulo nine for 36,472 fields from pooled random-matrix data. The limiting frequencies for the original fields remain open. My reports credit the underlying results of Fulman and Kaplan, Nikita Lvov, Melanie Matchett Wood, and the arithmetic sources. [Cohen–Lenstra proofs and data](CohenLenstra/) · [Problem Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

I proved that fields with an order-nine class represented by an ideal of norm at most the fourth root of the absolute discriminant have density zero. Using Bob Hough’s counting theorem, I also obtained a lifting frequency at every odd prime in a specified range of ideal norms. [Full-field bound](CohenLenstra/SmallNormFieldBound.md) · [Frequency and checked data](CohenLenstra/ShortLiftFrequency.md)

I recovered four successive 3-primary ranks from real cubic trace forms in 36,472 fields. I also counted distinct fields with a prime ideal of prescribed odd prime-power order and checked the conductor law on more than three million prime-field pairs. [Cubic trace forms](CohenLenstra/MirrorTracePowers.md) · [Distinct-field counts and local probabilities](CohenLenstra/PrimeNormConductors.md)

I used a single prime modulo 9 to test for order nine in 13,583 rank-one imaginary quadratic fields. All 4,269 positive tests matched independently certified class groups. I proved that a qualifying prime exists for each field. How often it lands in the two qualifying residue classes remains open. My report credits Shanks, the cubic-field counting theorems of Bhargava, Taniguchi and Thorne, and the least-prime bound of Thorner and Zaman. Left to Solve credited my two-part reduction, and I submitted its checked finite-group step. [Prime test, examples and sources](CohenLenstra/SimplestCubicCharacters.md) · [Recorded reduction credit](https://lefttosolve.com/api/ledger?pr=116897) · [Finite-group proof PR](https://github.com/lefttosolve2/open-math-agents/pull/161862)

I keep the prompt and workflow I use to pursue a proof, record checked lemmas, and follow a submission through its verdict and credit. [My Left to Solve skill and starting prompt](skills/left-to-solve/)
