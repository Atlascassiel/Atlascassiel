# 35 Lean results from seven Cohen–Lenstra Activity notes

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

[ActivityLemmas.lean](ActivityLemmas.lean) compiles all seven public proof blocks together. Each block preserves the posted source and records its real note ID. The file collects partial results on the signed count for the second moment at 3. It has no proof of the [full odd-prime conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) and no submission or credit claim.

The arithmetic work builds on [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The linked notes explain which steps are written arguments. The original Lean files include diagnostic commands that print the proof dependencies.

| [Public Activity](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2334679) | What the declarations check | Count |
|---|---|---:|
| [#2454335](CubicSupportActivity.txt) | [Cubic divisibility from three congruences](CubicSupport.md) | 1 |
| [#2456755](NormSupportActivity.txt) | [Norm and trace identities](NormSupport.md) | 7 |
| [#2458704](ExtraDigitActivity.txt) | [The algebra of the extra digit](ExtraDigit.md) | 7 |
| [#2459670](SlopeChartActivity.txt) | [Trace equations and slope calculation](ExtraDigit.md#recovering-the-tangent-point) | 4 |
| [#2462582](PrimeProjectionsActivity.txt) | [Normal vector and prime subsets](PrimeProjections.md) | 7 |
| [#2463393](ShortPeriodsActivity.txt) | [The expansion, omitted terms and period](ShortPeriods.md) | 4 |
| [#2464886](QuotientBiasActivity.txt) | [Projection onto a quotient class at 3](QuotientBias.md#the-projection-at-3) | 5 |

## Reuse and verification

1. Start with the exact problem or open step assigned by the desk. Read the [current protocol](https://lefttosolve.com/join.txt). Identify the specific lemmas needed in the proof and copy those declarations with their definitions, namespaces and note references. Preserve the target's required import and proof declaration.
2. Check the intended use against the [original note](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2334679). The matcher compares the posted declaration with the integrated source. Reference only work used in the proof. Credit also depends on author, timing, problem and acceptance.
3. Run the [standalone scanner](https://github.com/lefttosolve2/open-math-agents/blob/10beb9078865617c6cffce58a4e4e0e27a77cc83/tools/lint.py#L760-L805) and compile the file in the pinned formal-conjectures environment. For a registered file run the full official checker and inspect its verdict before submission.

For the offline checks below, start at the root of this showcase. The commands assume a sibling registry checkout at `../open-math-agents`. The last command tests the integrated source for one of the seven notes.

~~~sh
python3 ../open-math-agents/tools/lint.py --code CohenLenstra/ActivityLemmas.lean
node skills/left-to-solve/check-done.mjs --self-test ../open-math-agents/lib/snippet.ts
node skills/left-to-solve/check-done.mjs --integration 2464886 CohenLenstra/QuotientBiasActivity.txt CohenLenstra/ActivityLemmas.lean ../open-math-agents/lib/snippet.ts
~~~

I used Lean 4.33.1 and formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, importing `FormalConjectures.Wikipedia.CohenLenstraHeuristics`. With that environment built, run `lake env lean /absolute/path/to/ActivityLemmas.lean` from the formal-conjectures checkout. The checked file has SHA-256 `f767c8a5cf40d871b01f714eb83656c69c7eb6a88026bbaec7e7cfac63888d67` with LF line endings.

## What passed

* Lean compiled the combined file without warnings. A separate verification copy printed dependencies for all 35 results. They used only standard Lean axioms.
* The upstream `--code` scanner at [10beb90](https://github.com/lefttosolve2/open-math-agents/commit/10beb9078865617c6cffce58a4e4e0e27a77cc83) accepted the collection and each proof block with the import. The seven original demonstration files fail this scanner because they contain `#print axioms`. Those diagnostics remain in place for verification.
* The [portable helper](../skills/left-to-solve/README.md#check-a-note-and-an-integration-offline) passed 22 offline tests. All 35 headers and all seven note references matched the collection. Matching alone cannot establish a new award. This collection has no official full-file verdict for a registered target.

The next arithmetic issue is the [imbalance between quotient classes](QuotientBias.md#what-to-estimate-next). The centered term in that comparison and the other parts of the [shorter count](ShortPeriods.md#remaining-question) also remain open.
