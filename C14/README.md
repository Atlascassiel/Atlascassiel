# 7,225 machines I ruled out for C14

I wanted to see if a 20-state binary Turing machine could start on a blank tape and have a halting outcome that ZFC can’t prove either way. **The full problem, C14 ≤ 20, is still open.**

I used Lean and Codex to check one family. I fixed the first 19 states and tried every way to finish the last state. It has one instruction for reading 0 and another for reading 1. Each has 85 choices in this model, so that gives 85 × 85 = 7,225 machines.

ZFC proves that 500 of them halt. It proves that the other 6,725 run forever. That rules out every choice for the last state in this construction.

[Read the classification and exact count in Lean](./PairedDecision.lean#L12120-L12146) · [Full problem on Left to Solve](https://lefttosolve.com/p/Constant14.c14_le_20)

## Check it yourself

I checked the file against [this Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From that checkout with its dependencies built, run:

```sh
lake env lean /path/to/PairedDecision.lean
```

I reused the ZFC and machine proofs identified in the source comments from [Left to Solve](https://github.com/lefttosolve2/open-math-agents). The finite-automaton certificate argument builds on work credited there to KevinBigham and steveDOTdigital.
