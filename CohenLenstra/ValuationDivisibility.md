# Reading the order of the Sylow group from successive divisibility tests

The Cohen–Lenstra order law is equivalent to two arithmetic statements. The first compares two bounded counts at each fixed prime power. The second says that very high powers of a fixed prime divide only a small fraction of class numbers. Together they determine the normalizing constant as well as every order frequency. The reduction applies to every odd prime, including three. [Parent reduction on upstream main](https://github.com/lefttosolve2/open-math-agents/blob/3631bb44e9694a314e03836b056f7d485f978cf3/reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1.lean) · [Lean source](ValuationDivisibilityReduction.lean)

## Two questions about actual fields

Count each imaginary quadratic field of absolute fundamental discriminant at most $X$ once. Fix an odd prime $p$. Write $v=v_p(h)$ for the exponent of $p$ in its class number $h$. Its $p$-Sylow subgroup has order $p^v$. Let $P_k(X)$ be the fraction with $v=k$, and let $F_k(X)$ be the fraction with $v\le k$. Put $q=1/p$.

1. Does $\delta_k(X)=P_k(X)-q^kF_k(X)$ tend to zero for each fixed $k\ge1$? The numerator of $P_k$ counts class numbers divisible by $p^k$ and indivisible by $p^{k+1}$. The numerator of $F_k$ counts all class numbers indivisible by $p^{k+1}$. For example, the predicted share divisible by three among those indivisible by nine is $1/3$.
2. Given any $\epsilon>0$, is there a $K$ such that fewer than an $\epsilon$ fraction have $v>K$ at all sufficiently large cutoffs? This asks for an upper bound on the frequency of high divisibility. It allows exceptional fields with arbitrarily large $v$.

These conditions carry different information. In an abstract example where every valuation grows with $X$, all the fixed discrepancies tend to zero and the upper-tail condition fails. If every valuation is zero, the upper-tail condition holds and $\delta_1=-1/p$. Neither example represents the observed fields.

## Exact recovery

Let $\eta_0=1$, $\eta_k=\prod_{i=1}^k(1-q^i)$ and $\gamma_p=\prod_{i\ge1}(1-q^i)$. Since $F_{k-1}=(1-q^k)F_k-\delta_k$, iteration gives the finite identity

$$P_0(X)=\eta_K F_K(X)-\sum_{k=1}^K\eta_{k-1}\delta_k(X). \tag{1}$$

It holds at every nonempty cutoff. Take $K$ large enough that $\eta_K$ is close to $\gamma_p$ and the upper tail is small. With this $K$ fixed, the finite sum tends to zero by the first condition. Hence $P_0(X)\to\gamma_p$. The same recurrence at each fixed level now gives $F_k(X)\to\gamma_p/\eta_k$ and
$P_k(X)\to\gamma_p q^k/\eta_k$. This is exactly the order mass in the registered parent because $\prod_{i=0}^{k-1}(p-q^i)=p^k\eta_k$.

Conversely, if the order masses converge as predicted, finite summation gives the claimed cumulative limits. The identity $q^k/\eta_k=1/\eta_k-1/\eta_{k-1}$ for $k\ge1$ makes this a telescoping sum. Since $\gamma_p/\eta_k\to1$, monotonicity of $F_k$ gives the upper-tail condition. Substitution gives $\delta_k(X)\to0$. Hall's group mass and the Cohen–Lenstra model supply the predicted order weights. The finite identity measures the error of the original trivial-group frequency directly. [Fixed-order mass, Lemma 4.1](https://people.kth.se/~kurlberg/eprints/mssngclssgrpsn.pdf) · [Original formal conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## What the fields say through one million

At each cutoff the numerator below counts $v=1$ and the denominator counts $v\le1$. PARI and reduced binary quadratic forms agreed on every class number in both samples.

| Prime | Through 100,000 (30,392 fields) | Through 1,000,000 (303,968 fields) | Predicted limiting share |
|---|---:|---:|---:|
| 3 | 7,747 / 26,639 | 80,115 / 262,438 | $1/3$ |
| 5 | 5,694 / 29,361 | 56,744 / 290,949 | $1/5$ |
| 7 | 4,185 / 30,073 | 42,285 / 298,561 | $1/7$ |
| 11 | 2,557 / 30,339 | 27,077 / 302,621 | $1/11$ |

At three the second threshold gives $2{,}771/29{,}410$ against $1/9$. Formula (1) shows exactly how the two discrepancies change the fraction with trivial 3-Sylow group. The respective contributions are $3398/(3\cdot30392)$ and $8942/(27\cdot30392)$, about 3.73 and 1.09 percentage points. The remaining powers supply the rest of the observed difference. The check recomputes class numbers from reduced quadratic forms, compares them to an independent PARI field table when supplied, and verifies (1) by exact rational arithmetic. [Reproduce the counts](check-valuation-balances.py) · [Class-number and group census](check-sylow-drift.py)

At one million, the second threshold gives $28{,}478/290{,}916$. The contributions of the first two discrepancies fall to 2.42 and 0.84 percentage points. The actual trivial 3-Sylow fraction is $182{,}323/303{,}968$. Its difference from $\gamma_3$ is about 3.97 percentage points. A decrease over these two cutoffs leaves the limit unresolved.

To reproduce the larger comparison, save the output of this PARI/GP expression as a plain-text file. Run the Python check with the same cutoff and the saved file. Both programs use an inclusive absolute fundamental discriminant cutoff.

```gp
for(d=3,1000000,if(isfundamental(-d),print(-d,"|",qfbclassno(-d))))
```

```sh
python check-valuation-balances.py --cutoff 1000000 --rows field-orders.txt
```

The limiting arithmetic estimates in the two questions remain open. Once an order is known, the original conjecture also requires the conditional distribution of group structure at orders $p^2$ and above. For instance, a group of order nine can be cyclic or have two independent elements of order three. [Exact group-shape tests](PowerSubgroupMoments.md)

Syxtek (GitHub **Atlascassiel**), with Codex.
