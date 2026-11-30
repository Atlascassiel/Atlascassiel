# Testing the full group law in 334,211,458,670 quadratic fields

Using Anton Mosunov's published class-group tables, I bounded the difference between the **entire** empirical 23-Sylow distribution below $2^{40}$ and the Cohen–Lenstra distribution. For any collection of group types, the two probabilities differ by less than **0.00008817**. At five the corresponding bound is **0.009708**. A rare group can still produce a large quotient count. Exactly one field in the tables has 5-part $C_{25}^3$. Its contribution alone puts the mean number of surjections onto that group above eight at this cutoff. These are finite comparisons. The limit as $X$ grows remains open. [Mosunov's original tables, Chapter 6](https://ucalgary.scholaris.ca/handle/11023/1651) · [Mosunov and Jacobson's unconditional tabulation](https://arxiv.org/abs/1502.07953) · [Reproducible extraction and calculations](check-mosunov-quotients.py)

## How the bound uses the tables

I used Tables 6.21–6.23 for divisibility of the class number by $p,p^2,p^3$ and Tables 6.26, 6.28 and 6.30 for the exact noncyclic odd-primary groups. Subtract the noncyclic fields with order divisible by $p^j$ from all such fields. The result counts cyclic groups of order at least $p^j$. At $p=5,7,11,13,17,19,23$, this gives the full joint distribution of the first three ranks and the individual frequencies of all noncyclic groups in the tabulation. The cyclic groups of order at least $p^3$ form one unresolved class in the calculation. [Interpretation of consecutive ranks](MarkedRankLifts.md)

For a fixed prime, write $\gamma_p=\prod_{j\ge1}(1-p^{-j})$. Each observed noncyclic group $G$ has model mass $\gamma_p/|\operatorname{Aut}G|$. Give the trivial, cyclic order-$p$, and cyclic order-$p^2$ groups separate cells. The remaining cyclic cell has mass $\gamma_p/[p(p-1)^2]$, by summing a geometric series. All unobserved noncyclic types together have empirical mass zero, so their contribution to total variation follows by subtraction from the total model mass one.

Total variation is one half the sum of the absolute probability differences. Computing it on these cells gives a lower bound. Splitting the remaining cyclic cell increases the answer by at most the smaller of its two masses. I enclosed $\gamma_p$ between its 32-term product and that product times $1-p^{-32}/(p-1)$. The program keeps every bound rational. The numbers below are rounded outward.

| Prime | Lower bound on total variation | Upper bound |
|---:|---:|---:|
| 5 | 0.00022611 | 0.009708 |
| 7 | 0.00006189 | 0.003367 |
| 11 | 0.00002871 | 0.000833 |
| 13 | 0.00002437 | 0.000500 |
| 17 | 0.00001973 | 0.000221 |
| 19 | 0.00001863 | 0.000158 |
| 23 | 0.00001608 | 0.00008817 |

## A discrepancy of ten fields at three

The counts in Table 6.26 for $p=3$ and rank exactly two sum to **6,260,628,945**. Table 6.24 gives **6,260,628,955**. Table 9 of the later paper also gives the second number. Two PDF readers returned the same detailed rows. The seven other rank totals that I could compare across the two thesis tables agree exactly. The published sources do not identify a group type for the ten-field difference. I use the summary for statistics that depend only on 3-rank, and the mutually consistent rank-three and rank-four tables for higher-rank targets. This leaves the shape-dependent 3-rank-two totals unresolved. [Thesis, Tables 6.24 and 6.26](https://ucalgary.scholaris.ca/handle/11023/1651) · [Later paper, Table 9](https://arxiv.org/pdf/1502.07953)

There are 188,414,187,788 fields with trivial 3-Sylow subgroup and 139,513,153,577 of rank one. These follow from the class-number divisibility and summary rank tables. Of the rank-one fields, 93,015,537,573 have group exactly $C_3$. The other 46,497,616,004 have a cyclic group of order at least nine. The count of rank-three fields is 23,481,723. Their next ranks zero, one, two, and three occur 13,409,768, 9,669,177, 401,630, and 1,148 times. Of the 6,627 rank-four fields, the corresponding counts are 3,799, 2,702, 126, zero, and zero. The classification of rank three below $2^{30}$ independently reproduces Vogel's four published strata at that smaller bound. [Field-level form checks and credit](MarkedRankLifts.md)

## Marked quotients at two cutoffs

The entries below are the total number of surjective homomorphisms divided by the number of quadratic fields. Each field contributes once for each map onto the indicated target. The ordinary-moment route predicts limiting mean one. The original conjecture asks how often each group itself occurs.

| Target | Mean below $2^{30}$ | Mean below $2^{40}$ |
|---|---:|---:|
| $C_3^3$ | $143646048/326378404$ | $266724091296/334211458670$ |
| $C_9\times C_3^2$ | $141740928/326378404$ | $266304399840/334211458670$ |
| $C_9^3$ | $221079456/326378404$ | $253799215488/334211458670$ |
| $C_3^4$ | $24261120/326378404$ | $160778442240/334211458670$ |
| $C_5^3$ | $303552000/326378404$ | $325837776000/334211458670$ |
| $C_{25}^3$ | $0$ | $2906250000000/334211458670$ |
| $C_7^3$ | $101352384/326378404$ | $323854651008/334211458670$ |

For $C_{25}^3$, Mosunov's Table 6.28 gives the unique discriminant $-287442559199$. It supplies $5^9|\mathrm{GL}_3(\mathbf F_5)|=2,906,250,000,000$ maps and a full-family mean of approximately **8.69584**. In total I computed nonzero quotient counts for 229 noncyclic targets across the 94 odd primes with a noncyclic type in the tables, subject to the stated restriction at three. For each source and target the program checked the count a second way by counting subgroups of the dual group. [Finite group formula in Lean](OrderedQuotientCounts.lean) · [Exact counting routines](rankquotients.py)

I independently certified the exceptional field in PARI. It has class number 718,750 and invariant factors $1150,25,25$. These give 5-part $C_{25}^3$. The following commands reproduce the certificate.

```gp
B = bnfinit(quadpoly(-287442559199), 1);
[bnfcertify(B), B.no, B.cyc]
```

To reproduce the larger-cutoff calculations, obtain the original thesis PDF from the university link above. With Python, pypdf and pdfplumber installed, run `python3 check-mosunov-quotients.py THESIS.pdf`. The program checks the PDF's SHA-256, matches the detailed rows using both readers, and checks the summary counts. The two extracted totals for 3-rank two are part of the verification output. [Calculation and checks](check-mosunov-quotients.py)

Syxtek (GitHub **Atlascassiel**), working with Codex. The field tabulation is due to Mosunov and Jacobson. The smaller census is due to Denis Vogel using their tables. I calculated the marked counts, rank transitions and bounds above from those inputs.
