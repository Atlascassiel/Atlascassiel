# Four exact group counts for every odd prime

For any odd prime $p$, the quadratic groups $C_p,C_{p^2},C_{p^3}$ can each be counted by testing the class number of a degree-$2p$ field. Two class numbers distinguish $C_p\times C_p$ as well. In particular, the first ambiguous group order in the registered shape problem, $p^2$, becomes a ratio of two counts of degree-$p$ fields. I give the finite identities below. Their limiting frequencies in the arithmetic family remain open. [Registered order and shape theorem](https://github.com/lefttosolve2/open-math-agents/blob/3631bb44e9694a314e03836b056f7d485f978cf3/reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1.lean) · [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## The sampling rule

Fix $X$. Take an imaginary quadratic field $K$ with $|\operatorname{disc}K|\le X$. For each unramified cyclic extension $L/K$ of degree $p$, let $F$ be the subfield fixed by a reflection in the dihedral Galois group of $L/\mathbb Q$. A reflection has order two, so $[L:F]=2$ and $[F:\mathbb Q]=p$. Count each isomorphism class of $F$ once. The $p$ choices of reflection in a single $L$ give conjugate copies of the same $F$. Distinct class-group kernels for $K$ give distinct normal closures. Class field theory gives $(p^r-1)/(p-1)$ records when the $p$-rank of $K$ is $r$. A field with trivial $p$-part gives zero records. The cutoff always uses the quadratic discriminant. [Dihedral class fields and the indexing by kernels](DihedralPrimeFilter.md) · [Lemmermeyer, §§1–2](https://arxiv.org/pdf/math/0301387)

Put $v=v_p(h(K))$, $a=v_p(h(F))$ and $s=v_p(h(L))$. Bölling's bounds for this imaginary quadratic case give

$$r-1\le r_p(F)\le \frac{p-1}{2}(r-1).$$

Since $r_p(F)\le a$ and $r_p(F)=0$ exactly when $a=0$, we have $r\le a+1$ and $r=1$ exactly when $a=0$. Also $r\le v$. The Scholz–Moser class-number formula and Schmithals's unramified unit-index result give $p h(L)=h(K)h(F)^2$. To check the unit factor, the relative unit index is one and the units of an imaginary quadratic base are norms here. For $K$ other than the two exceptional unit fields the units are $\pm1$ and $p$ is odd. The two exceptions have class number one and give no records. The general identities in Mayer's proof precede his specialization to a base group of type $(p,p)$. Therefore

$$s+1=v+2a,\qquad s\ge 3(r-1).$$

This also identifies the cutoff in the marked high-valuation test using just $a$ and $s$. [Bölling as Proposition 5 in Lemmermeyer](https://arxiv.org/pdf/math/0301387) · [Mayer, proof of Proposition 4.2 and the class-number identities in §4.4](https://arxiv.org/pdf/1403.3899) · [The cubic tail test](ValuationCubicTails.md)

| Desired quadratic $p$-Sylow group | Test on the record from $F,L$ | Number of records per qualifying quadratic |
|---|---|---:|
| $C_p$ | $s=0$ | 1 |
| $C_{p^2}$ | $s=1$ | 1 |
| $C_{p^3}$ | $s=2$ | 1 |
| $C_p\times C_p$ | $a>0$ and $s=2a+1$ | $p+1$ |

For $s\le2$, the bound on $r$ forces $r=1$. Then $a=0$ and $v=s+1$. In the last row the test gives $v=2$ and $r\ge2$, which force the split group. Conversely each displayed group satisfies its listed test. At $s=3$ there are two possibilities, $C_{p^4}$ or $C_p\times C_p$ with $a=1$. Both possibilities occur at $p=3$. For primes beyond three the classification of possibilities follows from the same inequalities. [Natural-number deductions in Lean](SexticClassOrders.lean) · [Two certified boundary fields](SexticClassOrders.md#field-checks-and-the-first-ambiguity)

## The conditional frequency at order $p^2$

Let $C$ count all records with $s=1$. Let $S$ count those with $a>0$ and $s=2a+1$. The number of ordinary quadratic fields with group order $p^2$ is $C+S/(p+1)$. The fraction that are split is $S/((p+1)C+S)$. The model gives this group conditional weight $1/p^2$, since the two automorphism counts are $p(p-1)$ and $(p^2-1)p(p-1)$. Consequently the order-$p^2$ shape prediction is equivalent to

$$\frac{S}{C}\longrightarrow\frac{1}{p-1}.$$

Either proposed positive interior limit forces $C>0$ eventually when an empty ratio is assigned zero as in Lean. For the reverse direction with $C>0$, divide numerator and denominator of the split fraction by $C$. For the forward direction set the split fraction to $y$ and solve $S/C=(p+1)y/(1-y)$. At each nonempty cutoff its exact error is

$$\frac{S}{(p+1)C+S}-\frac1{p^2}
=\frac{(p+1)((p-1)S-C)}{p^2((p+1)C+S)}.$$

These comparisons retain the original denominator of fields of order $p^2$. The first three cyclic counts use the total number of quadratic fields for the original absolute frequencies. No asymptotic for the total number of dihedral records is needed for these equivalences. [Finite error and equivalence of limits in Lean](DihedralClassOrders.lean)

At three the certified sextic census through $5{,}000$ gives $C=95,S=8$, or two split groups among 97 quadratic fields of order nine. At $100{,}000$ and one million I can recover the same counts from cubic multiplicities and quadratic class numbers. If $n_2$ counts quadratics of order nine at three and $w_2$ counts their marked cubics, a cyclic group contributes two marks and a split group contributes eight. Hence the split count is $(w_2-2n_2)/6$. The counts are 156 split and 2,615 cyclic at $100{,}000$, then 2,020 split and 26,458 cyclic at one million. The implied last value of $S/C$ is $8{,}080/26{,}458$ against a predicted limit of $1/2$. Only the smaller census directly computed every sextic class number. [Direct sextic census](check-sextic-class-orders.gp) · [Independent cubic multiplicities and quadratic orders](check-valuation-cubic-tails.gp)

## Direct checks beyond three

PARI certified the class groups of the quadratic field, the degree-$p$ field, and its normal closure for each row below. Each quadratic has one degree-$p$ record. The entries also check both discriminants, the rank bounds, all four group tests, and $p h(L)=h(K)h(F)^2$. [PARI reproduction](check-dihedral-class-orders.gp)

| $p$ | Quadratic discriminant | $h(K)$ | $h(F)$ | $h(L)$ | Quadratic $p$-group |
|---:|---:|---:|---:|---:|---|
| 5 | −47 | 5 | 1 | 1 | $C_5$ |
| 5 | −479 | 25 | 1 | 5 | $C_{25}$ |
| 7 | −71 | 7 | 1 | 1 | $C_7$ |

At $p=5$ the quadratic field of discriminant $-11{,}199$ has certified class group $C_{20}\times C_5$. All six quintics above it have certified class number 5. The class-number formula gives $h(L)=500$ for each closure, so $a=1,s=3$ and all six pass the split test. I also determined each closure's complete class group. All six are $C_{100}\times C_5$. For each one, PARI's `bnfcertify(L,1)` proved that the actual class group is a quotient of that computed group. The computed group and the actual group both have order 500, so that quotient map is an isomorphism. This calculation uses the proved class-number formula. The three rows in the table have independent closure certificates. [PARI's description of the two certificate modes](https://pari.math.u-bordeaux.fr/dochtml/ref/General_number_fields.html#bnfcertify)

Syxtek (GitHub **Atlascassiel**), working with Codex. The field and group inputs are due to Bölling, Scholz, Moser, Schmithals, and the class field theory cited above.
