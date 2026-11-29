# Recognizing an entire Sylow group from finitely many torsion sizes

For a target group $G$ killed by $p^k$, it suffices to check the numbers of elements killed by $p,p^2,\ldots,p^{k+1}$ **in the same quadratic field**. If every count agrees with $G$, the field's $p$-Sylow subgroup is isomorphic to $G$. This test gives the original numerator exactly at each discriminant cutoff. It avoids any assumption on the mean of an unbounded statistic. The arithmetic problem is to prove the joint frequencies of the finitely many values. [Finite group classification](TorsionProfiles.lean) · [Exact field-frequency equivalence](ExactProfileCriterion.lean)

## Why the last test is needed

Write $T_j(H)=|H[p^j]|$ for a finite abelian group $H$. Only its Sylow subgroup contributes. The groups killed by $p^j$ form an increasing sequence. If two consecutive groups have equal size, they coincide. In a finite $p$-group this means every element is killed at the earlier level. Indeed, an element of greater order would have a power of exact order $p^{j+1}$. The extra test at $k+1$ checks this stopping condition.

Once both profiles have stopped, agreement at the earlier levels also implies agreement at every higher level. For any finite abelian $p$-group target $B$, decompose it into cyclic factors. The number of homomorphisms to $B$ is the product of the corresponding torsion sizes. Counting maps by their image and subtracting the contributions from proper subgroups shows, by induction, that the two source groups also have equal numbers of **surjections** to $B$. Set $B=G$. The identity map shows that at least one such surjection exists. The common terminal torsion size gives equal orders, so this surjection is an isomorphism. [Finite group proof](TorsionProfiles.lean)

The exact field test can use only evaluations of prime-order-or-trivial characters, via the signed formula for $T_j$. For every finite target of order $p^n$, using $k=n$ works. A smaller known exponent shortens the test. Each field contributes zero or one. Therefore proving convergence of these indicator frequencies is necessary and sufficient for the formal conjecture. [Prime-character formula](ArtinCorrelation.lean) · [Exact equivalence](ExactProfileCriterion.lean)

For example, at $p=3$ a field has Sylow group $C_9\times C_9$ precisely when $(T_1,T_2,T_3)=(9,81,81)$. Through $400{,}000$, four fields had a quotient $C_9\times C_9$. The first three, at $D=-134059,-208084,-298483$, had exactly that Sylow type. The fourth, at $D=-351751$, had Sylow group $C_{27}\times C_9$, with $(T_1,T_2,T_3)=(9,81,243)$. [Quotient census](check-ordered-quotients.gp)

## What separate counts miss

Suppose we already know the order is $p^n$. A partition such as $(3,2,1)$ denotes the cyclic factors $C_{p^3}\times C_{p^2}\times C_p$. For each level $j$ one might try to determine the frequencies of each $T_j$ without relating them to values at other levels. I checked the rank of the resulting system of linear equations over the rational numbers. Through order $p^5$, the separate counts for $T_1$ and $T_2$ determine all type frequencies. At order $p^6$, even all the separate counts leave one undetermined quantity. [Exact rank computation](check-torsion-profiles.py)

Here are two distributions at order $p^6$. Choose either row within a column with equal probability.

| First distribution | $(\log_p T_1,\log_p T_2)$ | Second distribution | $(\log_p T_1,\log_p T_2)$ |
|---|---:|---|---:|
| $(2,2,1,1)$ | $(4,6)$ | $(3,1,1,1)$ | $(4,5)$ |
| $(3,2,1)$ | $(3,5)$ | $(2,2,2)$ | $(3,6)$ |

The two distributions have the same $T_1$ frequencies and the same $T_2$ frequencies. Every $T_j$ for $j\ge3$ equals $p^6$. But taking the mean of $T_1T_2$ gives a difference of $p^8(p-1)^2/2$. This one mixed statistic supplies the missing equation at order $p^6$. The count of surjections to $C_{p^2}\times C_p$ does so as well, since it equals $(T_2-T_1)(T_1-p)$ and the other terms depend on a single size. All four types have positive Cohen–Lenstra weights, so a sufficiently small shift of those weights along the displayed relation also preserves every separate torsion-size distribution. This is an obstruction to a proposed proof strategy. It leaves the conjectured field frequencies open. [Mixed surjection formula](MixedQuotientPairs.lean)

Syxtek (GitHub **Atlascassiel**), working with Codex.
