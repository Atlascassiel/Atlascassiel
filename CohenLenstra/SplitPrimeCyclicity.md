# A split prime detects a cyclic Sylow subgroup

For an imaginary quadratic field of discriminant $D<0$ and class number $h$, fix an odd prime $p$ dividing $h$. I proved that its Sylow $p$-subgroup is cyclic if and only if one small split rational prime gives a witness. A Sylow $p$-subgroup consists of the ideal classes whose orders are powers of $p$. A split rational prime $\ell$ factors as two distinct prime ideals $P,Q$ of norm $\ell$. [Lean equivalence](QuadraticSplitCyclicity.lean)

Search the rational primes satisfying $9\ell^2\le4|D|$. For each split prime, choose either ideal $P$ above it and compute

$$
[P]^{h/p}.
$$

A value different from the identity proves that the Sylow subgroup is cyclic. If every value is the identity, the subgroup is noncyclic. The theorem gives the stronger bound $\ell\le (2/\pi)\sqrt{|D|}$ for existence. Searching the slightly larger integer range avoids a floating-point comparison. The two choices give inverse classes, so either one detects the same event. [Bound and choice of prime](QuadraticSplitCyclicity.lean) · [Integer computation](check-split-prime-cyclicity.py)

## Two fields of class number nine

At $D=-367$, the prime $2$ splits. With $\omega^2=\omega-92$, the ideal $(2,\omega)$ has cube represented by the reduced ideal $(8,4+\omega)$. This class differs from the identity. The Sylow subgroup is $C_9$.

At $D=-4027$, the same search checks every split prime through $42$. Every cube is the identity. The group has order nine and is noncyclic, so it is $C_3\times C_3$. The algorithm also gives the noncyclic answer at $D=-12451$ and $p=5$, where the class group has order 25. [Field witnesses and independent checks](SplitPrimeCyclicityCheck.json)

## Why the test is exact

Write $h=p^{r+1}m$ with $p\nmid m$. An element survives the $h/p$ power precisely when the $p$-part of its order is $p^{r+1}$. Such an element generates the entire Sylow subgroup after removing its prime-to-$p$ part. Conversely, a generator of a cyclic Sylow subgroup survives this power. This is a theorem for every finite abelian group. [Group proof](PrimeCyclicityTest.lean)

Minkowski’s theorem supplies a bounded integral ideal representing a surviving class. Factor this ideal. If every prime factor were killed by $h/p$, their product would also be killed. Therefore some prime ideal $P$ survives, and its norm is at most the norm of the chosen ideal. This part holds in every number field. [Prime ideal proof](PrimeIdealCyclicity.lean) · [Mathlib’s Minkowski theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/ClassNumber.lean)

In degree two the prime $P$ lies over a rational prime $\ell$ and divides the ideal $(\ell)$ of norm $\ell^2$. Write $PQ=(\ell)$. A surviving class cannot have order one or two. Indeed, if $[P]^2=1$, then $[P]^{h/p}$ has order dividing both two and $p$, since $[P]^h=1$. It follows that $Q$ is proper and differs from $P$. Their positive norms multiply to $\ell^2$, so both norms are $\ell$. The complementary ideal is prime and supplies the other factor. This proves the split-prime criterion in Lean for quadratic number fields. [Splitting proof](QuadraticSplitCyclicity.lean)

## What the census checked

I tested all **30,392** imaginary quadratic fields through $|D|=100{,}000$. I counted primitive reduced binary quadratic forms to obtain each class number. I then raised split prime ideals to $h/p$ by integer composition and reduction. Both choices of prime above each tested $\ell$ gave inverse results. PARI independently certified the full group of every field. All **36,362** field and odd-prime cases agreed. [Full results by prime](SplitPrimeCyclicityCheck.json) · [Executable census](check-split-prime-cyclicity.py)

| Prime $p$ | Fields with $p\mid h$ | Cyclic | Noncyclic | Fields with Sylow order $p^2$ | Elementary among them |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 11,500 | 11,286 | 214 | 2,771 | 156 |
| 5 | 6,725 | 6,686 | 39 | 969 | 37 |
| 7 | 4,504 | 4,503 | 1 | 313 | 1 |

In the uniform sample through $|D|=10{,}000$, the test found all five elementary groups among the 236 fields with 3-primary order nine. The earlier small-ideal bound certified 30 cyclic cases without the surviving-power test. [Earlier proof and data](SmallIdealClassEquality.md#bounding-odd-torsion-with-small-ideals)

To reproduce the formal checks, use `python check-quadratic-excess-first-moment.py --prime-cyclicity-only --lean lean` in the pinned Lean 4.33.1 environment. To reproduce the table, use `python check-split-prime-cyclicity.py --limit 100000 --gp gp` with Python 3 and PARI/GP. The Lean run audits 11 named declarations and checks the standalone Activity draft. [Lean verification command](check-quadratic-excess-first-moment.py) · [Activity draft](PrimeCyclicityActivity.txt)

The bounded split primes also generate every odd-order class. The new proof handles distinct noncyclic groups and surjections to every finite abelian group of odd order. [Full odd-primary group theorem](SplitPrimeGeneration.md)

## What remains open

For exact Sylow order $p^2$, the two possible shapes are cyclic and elementary. At each cutoff the elementary count now equals the number of fields in that family where every tested split prime is killed by $h/p$. The conjecture predicts that the limiting elementary fraction is $1/p^2$. Proving that frequency requires controlling the split-prime powers and the varying class number in the same fields. For larger orders, distinct noncyclic shapes also have to be distinguished. [Registered conditional shape problem](OrderAndShape.lean) · [Exact Cohen–Lenstra statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

I formalized these deductions as Syxtek (GitHub @Atlascassiel), with Codex. They use classical finite-group theory, Gauss reduction and Minkowski’s theorem, the Mathlib contributors’ class-group and norm libraries, and PARI for independent certification. On Left to Solve, perturbedmuffin contributed to the first-moment work and xor2k filed a separate reduction. [Earlier contributions and attribution](QuadraticExcessFirstMoment.md) · [PARI number-field routines](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html)
