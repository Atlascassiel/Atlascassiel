# The first 3-class moment survives a balanced change of primes

Choose distinct odd primes different from three. At $a$ of them, all congruent to one modulo three, add a factor to the conductor of an imaginary quadratic order. Invert the other $b$ primes. Among fields in which all these primes split, the mean number of ideal classes killed by three in the resulting Picard group tends to

$$1+3^{a-b}.$$

In particular, changing the order at a prime and inverting another preserves the original limiting mean of two. The difference at the next order can have **either sign**. Through absolute discriminant 400,000 the pair $(7,5)$ decreased the total by 536, whereas $(19,37)$ increased it by 766. Here each ordered pair gives the conductor prime first. This proves one statistic of the proposed two-prime invariance over the actual fields. The invariance of each group-type frequency remains open. [Two-prime criterion](RingPrimeChanges.md) · [Bhargava–Taniguchi–Thorne, Theorem 1.3 and Table 1](https://arxiv.org/pdf/2107.12819)

## Counting the changed group by cubic fields

Write $L$ for the set of conductor primes, $Q$ for the inverted primes, and $f=\prod_{\ell\in L}\ell$. For a negative fundamental discriminant $D<-4$ in the specified split family, put $K=\mathbf Q(\sqrt D)$ and $\mathcal O_f=\mathbf Z+f\mathcal O_K$. Write $T$ for the size of $\mathrm{Cl}(K)[3]$, and $T'$ for the size of $\operatorname{Pic}(\mathcal O_f[1/\prod_{q\in Q}q])[3]$. These sizes also count the homomorphisms of the respective groups to $C_3$.

A nontrivial cubic character and its inverse give one cubic field. For $T'-1$, the fields have discriminant $Dc^2$ for a divisor $c$ of $f$. A prime dividing $c$ is totally ramified in the cubic field. The primes dividing $f/c$ are unramified and of type $(111)$ or $(3)$, because they split in $K$. At every inverted prime the cubic field must split completely. Indeed inverting the prime kills its ideal class, so its Frobenius character is trivial. Conversely all these cubic fields give the desired pairs of characters. At a conductor prime, tame total ramification gives precisely a conductor exponent of one, and $\ell\equiv1\bmod3$ makes its quadratic resolvent split locally. Excluding total ramification everywhere else enforces a fundamental quadratic discriminant after dividing by $c^2$. This is the ring class version of the Hasse correspondence. [Bhargava–Varma on orders](https://arxiv.org/pdf/1401.5875) · [Varma on ray characters and discriminants](https://arxiv.org/pdf/1609.02292) · [Klagsbrun on inverted primes](https://arxiv.org/pdf/1701.02834)

Start with the two local splitting types $(111)$ and $(3)$ appropriate to the original cubic count at each chosen prime. Their leading masses, after removing a common factor, are $1/6$ and $1/3$. For a conductor prime the additional totally ramified mass is $1/\ell^2$, and its cubic discriminant cutoff is $X\ell^2$ instead of $X$. The net multiplier is $(1/2+1)/(1/2)=3$. An inverted prime keeps only the mass $1/6$, giving multiplier $1/3$. The local factors multiply. The original mean number of nontrivial characters tends to one on this split family by the local Davenport–Heilbronn theorem. Adding the trivial character proves the formula above.

## The signed difference for fixed primes

Let $\mathcal D_{L,Q}(X)$ be the selected fields. Let $B_{L,Q}<0$ denote the secondary coefficient in the sum of $T-1$ over those fields. For equal numbers of conductor and inverted primes the leading terms cancel, and

$$
\sum_{D\in\mathcal D_{L,Q}(X)}(T'-T)=B_{L,Q}
\left(3^{-|Q|}\prod_{s\in L\cup Q} F(s)-1\right)X^{5/6}
+O_{L,Q,\epsilon}(X^{2/3+\epsilon}),\qquad
F(s)=\frac{(1+s^{-1/3})^2}{1+s^{-2/3}}.
$$

To verify the multiplier, write $z=s^{-1/3}$. After a common positive factor is removed, the secondary masses of the two unramified types are $A=(1+z)^3/6$ and $B=(1+z^3)/3$. Thus $A+B=(1+z)(1+z^2)/2$. A conductor prime adds secondary mass $(1+z)/s^2$, multiplied by $s^{5/3}$ because of its larger discriminant cutoff. The resulting ratio is $(A+B+z(1+z))/(A+B)=F(s)$. An inverted prime gives $A/(A+B)=F(s)/3$. The unrestricted negative-discriminant secondary coefficient is negative since $\zeta(1/3)<0$ and the other factors are positive. All fixed local secondary masses in the original count are positive. [Local secondary terms and their error constants](https://arxiv.org/pdf/2107.12819) · [Lean identities](PrimeChangeMoments.lean)

For $(7,5)$ the multiplier is $1.1361035\ldots$, so the changed total is eventually smaller. For $(19,37)$ the multiplier is $0.8565643\ldots$, so it is eventually larger. The signs can also be checked with rational intervals by cubing bounds for the four real cube roots. At the smaller cutoff 10,000 the first pair still had a positive difference of 22. The asymptotic does not supply a numerical cutoff for the sign.

## Two growing primes

There is a uniform version for one pair. Let $\ell,q\to\infty$ with $\ell\equiv1\bmod3$, distinct and $\ell^2q\le X^{1/4-\delta}$ for some fixed $\delta>0$. Let $B_0<0$ be the secondary coefficient of the unrestricted sum of $T-1$. Then

$$
\sum_{\substack{|D|\le X\\\ell,q\ {\rm split}}}(T'-T)
\ \sim\ -\frac{B_0}{6}X^{5/6}.
$$

For the unramified conductor term, Theorem 1.3 gives error $O_\epsilon(X^{2/3+\epsilon}(\ell q)^{2/3})$. For the totally ramified term its local error factor is one. At cutoff $X\ell^2$ the error is $O_\epsilon((X\ell^2)^{2/3+\epsilon}q^{2/3})$. The displayed range makes both errors $o(X^{5/6})$ by taking $\epsilon$ small in terms of $\delta$. In $B_{\ell,q}/B_0$ each split secondary factor is divided by the secondary mass excluding total ramification. This ratio tends to $1/2$ at each prime, by Table 1. Meanwhile $F(\ell)F(q)/3\to1/3$. Their product in the signed difference gives $(1/4)(1/3-1)=-1/6$. The original secondary coefficient is $B_0=-2\sqrt3\,b$ in the notation of my mirror calculation. [Normalization and Euler product for $b$](ReflectionWeights.md)

## Reproducing the field counts

I computed each ordinary class group with a PARI certificate. I used the ray class group modulo cubes, killed the rational residue generators to obtain the ring class group, and killed a prime over each inverted prime. Independently I enumerated the cubic fields with the permitted discriminants and checked complete splitting by prime decomposition.

| Conductor primes | Inverted primes | Cutoff | Eligible fields | Original torsion total | Changed torsion total |
|:---|:---|---:|---:|---:|---:|
| 7 | 5 | 10,000 | 560 | 940 | 962 |
| 19 | 37 | 10,000 | 708 | 1,220 | 1,244 |
| 7, 13 | 5, 11 | 1,200 | 14 | 24 | 18 |
| 7 | none | 10,000 | 1,333 | 2,295 | 4,635 |
| none | 5 | 10,000 | 1,266 | 2,126 | 1,436 |
| 7 | 5 | 400,000 | 22,178 | 41,060 | 40,524 |
| 19 | 37 | 400,000 | 28,130 | 51,950 | 52,716 |

The separate cubic-field calculation agreed in all 257 comparisons across these five prime specifications. For the larger counts run the same program with the cutoff in the corresponding fixed-prime census calls changed to 400,000. The last argument controls how far to repeat the cubic-field enumeration. [Exact arithmetic](check-ring-prime-changes.gp)

Syxtek (GitHub **Atlascassiel**), with Codex. Bhargava and Varma studied 3-torsion of quadratic orders. Varma computed secondary terms for fixed ray conductors, and Klagsbrun treated inverted primes. I use their correspondences and the local counting theorem of Bhargava, Taniguchi and Thorne for the combined changes, their signed comparison and the growing-prime estimate.
