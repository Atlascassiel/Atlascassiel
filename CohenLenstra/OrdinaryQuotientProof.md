# From ordinary quotient counts to a group frequency

Write $s(A,H)$ for the number of surjective homomorphisms from $A$ to $H$. An ordinary moment is the mean of $s(\mathrm{Cl}_D,H)$ over the imaginary quadratic fields in the problem. The arithmetic prediction is that this mean tends to one for each fixed finite abelian $p$-group $H$. I separated this question from a finite-group calculation that explains how the predicted frequency follows. The use of surjection moments for this purpose comes from Cohen–Lenstra, Melanie Matchett Wood and Will Sawin. [Wood, Proposition 5.6](https://people.math.harvard.edu/~mmwood/Publications/ArithStats.pdf) · [Sawin, Lemma 3.4](https://arxiv.org/html/2006.04934)

## How to construct the finite bounds

Fix an odd prime $p$, a target $G$, and an error allowance $\epsilon>0$. Let $A$ be any finite abelian group and $P$ its Sylow $p$-subgroup. Every map from $A$ to a $p$-group kills the factors of order prime to $p$. Restriction therefore identifies its surjections with those from $P$. The construction below uses the same targets and coefficients for every $A$.

1. For each $f:P\twoheadrightarrow G$, put $t_f=|(\ker f)[p]|$. The kernel sieve gives an upper bound on the isomorphism count at even degree $m$ and a lower bound at odd degree. The degree-$m$ bound is $\sum_{k=0}^m c_k \sum_f F_k(t_f)$, where $c_k=(-1)^k/\prod_{j=1}^k(p^j-1)$ and $F_k(t)=\prod_{j=0}^{k-1}(t-p^j)$. Divide by $|\operatorname{Aut}G|$ to bound the indicator that $P$ is isomorphic to $G$. [Lean sieve](KernelSieve.lean) · [Expansion](SurjectionMoments.lean)
2. Write $E_k=(C_p)^k$. Then $F_k(t_f)=s(\ker f,E_k)$. I checked this identity in Lean, including degrees larger than the rank. For the induction step, start with an onto map to $B$ and append a character to $C_p$. The resulting map is onto $B\times C_p$ exactly when the character is nontrivial on the first map's kernel. The excluded characters correspond one-to-one to maps $B\to C_p$. This yields $s(A,B\times C_p)=s(A,B)(|\operatorname{Hom}(A,C_p)|-|\operatorname{Hom}(B,C_p)|)$ whenever an onto map to $B$ exists. If there is none, both counts of onto maps vanish. [Lean proof](ElementaryQuotients.lean)
3. To express $\sum_f s(\ker f,E_k)$ using ordinary counts, fix a decomposition $G=\prod_{i=1}^r C_{p^{a_i}}$, with every $a_i\ge1$. Consider an abelian extension $0\to E_k\to H\to G\to0$ with endpoints fixed. Choose lifts $x_i$ of the cyclic generators. The vectors $p^{a_i}x_i\in E_k$ determine its class. Replacing a lift adds a vector killed by $p$, so the relation vectors stay fixed. Conversely, adjoining commuting generators with the specified relation vectors gives an extension. Reducing each generator coefficient modulo $p^{a_i}$ gives a unique normal form with a remainder in $E_k$. There are $p^{kr}$ choices of relation vectors. Every extension has $p^{kr}$ automorphisms fixing both endpoints, obtained by independently translating the $r$ lifts by elements of $E_k$.
4. Each pair $f:P\twoheadrightarrow G$, $b:\ker f\twoheadrightarrow E_k$ produces the extension $H=P/\ker b$ with identified endpoints. In a fixed representative extension, exactly $p^{kr}$ quotient maps realize a given such pair. Choosing one identification leaves precisely the automorphisms fixing the endpoints. Hence

   $$\sum_f s(\ker f,E_k)=p^{-kr}\sum_{\text{relation vectors}}s(A,H).$$

   This is the abelian case of Sawin's extension-counting lemma. The coefficients on the right sum to one, even when several vectors produce isomorphic groups. I proved in Lean that the automorphisms of an abelian extension fixing both endpoints correspond exactly to maps from the quotient to the kernel. Given such a map $h$ and the quotient map $q$, the corresponding automorphism sends $x$ to $x\,h(q(x))$ in multiplicative notation. I checked the full counting formula by directly enumerating maps in eleven finite examples. [Lean equivalence](ExtensionAutomorphisms.lean) · [Sawin, Lemma 3.4](https://arxiv.org/html/2006.04934) · [Finite checks](check-extension-count.py)

5. The coefficients of the ordinary counts in a degree-$m$ bound now sum to $\sum_{k=0}^m c_k/|\operatorname{Aut}G|$. Euler's product gives the limit $C_p/|\operatorname{Aut}G|$. Choose an even and an odd cutoff large enough to put both sums within $\epsilon$ of that weight. Combine both finite lists of target groups, giving unused entries coefficient zero. The bounds hold pointwise for every $A$. Since the arithmetic hypothesis gives mean one for each ordinary count in either finite list, their limiting means are just the sums of the coefficients. Squeezing proves the asserted frequency. [Lean verification of Euler's limit](EulerMass.lean)

I proved this entire construction in Lean. Each marked pair gives a quotient with the prescribed kernel and quotient group. The relation vectors classify these extensions with both ends fixed. Counting the quotient maps in each class proves the finite averaging identity above for every degree and every target. [Quotient realizing a pair](ExtensionRealization.lean) · [Classified extensions](ClassifiedExtensions.lean) · [Counting quotient maps](ExtensionCount.lean) · [Averaging identity](OrdinaryKernelAverage.lean)

The final theorem constructs both finite lists and proves each bound for every finite abelian source, including sources with elements of order prime to $p$. I assembled the proof into one file whose theorem `OMA.solution` has exactly the type of `R2.H2`. A separate Lean theorem then derives the site's original conjecture from `R2.H1` alone. Proving this remaining mean over the actual quadratic class groups is an open arithmetic problem. [Finite bounds](FiniteOrdinaryBounds.lean) · [Standalone step proof](FiniteBoundsSubmission.lean) · [Exact arithmetic implication](ExactOrdinaryCriterion.lean)

## What the arithmetic input means for groups of prime order

Class field theory identifies an index-$p$ subgroup of $\mathrm{Cl}_D$ with an unramified cyclic degree-$p$ extension of the quadratic field. Conjugation inverts ideal classes. The extension is therefore Galois over the rationals with dihedral group of order $2p$. Its degree-$p$ subfields are conjugate. Each degree-$p$ field counted up to isomorphism accounts for $p-1$ quotient maps, the number of automorphisms of $C_p$. The conductor-discriminant formula gives absolute discriminant $|D|^{(p-1)/2}$ in the unramified case. Thus the first moment for $C_p$ asks for these degree-$p$ fields to number asymptotically $N(X)/(p-1)$ over fundamental $-X\le D<0$. [Klüners on class groups and dihedral extensions](https://arxiv.org/abs/math/0512260) · [Cohen and Thorne, conductor-discriminant formula](https://thornef.github.io/countDLgen-final.pdf)

I counted elements killed by $p$ through binary quadratic forms and separately enumerated the degree-$p$ fields with PARI. The two counts agreed at every quadratic discriminant in each range.

| $p$ | Maximum absolute discriminant | Quadratic fields | Trivial $p$-Sylow | Surjections to $C_p$ | Dihedral fields unramified over the quadratic field |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 10,000 | 3,043 | 2,426 | 2,468 | 617 |
| 7 | 500 | 153 | 140 | 78 | 13 |

The two counts satisfy $2{,}468=4\cdot617$ and $78=6\cdot13$. At $D=-11{,}199$, PARI certifies the class group $C_{20}\times C_5$. It has 24 surjections to $C_5$, with six distinct kernels. Independent quintic enumeration gives six distinct isomorphism types of discriminant $125{,}417{,}601$. The desired asymptotic remains unproved for these primes. [Reproduction script](check-dihedral.gp)

Kohnen and Ono proved an unconditional lower bound for the opposite event, a trivial $p$-Sylow subgroup. For every fixed prime $p>3$ and every $\epsilon>0$, their count for $-X<D<0$ is at least $[2(p-2)/(\sqrt{3}(p-1))-\epsilon]\sqrt X/\log X$ for sufficiently large $X$. Beckwith also proves a lower bound of this order with specified local conditions. The site asks for a count proportional to the total number of quadratic fields, which grows linearly with $X$. The published bound gives infinitely many examples but leaves the requested proportion undetermined. [Kohnen and Ono, Theorem 1](https://uva.theopenscholar.com/files/ken-ono/files/042_8.pdf) · [Beckwith, Corollary 1.2](https://link.springer.com/article/10.1186/s40687-017-0109-x)

## Which arithmetic estimates cyclic quotients would require

Write $T_j(D)=|\mathrm{Cl}_D[p^j]|$. This counts the elements killed by $p^j$, so $T_0(D)=1$. I proved that the number of surjections onto a cyclic group of order $p^j$ is exactly $T_j(D)-T_{j-1}(D)$ for $j\ge1$. A homomorphism that misses part of the cyclic group has image in its unique subgroup of index $p$. Finite abelian duality counts all maps into each of these two cyclic groups. Subtracting gives the formula. [Lean proof at every prime power](CyclicPowers.lean)

It follows that the mean number of surjections tends to one at every cyclic level if and only if the mean of $T_j(D)$ tends to $j+1$ for every $j$. I proved both directions on the exact discriminant sample. For $p=3$, Davenport and Heilbronn supply the first value, 2. The next required mean is 3 for $|\mathrm{Cl}_D[9]|$. Reaching every cyclic target would still leave the arithmetic moments for noncyclic targets. [Exact equivalence in Lean](CyclicFieldMoments.lean) · [Davenport and Heilbronn's mean, Theorem 2](https://www.math.toronto.edu/~ila/BST.pdf)

I computed the four successive quotient counts at each prime through $|D|=10{,}000$. Reduced forms and invariant factors agreed at every field and every level. Each entry below is a total over 3,043 fields.

| Prime | Maps onto $C_p$ | Maps onto $C_{p^2}$ | Maps onto $C_{p^3}$ | Maps onto $C_{p^4}$ |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 2,124 | 1,674 | 756 | 378 |
| 5 | 2,468 | 980 | 0 | 0 |
| 7 | 2,466 | 504 | 0 | 0 |

For example, the 1,674 maps onto $C_9$ have 279 distinct kernels because $C_9$ has six automorphisms. These kernels occur in 275 fields. The mean of $|\mathrm{Cl}_D[9]|$ in this sample is $(3{,}043+2{,}124+1{,}674)/3{,}043=6{,}841/3{,}043$. The finite calculation establishes neither convergence nor a rate. [Reproduction script](check-cyclic-powers.gp)

Two explicit fields show what a count of degree-nine extensions must distinguish. At $D=-199$ the certified class group is $C_9$. At $D=-4027$ it is $C_3\times C_3$. In both cases I constructed the Hilbert class field and found nine conjugate degree-nine subfields of a single isomorphism type. Their discriminants are $199^4=1{,}568{,}239{,}201$ and $4027^4=262{,}982{,}299{,}459{,}441$. The first degree-nine field has one cubic subfield. The second has four. Both examples have the same fourth-power discriminant pattern. The cyclic group contributes to the $C_9$ moment and the product group contributes to the $C_3\times C_3$ moment. [Polynomials and field checks](check-cyclic-powers.gp)

## What the first mixed target counts

For $B=\prod_i C_{p^{j_i}}$, a homomorphism into $B$ consists of one character into each cyclic factor. Finite abelian duality gives exactly $\prod_i|\mathrm{Cl}_D[p^{j_i}]|$ such maps. Every map has a unique image subgroup $S\le B$ and is onto $S$. Summing the surjections over subgroups counts all the maps. Conversely, subtracting the contributions of all proper subgroups and inducting on $|B|$ recovers the surjection count. I formalized both directions after averaging on the site's exact sample. The resulting mixed-moment statement is equivalent to `R2.H1` and implies the original conjecture. [Counting maps by image](HomImageCounts.lean) · [Induction on subgroup order](HomFieldMoments.lean) · [Arithmetic mixed moments](MixedTorsionMoments.lean)

Write $T=|\mathrm{Cl}_D[p]|$, $U=|\mathrm{Cl}_D[p^2]|$. For $C_{p^2}\times C_p$, the number of surjections is $(U-T)(T-p)$. If $T=1$, the first factor vanishes. For $p=3$, divide by $6$ to count cyclic degree-nine quotients from the first factor, and divide the second factor by $2$ to count independent cubic quotients for each of them. Through discriminant 100,000 I counted 522 such pairs over 30,392 fields. There were 58 kernels with quotient $C_9\times C_3$. Each kernel accounts for 9 pairs. The predicted number of pairs is asymptotic to the number of quadratic fields divided by 12. [Counting identity at every prime power](MixedQuotientPairs.lean) · [Independent subgroup enumeration](check-mixed-moments.gp)

At $D=-3299$, the certified class group is $C_9\times C_3$. The three cyclic degree-nine quotients produce three distinct degree-nine fields over the rationals. All three contain the same cubic field, defined by $x^3+2x-11$. There are four cubic fields in total at this discriminant, as verified by independent enumeration. Each nonic therefore contributes three pairs. [Fields and polynomials](check-mixed-moments.gp)

| $p$ | Sum of $T$ | Sum of $U$ | Sum of $T^2$ | Sum of $TU$ | Kernels with quotient $C_{p^2}\times C_p$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 54,676 | 76,954 | 137,800 | 210,898 | 58 |
| 5 | 58,072 | 78,112 | 215,192 | 319,392 | 2 |
| 7 | 57,458 | 70,814 | 248,936 | 342,428 | 0 |

Each row includes all 30,392 fields. The four predicted limiting means are $2,3,p+3,2p+4$, the numbers of subgroups of the corresponding targets. For the mixed target at 3, I also produced an unconditional lower bound of $cX^{1/3}$ for the number of contributing fields. It uses two rational elliptic torsion points and a squarefree-value theorem for a binary sextic. [Arithmetic lower bound and remaining gap](MixedQuadraticFields.md)
