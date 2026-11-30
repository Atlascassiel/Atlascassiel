# Where the three translates of an ideal class reduce

Fix a prime $q\equiv1\bmod12$. Among negative fundamental discriminants $D$ with $q$ inert, give each nonidentity ideal class $t$ killed by three one mark. For each mark, choose an ordinary ideal class $a$ uniformly. Reduce the three CM elliptic curves belonging to $a,at,at^2$ at $q$. Their limiting joint distribution is that of **three independent uniform choices** from the $N=(q-1)/12$ supersingular classes at $q$.

For $q=37$ there are three possible classes. The limiting probability that all three reductions coincide is $1/9$. The probability that exactly two coincide is $2/3$, and the probability that all three differ is $2/9$. The field receives one mark for each of its nonzero classes killed by three. This is an unconditional result for these marks. The original question about unweighted fields of each exact group type remains open. [Joint mixing theorem, Khayutin](https://arxiv.org/pdf/1710.04557) · [Cubic class-group averages with local conditions, Bhargava–Taniguchi–Thorne](https://arxiv.org/pdf/2107.12819)

## A condition that every nonzero odd torsion translate satisfies

Let $H$ be the class group and $t\ne1$ have odd order dividing a fixed integer $n$. If $I$ is any integral ideal representing $t$, write $I^n=(\alpha)$. If $\alpha$ were rational, then $I^n=\overline I^n$. Unique factorization of ideals would give $I=\overline I$, so $t=t^{-1}$. This is impossible for a nonidentity class of odd order. A nonreal quadratic integer has imaginary part of magnitude at least $\sqrt{|D|}/2$. Consequently

$$\mathrm{N}I\ \ge (|D|/4)^{1/n}.$$

The same bound holds for the ratio of any two distinct classes in $H[n]$. This verifies the separation hypothesis on the translating classes in Khayutin's joint mixing theorem. In the notation of his Theorem 1.3, the smallest norm in each such ratio class tends to infinity. The adelic compact-set version used for several translates follows from the same condition. A bounded finite-adelic representative, after clearing bounded local denominators and rational scalars, gives an integral ideal of bounded norm in the ratio class. The conductor is one throughout.

In detail, take the definite rational quaternion algebra of discriminant $q$, right invariance by the local units of a maximal order, and no condition at infinity on our test function. Start with discriminants split at two fixed auxiliary primes with no exceptional Landau–Siegel zero. Khayutin's Theorems 3.2 and 3.9 give invariance of each limiting joining under the images of the norm-one adelic groups in all coordinates independently. For this test space there is no residual character other than the constant. The reduced norm of the local maximal-order units is $\mathbf Z_\ell^\times$ at every finite prime, and the reduced norms of rational quaternion elements include all positive rationals. The quotient of finite ideles by these units and positive rationals is trivial. Thus a function on the ideal classes orthogonal to the constants is also orthogonal to the residual spectrum. Equivalently, averaging independently over these norm-one actions gives the product of the mass measures on the finite class sets. The unit weights all equal one at $q\equiv1\bmod12$, so every class has mass $1/N$. This argument retains the full ideal-class labels on supersingular reductions. [Khayutin, Theorems 3.2 and 3.9 and Corollary 3.3](https://arxiv.org/pdf/1710.04557) · [Quaternion masses and reduced norms](https://jvoight.github.io/quat-book.pdf)

The conclusion is uniform over choices of a fixed number $k$ of distinct translates in $H[n]$ under those two splitting and zero conditions. Otherwise, a sequence of choices contradicting uniformity would itself satisfy the hypotheses by the norm bound. This applies to $1,t,t^2$ for every nonzero $t\in H[3]$.

## Removing the two splitting and zero conditions in the average

The possible exceptional zeros do not require a hypothesis on the fields being counted. For every $\delta>0$ the number of negative fundamental discriminants through $X$ with such a zero is $O_\delta(X^\delta)$. Use the quadratic-character zero-density bound in Jutila's Corollary 2, with height two and a fixed real boundary sufficiently close to one. Its near-one exponent tends to zero. Every exceptional real zero lies to the right of that boundary for sufficiently large conductor. The quadratic class-number formula and $L(1,\chi_D)\ll\log(2|D|)$ give $|H[3]|\le h(D)\ll\sqrt{|D|}\log(2|D|)$. The total number of marks on the excluded fields is $o(X)$, for example with $\delta=1/4$. [Jutila, Corollary 2, including Montgomery's estimate near one](https://www.acadsci.fi/mathematica/1972/no508pp01-10.pdf)

Choose a finite list of auxiliary odd primes other than $q$. Partition the fields by their local behavior there. In any part with two split primes, the joint mixing result applies after the zero exclusion. In any fixed part, the local Davenport–Heilbronn theorem gives mean $|H[3]|=2$ in the limit, also after requiring $q$ inert. Thus the limiting fraction of marks in the parts with fewer than two split primes is their ordinary fraction among the fields. Indeed $|H[3]|-1$ equals the number of nontrivial cubic characters of $H$, by finite abelian duality. Hasse's correspondence gives one cubic field per pair of inverse characters. The cubic local masses for a prescribed split, inert or ramified quadratic discriminant have the same leading proportions as the quadratic fields themselves, after restricting to fundamental discriminants. [Local masses and the imaginary cubic correspondence](https://arxiv.org/pdf/2107.12819)

In a fixed list the local splitting events are independent in the quadratic-field limit, and at a prime $\ell$ the split probability is $\ell/(2(\ell+1))\ge3/8$. The fraction with at most one split prime therefore tends to zero as the list grows. First take the discriminant limit for the fixed list and then enlarge the list. The denominator, the total number of marks, is asymptotic to the number of $q$-inert fields. This proves the joint law above. It also proves that the mean over marks of the **absolute error** in any fixed pattern frequency tends to zero, since errors are uniformly small in the good parts and bounded everywhere else.

## An unconditional limit for the central-value test

Use the integers $W_n$, the pair counts $C_n$, and the class number $h$ from the powered character identity. In each field

$$
 \frac{W_3}{h^2}-(N-1)
 =\sum_{1\ne t\in H[3]}
 \left(\frac Nh\,\#\{a:x(a)=x(at)\}-1\right).
$$

The preceding absolute-error result for pairs implies, over all the $q$-inert fields in discriminant order,

$$
 \mathbb E\left|\frac{W_3}{h^2}-(N-1)\right|\longrightarrow0,\qquad
 \mathbb E(C_3/h)\longrightarrow1+1/N.
$$

The second limit follows by summing the pair-collision probabilities and using the mean number of marks tending to one. This proves a real limit for the actual central-value sums at a **fixed** auxiliary level. The exact Sylow-type test reads divisibility of their integer values. The real limit above leaves those divisibility frequencies undetermined. [Exact central-value identity and divisibility tests](ToricPowerTraces.md)

For any fixed odd $n$, the same proof with equal field weights gives a bounded version without any known mean for $H[n]$. For each field take the maximum pattern error over all ordered lists of $k$ distinct translates in $H[n]$, and set it to zero if no such list exists. Its unweighted mean tends to zero. For a fixed splitting list, the zero and splitting exceptions have small ordinary frequency; the error is always at most one. This statement does not specify how often fields have enough translates to form the list.

## A family in which the whole square of classes occurs

There is also a quantitative existence statement for a fixed odd $m\ge3$. For every sufficiently large prime $q\equiv1\bmod12$ outside the finite set of test primes in my two-class construction, at least $c_{m,q}X^{1/m}/(\log X)^2$ fields through $X$ have the following property. They contain a subgroup $U\cong C_m^2$, and **every** assignment of the $N$ possible supersingular labels to the $m^2$ elements of $U$ occurs as $(x(au))_{u\in U}$ for some $a\in H$. Each field in the claim realizes all assignments, with $a$ allowed to vary.

Use $f_m(t)=t^{2m}-19t^m+1$. It is squarefree modulo every sufficiently large $q$. The Hasse–Weil bound on $y^2=f_m(t)$ shows that some nonzero $t\bmod q$ has $f_m(t)$ a nonzero nonsquare: the quadratic character sum has magnitude at most $2(m-1)\sqrt q+1$, and there are at most $2m$ zeros. Adjoin this ratio to the fixed modulus of the lattice count. The fields are now inert at $q$. Two residue-test primes chosen for any one odd divisor of $m$ split in every field, because the construction imposes nonzero square values of $f_m$ there. The count at fixed $m$ retains the lower bound above. [Lattice count and local tests](UniformOddClasses.md)

Discard fields with an exceptional zero. The zero-density estimate with $\delta<1/m$ removes a negligible number. In every remaining field choose any subgroup supplied by the construction and label its elements by $C_m^2$. The joint mixing theorem applies to the $m^2$ distinct translates at once. On these fields of increasing absolute discriminant, the frequency of each prescribed assignment tends to $N^{-m^2}>0$. There are finitely many assignments for fixed $m,q$. Hence every sufficiently large remaining field realizes all of them. This is an asymptotic existence argument with no practical first-field cutoff.

## Finite check at 37

Through absolute discriminant 400 there are 60 fields where 37 is inert. Fourteen fields supplied 28 nonidentity 3-class marks. Counting all starting classes gave 30 ordered triples with one label, 96 with two labels and 84 with three labels. Giving the starting classes in each field weight $1/h$ produced the respective mark-weighted frequencies $1/15,\ 71/210,\ 25/42$. Their limits are $1/9,\ 2/3,\ 2/9$. For each field I checked the orbit count against the independently summed character periods. [Exact Hilbert class field and orbit calculations](check-toric-power-traces.gp)

I repeated the complete check through 1,000. There were 145 inert fields and 78 marks across 39 fields. The 780 ordered triples split into 114, 444 and 222. With weight $1/h$ on each starting class the frequencies were $398/4095$, $368/819$ and $619/1365$. The mean absolute deviation of $W_3/h^2$ from two was $4766/15225$, compared with $17/50$ through 400. To reproduce the larger run, use the final call `orbit_census(1000,37)`.

Syxtek (GitHub **Atlascassiel**), with Codex. The joint equidistribution theorem is Ilya Khayutin's. The zero-density and local cubic-count theorems are due to the cited authors. I use them with the odd-torsion norm bound and the finite powered trace identity.
