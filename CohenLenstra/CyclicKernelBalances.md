# Which cyclic extensions determine the whole class-group distribution?

One comparison for each nontrivial finite abelian $p$-group determines every group frequency up to a single normalization. At three, the Davenport–Heilbronn theorem supplies that normalization. Every degree is needed for this method. For any prescribed cutoff $D$, there are probability laws on finite abelian $p$-groups that pass **every** marked comparison of degrees $p,p^2,\ldots,p^D$, have the correct trivial-group probability, and give a wrong frequency at order $p^{D+1}$. The comparison limits for actual imaginary quadratic fields remain open. [Left to Solve conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Exact checks](check-cyclic-kernel-balances.py)

## What to count

Fix an odd prime $p$. At each negative fundamental discriminant in the problem, let $A$ be the $p$-part of the quadratic class group. For a finite abelian $p$-group $B$ and $d\ge1$, write $N_{d,B}(A)$ for the number of surjections $A\twoheadrightarrow C_{p^d}$ whose kernel is isomorphic to $B$. The count vanishes unless $|A|=p^d|B|$. One unramified cyclic extension of degree $p^d$ contributes $\varphi(p^d)$ surjections. The kernel is the Galois group of the maximal unramified abelian $p$-extension of the quadratic field over this intermediate field. [Artin reciprocity in Milne's class field theory notes](https://www.jmilne.org/math/CourseNotes/cft.html)

Let $P_X(B)$ be the fraction of the quadratic fields with $A\simeq B$ through cutoff $X$. Average $N_{d,B}$ over **all** those quadratic fields, including zero contributions. For the partition $\lambda=(d,\beta_1,\ldots,\beta_s)$ of each positive integer, take $B=\prod_i C_{p^{\beta_i}}$. Thus $d\ge\beta_1$ when the tail is nonempty. The proposed arithmetic comparisons are

$$\mathbb E_X N_{d,B}(A)-P_X(B)\longrightarrow 0.$$

The right side counts ordinary quadratic fields with a strictly smaller class group. For example, a map with trivial kernel must be an isomorphism, so $\varphi(p^d)P_X(C_{p^d})-P_X(1)\to0$ is the comparison for a cyclic target. For fixed $d,B$ the statistic is bounded, since only groups of one order contribute.

To prove these tests suffice, first fix the order $p^k$ and arrange group types by decreasing largest cyclic factor. Groups of exponent less than $p^d$ admit no map onto $C_{p^d}$. If the exponent equals $p^d$, any surjection onto $C_{p^d}$ splits. A lift of a generator already has order $p^d$ and generates a complement to the kernel. Therefore, in this exponent block, only $C_{p^d}\times B$ can contribute to its row. In that group the diagonal entry is $p^k-p^{k-m}$, where $m$ counts the factors of largest size. This follows by subtracting the number of characters of order at most $p^{d-1}$ from the number of all characters. The positive diagonal makes the matrix invertible by successive substitution.

Lean verifies the section of the quotient map, the direct-product decomposition, and the zero entries within an exponent block. A fourth lemma checks the finite averaging inequality used below to select a residual type with a deficit. The four declarations passed Lean 4.33.1 with only the three standard axioms. [Checked Lean declarations](CyclicKernelBalances.lean)

The classical abelian extension count gives $\sum_A N_{d,B}(A)/|\operatorname{Aut}A|=1/|\operatorname{Aut}B|$. With both endpoints fixed the extensions lie in $\operatorname{Ext}^1(C_{p^d},B)=B/p^dB$. The automorphisms fixing the endpoints form $B[p^d]$. Multiplication by $p^d$ shows these two finite groups have the same size. Counting by the middle group and forgetting the identification of its kernel gives the formula. Induction in $k$, followed by the triangular calculation at that order, now gives

$$P_X(A)-\frac{P_X(1)}{|\operatorname{Aut} A|}\longrightarrow0$$

for every fixed type. The converse follows from the same finite sum. [Extension count with both endpoints fixed](ProperQuotientCounts.md#exactly-how-much-the-smaller-tests-distinguish) · [Riedtmann's formula in Hubery, Proposition 2.3](https://www.math.uni-bielefeld.de/~hubery/pdf-files/RHAlg.pdf)

Write $w_0=\prod_{i\ge1}(1-p^{-i})$. At any odd prime a tightness assumption on $|A|$, or $\liminf P_X(1)\ge w_0$, suffices for $P_X(1)\to w_0$. Tightness means that the fraction of groups above a fixed order can be made arbitrarily small uniformly for all sufficiently large cutoffs. At three the known mean number of surjections to $C_3$ is one. On any subsequence where $P_X(1)\to c w_0$, the finite-type limits give $0\le c\le1$ by Hall's mass formula. In the Cohen–Lenstra model the mean of this same statistic is one, by summing the extension formula over all $B$. Outside any finite list containing the trivial group, a group has at least $p-1$ such maps. Apply that lower bound to the omitted groups, take the cutoff limit and then enlarge the finite list. This gives $1\ge c+(p-1)(1-c)$, hence $c=1$. This argument applies at any odd prime for which the corresponding mean has upper limit at most one. [Davenport–Heilbronn theorem in Bhargava, Shankar and Tsimerman](https://www.math.toronto.edu/~ila/BST.pdf) · [Hall's mass formula](https://arxiv.org/pdf/1510.04387)

## A check at order 27

At $p=3$, count each surjection to the indicated cyclic group separately. These are all the rows for order 27. Each entry in the middle three columns counts maps from **one** indicated group.

| Quotient and kernel | $C_{27}$ | $C_9\times C_3$ | $C_3^3$ | Total marked maps through 100,000 | Quadratic fields with the kernel type |
|---|---:|---:|---:|---:|---:|
| $C_{27}$, trivial | 18 | 0 | 0 | 14,040 | 18,892 |
| $C_9$, $C_3$ | 6 | 18 | 0 | 5,544 | 7,747 |
| $C_3$, $C_3^2$ | 0 | 2 | 26 | 96 | 156 |

There are 30,392 quadratic fields in the denominator. Successive substitution recovers $780,48,0$ fields of the three order-27 types. For instance the first row gives $14,040/18=780$, and the second gives $(5,544-6\cdot780)/18=48$. The last two columns are finite observations. The open comparison asks for their difference divided by the full field count to tend to zero. [Certified PARI census and reproduction instructions](ProperQuotientCounts.md) · [Independent cubic census](MinimalQuotientTests.md#an-example-that-only-needs-cubic-fields)

## Reading higher degrees from the first extension layer

All the higher-degree counts can also be read from the degree-$p$ extensions with one extra mark. For each index-$p$ subgroup $K\le A$, lift a generator of $A/K$ to $x\in A$ and retain the line spanned by $z_K=px\bmod pK$ in $K/pK$. Allow the zero subspace. Another lift adds a multiple of $pK$ and another generator rescales the line. For $d\ge2$,

$$N_{d,B}(A)=p\sum_{[A:K]=p}
 \#\{h:K\twoheadrightarrow C_{p^{d-1}}:\ker h\simeq B,\quad h(z_K)\ne0\bmod p\}.$$

Indeed put $J=\ker h$. The group $A/J$ contains $K/J\simeq C_{p^{d-1}}$. It is cyclic of order $p^d$ precisely when $px$ generates $K/J$. This is exactly the displayed test. Each cyclic $A/J$ has a unique subgroup of index $p$. It gives $\varphi(p^d)$ maps from $A$, and its kernel inside $K$ gives $\varphi(p^{d-1})$ choices for $h$. Their ratio is $p$.

At three the previously certified cubic and sextic computations illustrate the distinction. For $D=-527$, $K=C_3$ and the mark spans $K/3K$. Its two nonzero characters give $3\cdot2=6$ maps to $C_9$ with trivial kernel. At $D=-4027$, all four kernels are again $C_3$, but each mark vanishes. There are zero such maps. In arithmetic the ideal norm from the cyclic layer identifies the residual group; a prime with generating Frobenius supplies the mark. The formula only uses whether that line lies in the reduction of a character's kernel. [Certified fields, norm and choice of prime](CubicClassDescent.md#what-a-single-cubic-field-tells-us)

To reproduce all counts in group coordinates, a degree-$p$ character whose shortest nonzero coordinate has length $\ell$ shortens that cyclic factor by one in its kernel. A change of generators makes the lifted generator the removed pivot, so its mark is the shortened generator when $\ell>1$, and zero when $\ell=1$. There are $(p^{r_\ell}-p^{r_{\ell+1}})/(p-1)$ such index-$p$ subgroups, with $r_j$ the number of factors of length at least $j$. The script reconstructs every higher-degree row of all 552 tested groups in this way.

I applied the formula separately to a census of 1,062 certified cubic fields and their sextic closures through absolute discriminant 10,000. The seven observed combinations of kernel type and mark height sufficed. Direct evaluation of every character of the class groups of all 3,043 quadratic fields gave exactly the same six positive higher-degree counts.

| Cyclic quotient | Trivial kernel | Kernel $C_3$ | Kernel $C_9$ | Total |
|---|---:|---:|---:|---:|
| $C_9$ | 1,386 | 246 | 42 | 1,674 |
| $C_{27}$ | 630 | 126 | 0 | 756 |
| $C_{81}$ | 378 | 0 | 0 | 378 |

The PARI program prints the seven mark counts and the field histogram independently. Pass its saved standard output to the Python script with the option `--cubic-marks`. [PARI census](check-cubic-descent.gp) · [Reconstruction and exact comparisons](check-cyclic-kernel-balances.py)

## A consequence for actual imaginary quadratic fields

At every sufficiently large cutoff $X$, at least one residual 3-group $B$ has a deficit

$$P_X(B)-\mathbb E_X N_{1,B}(A)
 \ \gg\ X^{-1/6}\exp\!\left(-\frac{\pi}{\sqrt{3\log3}}\sqrt{\log X}\right).$$

The group can vary with $X$. The bound tends to zero. At 100,000 the ordinary sample has 30,392 fields, and there are 24,284 labelled cubic maps. The total deficit in counts is 6,108 across ten observed types. The largest deficit occurs at the trivial kernel. There are 18,892 fields with trivial 3-part and 15,494 marked maps with trivial kernel, a difference of 3,398. [Reproduction script](check-cyclic-kernel-balances.py)

To prove the bound, sum the signed deficit over all $B$. Each nonzero cubic character is counted exactly once. The answer is $2-\mathbb E_X|A[3]|$, which is asymptotic to $bX^{-1/6}$ with $b>0$ by Bhargava, Taniguchi and Thorne's secondary term. Positive deficits occur only at ordinary types present in the field sample. The number of these types admits a uniform upper bound. Every ideal class has an ideal of norm at most $y=(2/\pi)\sqrt X$ by Minkowski's theorem. There are at most $\tau(n)$ ideals of norm $n$ in a quadratic field, where $\tau$ counts positive divisors. Thus $h\le\sum_{n\le y}\tau(n)\le y(1+\log y)$ for $y\ge1$. The largest possible order exponent of a 3-part is at most $K=(\log X)/(2\log3)+O(\log\log X)$. [Secondary term, Theorem 1.2](https://arxiv.org/pdf/2107.12819) · [Sign and normalization for this field denominator](SecondaryRankDeficit.md#what-the-known-arithmetic-mean-implies) · [Milne on the Minkowski bound](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

The number of partitions of all integers through $K$ is at most $\exp(\pi\sqrt{2K/3})$. For $t>0$, bound this number by $e^{tK}\prod_{j\ge1}(1-e^{-tj})^{-1}$. The logarithm of the product is $\sum_{\ell\ge1}1/(\ell(e^{t\ell}-1))\le\pi^2/(6t)$. Choose $t=\pi/\sqrt{6K}$. Dividing the positive total deficit by this bound gives the displayed result. If the kernel types are grouped only by order, there are at most $1+\lfloor K\rfloor$ bins. At least one order then has deficit $\gg X^{-1/6}/\log X$. Proving convergence for any named residual type still requires arithmetic information.

## Why a finite ceiling on the cyclic degree loses information

Fix any prime $p$ and any $D\ge1$. There is a probability law $P$ on finite abelian $p$-groups with these properties.

1. $P(1)=w_0$. In fact $P(A)=w_0/|\operatorname{Aut} A|$ for every $|A|\le p^D$.
2. For **every** residual type $B$ and $1\le d\le D$, $\mathbb E_P N_{d,B}(A)=P(B)$. This also fixes all the unconditioned cyclic surjection means through degree $p^D$ at one.
3. The next cyclic group has $P(C_{p^{D+1}})\ne w_0/\varphi(p^{D+1})$.

Here is a construction. Start with $F=\mathbb Z^n$ and its coordinate subgroups $F_i=\mathbb Z^i$. For each sublattice $L$ of $p$-power index put $p^{a_1+\cdots+a_i}=[F_i:F_i\cap L]$. Choose numbers $0<\alpha_i<1$, set $w_i=\alpha_i p^{-(n-i)}$, and give $L$ weight $\prod_i w_i^{a_i}$. Write $f_n(A)$ for the sum of the weights with $F/L\simeq A$. In upper triangular column Hermite normal form there are $p^{\sum_i(n-i)a_i}$ lattices with the specified exponents. The total over all lattices is $\prod_{i\le n}(1-\alpha_i)^{-1}$. After normalization the $a_i$ are independent with probabilities $(1-\alpha_i)\alpha_i^{a}$ for $a=0,1,\ldots$.

Count pairs consisting of $L$ and a surjection $F/L\to C_{p^d}$ with kernel $B$. Alternatively first choose the surjection out of $F$, with kernel $K$, and then $L\le K$ with $K/L\simeq B$. A triangular Hermite basis identifies $F_i$ with $K\cap F_i$ under $F\cong K$. Its first $i$ columns give a basis of $K\cap F_i$. Thus the coordinate index exponents add along the two inclusions, and the weights multiply. The two counts give

$$\sum_A f_n(A)N_{d,B}(A)=e_{d,n} f_n(B),\qquad
e_{d,n}=\sum_{g:F\twoheadrightarrow C_{p^d}} \operatorname{weight}(\ker g).$$

For a labelled map $g$, let $p^{m_i}$ be the order of its image on the first $i$ generators, with $m_0=0$, $m_n=d$. Its kernel exponents are $a_i=m_i-m_{i-1}$. At step $i$ there are $p^{m_{i-1}}$ choices when $a_i=0$, and $p^{m_{i-1}}\varphi(p^{a_i})$ when $a_i>0$. Multiplying accounts for the factor $p^{\sum_i(n-i)a_i}$ in the coordinate weights. Consequently, as a power series at zero,

$$E_n(z)=\sum_{d\ge0} e_{d,n}z^d
       =\prod_{i=1}^n\frac{1-\alpha_i z}{1-p\alpha_i z}.$$

For an infinite summable sequence with $0<\alpha_i<1$, the normalized laws have $\mathbb E(\log_p|A|)=\sum_{i\le n}\alpha_i/(1-\alpha_i)$ uniformly bounded. Hence they are tight, and a diagonal subsequence has a probability law $P$ as its pointwise limit. Its trivial mass is $\prod_i(1-\alpha_i)>0$. Each fixed $(d,B)$ involves only the finitely many types of order $p^d|B|$, so its equality passes to this limit. The coefficient limits $e_d$ are those of the infinite product. Summability guarantees convergence in a neighborhood of zero.

For $\alpha_i=p^{-i}$ the product telescopes to $1/(1-z)$, giving $e_d=1$ for every $d$. To change the first untested coefficient, let $n=D+2$ and

$$P_0(t)=\prod_{i=1}^{n}(t-p^{-i}),\qquad
P_\epsilon(t)=P_0(t)+\epsilon(t-1).$$

Replace only the first $n$ parameters by the roots of $P_\epsilon$. For small rational $\epsilon>0$, alternating signs between the original distinct roots, and at zero and one, give $n$ distinct roots strictly between zero and one. The value at one stays fixed, preserving the trivial probability. The reciprocal polynomial $\prod_{i\le n}(1-\alpha_i z)$ changes by $\epsilon z^{D+1}(1-z)$. In the denominator its argument is $pz$. The infinite product therefore has $e_d=1$ for $d\le D$ and $e_{D+1}=1-(p^{D+1}-1)\epsilon$. The trivial-kernel row gives property 3. The triangular induction gives property 1 at all smaller orders. Positivity comes from the lattice construction.

For a numerical example with an *exact* discrepancy, take $p=3$, $D=1$, $\epsilon=1/10,000$. The cubic polynomial has alternating signs at $0,1/16,1/5,1/2$. All marked cubic comparisons hold, for every possible kernel, and the trivial mass is correct. The probability of $C_9$ is $(1249/1250)\,w_0/6$. This is a counterexample to inferring the next degree from the lower-degree comparisons for an arbitrary group law. It makes no assertion that any number-field family realizes that law.

Syxtek (@Atlascassiel), with Codex, derived this comparison list and the perturbation argument in this work. The generating product is the classical one-row Hall–Littlewood generating function with variables $p\alpha_i$ and parameter $p^{-1}$. Macdonald gives the symmetric-function identity. Van Peski develops Hall–Littlewood distributions for $p$-adic matrix models. The lattice argument above derives the factor used here directly. The finite checks cover 552 group types, 1,136 marked Hall sums, 41 groups by direct evaluation of all characters, 13,460 integer lattices, 84 weighted equalities and 32 exact perturbations. All five nonempty positive-order histograms in the certified census were recovered. The new bounded-degree obstruction has a written proof and exact computational checks. [Macdonald, Chapter III](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf) · [Van Peski](https://arxiv.org/abs/2112.02147) · [Reproduction script](check-cyclic-kernel-balances.py)
