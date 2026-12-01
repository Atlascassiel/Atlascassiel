# What does choosing a quotient tell us about the source rank?

Fix a prime $p$ and a finite abelian group $B$ of order $p^b$ and rank $r$. Here rank means the number of nontrivial cyclic factors. Give each group $A$ of order $p^k$ weight $|\operatorname{Sur}(A,B)|/|\operatorname{Aut} A|$. This counts a group once for each specified surjection to $B$ in the fixed-order Cohen–Lenstra model. After normalization, the rank of $A$ depends only on $r$ and the kernel order $p^{k-b}$. The corresponding frequencies among imaginary quadratic fields remain open. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## An example from actual fields

Choose a cubic field whose negative fundamental discriminant is the discriminant of an imaginary quadratic field with 3-class group of order 27. There is one such choice for a cyclic 3-class group, four for $C_9\times C_3$ and thirteen for $C_3^3$. Each cubic field corresponds to one subgroup of index three. The quotient is $C_3$ and its kernel has order nine. Counting labelled surjections multiplies each count by the same number, two. Through absolute discriminant ten million the census gives the following counts. [Hasse's correspondence as used by Bhargava, Shankar and Tsimerman](https://www.math.toronto.edu/~ila/BST.pdf) · [Discriminant and cubic census](MinimalQuotientTests.md#an-example-that-only-needs-cubic-fields)

| Rank of the quadratic 3-class group | Cubic fields | Share among 134,344 observed | Predicted limiting share |
|---:|---:|---:|---:|
| 1 | 90,918 | 90,918 / 134,344 | 16/27 |
| 2 | 43,244 | 43,244 / 134,344 | 32/81 |
| 3 | 182 | 182 / 134,344 | 1/81 |

For example, the fourteen quadratic fields with elementary 3-class group supply $14\cdot13=182$ cubic fields. The denominator here counts cubic fields. The original census also counted 101,743 quadratic fields in the order-27 slice.

## A finite counting proof of the model identity

Write $s(A,B)=|\operatorname{Sur}(A,B)|$, $m_h=p^{-h}\prod_{i=1}^h(1-p^{-i})^{-1}$, and $E_t(z)=\prod_{i=0}^{t-1}(1-p^i z)$. An empty product equals one. For $0\le b\le k$ put $h=k-b$. Summing once per isomorphism class of $A$ gives

$$
\sum_{|A|=p^k}\frac{s(A,B)}{|\operatorname{Aut} A|}E_{\operatorname{rank}A}(z)
=m_h E_r(z)\prod_{j=0}^{h-1}(1-p^{-j}z).
$$

Take $z=p^{-n}$ and count chains of sublattices $L\subseteq M\subseteq\mathbb Z^n$ with $[\mathbb Z^n:L]=p^k$ and $\mathbb Z^n/M\cong B$. There are $|A|^n E_{\operatorname{rank}A}(p^{-n})$ generating $n$-tuples of $A$. Reduction modulo $pA$ sends uniform elements to uniform vectors, and a tuple generates $A$ if its images span $A/pA$. Counting independent rows of the resulting matrix gives the product. Division by $|\operatorname{Aut}A|$ counts sublattices with quotient of type $A$.

Count $L$ first. For a fixed $L$ with quotient $A$ there are $s(A,B)/|\operatorname{Aut}B|$ choices for $M$. Counting $M$ first gives $p^{bn}E_r(p^{-n})/|\operatorname{Aut}B|$ choices. Each $M$ is a free lattice of rank $n$, so the number of possible $L$ inside it is the number of index-$p^h$ sublattices of $\mathbb Z^n$. In column Hermite normal form the diagonal has entries $p^{e_i}$ with $\sum e_i=h$. There are $\prod_{i=1}^n p^{(n-i)e_i}$ choices above the diagonal. Summing gives the coefficient of $x^h$ in $\prod_{j=0}^{n-1}(1-p^jx)^{-1}$. The finite Gaussian binomial identity gives $\prod_{i=1}^{h}(p^{n+i-1}-1)/(p^i-1)$ for this coefficient. Dividing by $p^{hn}$ gives $m_h\prod_{j=0}^{h-1}(1-p^{-j}p^{-n})$. Cancelling $p^{kn}/|\operatorname{Aut}B|$ proves the displayed identity at $p^{-n}$. Both sides have degree at most $k$, so the $k+1$ distinct choices $n=0,\ldots,k$ suffice. [Chinta, Kaplan and Koplewitz on integer sublattices](https://arxiv.org/abs/1708.08547)

The constant term gives $\sum_{|A|=p^k}s(A,B)/|\operatorname{Aut}A|=m_{k-b}$. Taking $B=1$ gives the total mass $m_k$ at order $p^k$. The conditional mean $m_{k-b}/m_k$ is the model input required by the proposed proper-quotient reduction. The polynomial also follows by taking a fixed-order coefficient in the finite-rank moment formula of Fulman and Kaplan. [Fulman and Kaplan, Theorem 5.3](https://arxiv.org/pdf/1803.03722#page=14) · [Exact reduction and hypotheses](ProperQuotientReduction.lean)

## Reading off the ranks

Start with excess rank $s=0$ and put $q=1/p$. For $j=0,\ldots,h-1$, increase $s$ by one with probability $q^{r+j+s}$, and leave it unchanged with probability $1-q^{r+j+s}$. The final source rank has the same model distribution as $r+s$.

To verify this rule, divide the polynomial identity by $m_hE_r(z)$ and put $y=p^r z$. A source mapping onto $B$ has rank at least $r$, so the left side becomes a mixture of the basis polynomials $E_s(y)$. The coefficient of $E_s(y)$ is the normalized mass of source rank $r+s$. The right side is $\prod_{j=0}^{h-1}(1-q^{r+j}y)$. Multiplication by the next factor gives

$$
(1-q^{r+j}y)E_s(y)
=(1-q^{r+j+s})E_s(y)+q^{r+j+s}E_{s+1}(y).
$$

Equating coefficients gives the probability update. Its solution at step $h$ is

$$
\Pr(s)=
{h\brack s}_q\, q^{s(r+s-1)}
\prod_{j=s}^{h-1}(1-q^{r+j}),\qquad
{h\brack s}_q=\prod_{i=0}^{s-1}\frac{1-q^{h-i}}{1-q^{s-i}}.
$$

Substitution in the recurrence with initial mass one at zero verifies the formula. In the cubic example $r=1$, $h=2$ and $q=1/3$. The mass at $s=0$ is $(1-1/3)(1-1/9)=16/27$. The mass at $s=2$ is $(1/3)(1/27)=1/81$. Their complement is $32/81$.

## The complete Lean step

The official local checker accepted `OMA.solution` for the entire finite-group hypothesis `R1.H2.R1.H2` against its exact proposed parent. The standalone proof has 1,615 lines. Its axioms are `propext`, `Classical.choice` and `Quot.sound`. The parent must appear on upstream `main` before this proof can be filed. The remaining sibling hypothesis `R1.H2.R1.H1` asks for the predicted average number of maps from actual quadratic class groups to each smaller target, conditional on the Sylow order. This arithmetic limit remains open. [Standalone proof](NormalizedInterpolationRegisteredStep.lean) · [Local checker evidence and hashes](NormalizedInterpolationCheck.json) · [Parent and remaining hypothesis](ProperQuotientReduction.lean)

The formal proof uses a shorter route to the constant term of the polynomial. Write $F=\mathbb Z^n$, let $L_n(k)$ count its sublattices of index $p^k$, and put $a_n(k)=L_n(k)/p^{kn}$. For each finite abelian $A$ of order $p^k$, the number of maps onto $C_{p^j}$ is $|A[p^j]|-|A[p^{j-1}]|$ for $j\ge1$. Summing over $j=1,\ldots,k$ gives exactly $p^k-1$. Every surjection $F\to B$ to a finite abelian group has a kernel isomorphic to $F$. Double count the maps through $F/L$ by first choosing $L$, then by first choosing the map $F\to B$. Apply this to every positive cyclic target order to obtain

$$
(p^k-1)a_n(k)
=\sum_{j=1}^k \frac{s(F,C_{p^j})}{p^{jn}}\,a_n(k-j).
$$

For any fixed finite abelian $B$, the fraction $s(F,B)/|B|^n$ tends to one. A map that misses its target also misses some element among its $n$ basis images, so the fraction of failures is at most $|B|(1-1/|B|)^n$. Induction in $k$ now gives $a_n(k)\to m_k$, because $(p^k-1)m_k=\sum_{j<k}m_j$ and $m_0=1$. A final application of the same double count gives the limit $m_{k-b}$ for the sum of maps from $F/L$ onto any fixed $B$ of order $p^b$, divided by $p^{kn}$. [Lattice flag bijection](IndexedLatticeFlags.lean) · [Cyclic counts and the all-target moment](LatticeCyclicNormalization.lean)

The interpolation theorem supplies one finite coefficient list satisfying the pointwise Sylow-type identity for every ambient group. Multiply it by $|\operatorname{Aut}G|$ on the order slice. Its left side now counts maps onto $G$, because a surjection between finite groups of equal size is an isomorphism. Sum over all $L$ and take the proved lattice limits. This gives $1=|\operatorname{Aut}G|\sum_i a_i m_{k-b_i}$, exactly the normalization the proposed parent requires. Twelve key declarations also passed a separate native Lean axiom audit. The prepared Activity note contains a complete reusable declaration. [Finite interpolation](FixedOrderInterpolation.lean) · [Normalized theorem](NormalizedInterpolation.lean) · [Activity note](NormalizedInterpolationActivity.txt)

## Numerical checks

Run the Python reproducer with `--max-order 10 --direct`. For $p=2,3,5,7$ and $0\le k\le10$, it checks 1,692 fixed-order masses, 4,740 rank weights and 15,564 polynomial evaluations using exact fractions. It also enumerates 7,547 actual lattice chains at $p=2,3$ in dimensions one through three and at indices through $p^3$. It calculates each quotient type from integer determinants, independently of the partition formulas. Syxtek (@Atlascassiel), working with Codex, wrote the interpolation formalization, lattice argument, rank calculation and reproducer here. The classical group weights and moments are due to Hall, Cohen–Lenstra and the sources above. [Reproduce the counts](check-marked-quotient-ranks.py)
