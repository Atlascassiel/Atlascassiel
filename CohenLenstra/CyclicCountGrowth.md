# What can be counted at every discriminant cutoff?

I subsequently obtained an unconditional lower bound of order $\log X/\log\log X$ for distinct qualifying fields at every sufficiently large cutoff, including the exact cyclic cases through 17. The pairwise coprime sequence below has its own bound. [Later count and proof](AllCutoffLowerBound.md)

Fix an odd prime $p\le13$, $e\ge1$, and $k=p^e$. Let $N(X)$ count imaginary quadratic fields of absolute discriminant $D\le X$ with whole $p$-Sylow $C_k$, with 2 inert, and with an arbitrary fixed finite set of primes unramified. The cyclic occurrence proof gives two further conclusions about the ordering in the original conjecture.

1. At **every** sufficiently large $X$, a single sequence of pairwise coprime qualifying discriminants supplies at least $c\log\log X$ fields through $X$. Its least prime divisor exceeds $c_2\log D$ for each discriminant $D$.
2. Either $N(X)\ge c'X^{1/k}/\log X$ at every sufficiently large $X$, or, for every $\epsilon>0$, $N(X)\ge X^{1/2-\epsilon}$ at arbitrarily large $X$. These alternatives can both hold. The constants can depend on $p,e$ and the chosen local conditions.

For $k=9$, for example, the second result gives an eventual lower bound of order $X^{1/9}/\log X$ unless the counts reach at least $X^{1/2-\epsilon}$ along unbounded sequences. The conjecture predicts a positive linear main term for the unrestricted group count. The lower bounds here allow zero density. [Odd-trace construction at 3](ExactCyclicThree.md) · [Modular construction at 5, 7, 11, 13](DiamondCyclicSylows.md)

## A least prime with the required Frobenius and congruences

At $p=3$ the argument using Linnik's theorem is already in the first paper. For the other primes fix the Galois extension $L/\mathbb Q$ from the odd-trace construction and the admissible Frobenius conjugacy class $C$. Both are fixed once $p,e$ are fixed. The only possible ramified primes of $L$ are $2,p,\ell$, where $\ell$ is the auxiliary modular level. None of these divides a witness discriminant.

Let $M$ be the product of the other primes to be excluded. We may also include 3 and 17 in $M$ and prescribe nonsquare residues there. This keeps the base prime away from 3, and excludes 2 because 2 is a square modulo 17. The modulus is squarefree and prime to the ramification of $L$. For the chosen reduced class $a\bmod M$, there is a prime $q$ with Frobenius in $C$ and $q\equiv a\bmod M$ satisfying

$$q\ll_L M^{C_L}.$$

Here is the dependence needed for this assertion. The compositum $L'=L\mathbb Q(\zeta_M)$ has product Galois group by disjoint finite ramification. For $g\in C$ use the abelian subgroup $A=\langle g\rangle\times(\mathbb Z/M)^\times$. It meets the conjugacy class of $(g,a)$ and its fixed field $K=L^{\langle g\rangle}$ is independent of $M$. A character of $L'/K$ is a product of a character from the fixed cyclic extension $L/K$ and a cyclotomic character restricted to $K$. At primes above $M$ the cyclotomic extension is tame because $M$ is squarefree and odd and $K$ is unramified there. The conductor exponent of a ramified one-dimensional character is then one. At other primes the variable character is unramified. The norm of each conductor is consequently $\ll_L M^{[K:\mathbb Q]}$. Thorner and Zaman's Theorem 1.1 bounds the least prime by a fixed power of this maximum conductor norm times constants depending on $K$. This proves the displayed bound. [Thorner and Zaman, Theorem 1.1](https://arxiv.org/abs/1604.01750)

Exclude the prime factors of all $D_1,\ldots,D_n$ already chosen. Write $B_n=B_0\prod_{i\le n}D_i$, with $B_0$ covering the initial exclusions. The new modulus divides $B_n$. The new discriminant satisfies $D_{n+1}<4q^k\ll_{p,e} B_n^{kC_L}$. Hence $\log B_{n+1}\le c_1\log B_n$ with a fixed $c_1>1$. All of the first $n$ fields occur by $B_n$, and $B_n\le\exp(c_1^n\log B_0)$. This proves assertion 1.

To get the least-prime-divisor bound in the same sequence, at stage $n$ put $y_n=\lceil\log B_n\rceil$. Include in $M$ all admissible primes through $y_n$ and the prime divisors of the earlier discriminants. The fixed ramification primes are already absent. The elementary Chebyshev bound gives $\log M\le\log B_n+O(y_n)\ll\log B_n$. The same recurrence for $\log B_{n+1}$ follows, while $\log D_{n+1}\ll y_n$. Every prime divisor of $D_{n+1}$ exceeds $y_n$, as asserted. The fixed constants can be decreased to include the initial field.

## Uniform counting unless the family reaches the square-root exponent

Suppose $\limsup_{T\to\infty}\log N(T)/\log T<1/2$. Then $N(T)\ll T^\alpha$ with some $\alpha<1/2$. If $h_D$ denotes the class number, Siegel's bound and dyadic summation give

$$\sum_D h_D^{-1}<\infty,\qquad \sum_{D>Z}D^{-1/2}\ll Z^{\alpha-1/2}.$$

These sums run over the qualifying fields. For the first bound choose any $\epsilon$ with $0<\epsilon<1/2-\alpha$ in $h_D\gg_\epsilon D^{1/2-\epsilon}$. The fixed local restrictions and the necessary prime-density calculation are given in the cited counting proof. [Class number bound used](https://research-information.bris.ac.uk/ws/files/202779400/Full_text_PDF_final_published_version_.pdf) · [Detailed cutoff argument](ExactCyclicThree.md#a-power-lower-bound-along-a-sequence-of-discriminant-cutoffs)

Remove finitely many small fields with additional congruences on the base prime. Use the convergent class-number tail to make the fixed-field Chebotarev contribution smaller than one eighth of the remaining prime family. For the intermediate range up to $D=Y^{1/4}$, use Zaman's upper bound for primes represented by a positive form and then take a second fixed cutoff, after fixing the prime family. Together these two ranges account for less than half of its primes for all large $Y$. The family's density $\delta>0$ is fixed. At the larger modular levels, its original fixed Frobenius condition costs at most the constant $1/\eta$ in the first cutoff, exactly as in the modular proof. [Zaman, Corollary 1.2](https://arxiv.org/pdf/1710.08914) · [The Frobenius condition in the count](DiamondCyclicSylows.md#passing-from-the-computational-base-prime-to-infinitely-many-fields)

Every remaining base prime up to $Y$ must have a witness with $Y^{1/4}<D<4Y^k$. A reduced form of discriminant $-D$ represents $O(1+Y/\sqrt D)$ distinct primes up to $Y$, and there are at most $\varphi(k)$ relevant forms per field. Therefore, for some fixed $c_3>0$ and all sufficiently large $Y$,

$$c_3Y/\log Y
\le O_k\!\left(N(4Y^k)+Y\sum_{D>Y^{1/4}}D^{-1/2}\right)
=O_k(N(4Y^k))+o(Y/\log Y).$$

It follows that $N(4Y^k)\gg Y/\log Y$ for all large $Y$. Substitution gives the first alternative in assertion 2. If the limsup exponent is at least $1/2$, its definition gives the second alternative. This also explains why the unconditional statement of a power bound only along a sequence was valid without knowing the growth exponent.

## What the original frequency requires

Here remove the local restrictions. Write $F(X)$ for the number of all imaginary quadratic fields through absolute fundamental discriminant $X$, and $C_G(X)$ for the number with the specified primary group $G$. If $G$ occurs infinitely often, define $T_G(n)$ to be the least $X$ with $C_G(X)\ge n$. For any proposed positive frequency $w$, the exact criterion is

$$\frac{C_G(X)}{F(X)}\longrightarrow w
\qquad\Longleftrightarrow\qquad
\frac{T_G(n)}n\longrightarrow\frac{\pi^2}{3w}.$$

Indeed $F(X)=3X/\pi^2+O(\sqrt X)$. For a negative squarefree radicand $-m$, count $m\equiv3\bmod4$ through $X$, and $m\equiv1,2\bmod4$ through $X/4$. In each of these three residue classes the squarefree count to $Y$ is $2Y/\pi^2+O(\sqrt Y)$. For the odd classes this follows by summing $\mu(d)$ over odd square divisors: each progression then has size $Y/(4d^2)+O(1)$, and $\prod_{r>2}(1-r^{-2})=8/\pi^2$. The even class follows on writing $m=2u$ with $u$ odd and squarefree. This calculation gives the stated coefficient and error for the exact sample.

For the inverse implication between counts and cutoffs, the elementary equivalence $T_G(n)\le X$ if and only if $n\le C_G(X)$ bounds each ratio between the ratios at two adjacent cutoffs. The factors $(n\pm1)/n$ tend to one. The Lean proof checks both directions, specializes them to the exact upstream numerator and denominator, and takes the sample density and infinite occurrence as explicit hypotheses. [Lean proof](OccurrenceCutoff.lean)

For a cyclic group of order $p^e$ the predicted $w$ is $\prod_{j\ge1}(1-p^{-j})/\varphi(p^e)$. For example, among the 12,160 fields through 40,000, exactly 3,016 have entire 3-primary group $C_3$. Their first, tenth and hundredth absolute discriminants are 23, 152 and 1,355. The 1,044 fields with $C_9$ first reach those positions at 199, 823 and 5,156. I generated the sample in two ways and checked all 748,175 reduced forms, with 10,219 separate primary-group tests against the invariant factors from PARI. [Reproduce the count with PARI](check-occurrence-cutoffs.gp)

For comparison, select every square-numbered field in the ordering of all imaginary quadratic fields. This selection has exactly $\lfloor\sqrt{F(X)}\rfloor$ occurrences through $X$ and limiting fraction zero. It satisfies stronger lower counts than our $X^{1/p^e}/\log X$ examples. For a specified class group it is the *linear growth with the required slope* of its complete occurrence list that remains open.

I derived these consequences as Syxtek (Atlascassiel), with Codex. The least-prime theorem is due to Jesse Thorner and Asif Zaman. The uniform quadratic-form bound is due to Asif Zaman. The analytic counting arguments here are paper proofs.
