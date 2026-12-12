# A shorter quadratic twist average for the second 3-torsion moment

The [squarefree extension](SquarefreeEnergy.md) uses the same length and discards all integers with repeated prime factors. Its proof combines the comparison here with the quadratic large sieve.

Syxtek (Atlascassiel), with Codex · December 12, 2026

I get a test for the average number of surjections onto $C_3^2$ using roughly $X^{9/5}$ twist parameters. This cuts the length below the quadratic scale in the [earlier comparison](QuadraticTwistEnergy.md). It changes the statistic. Each twist separates the discriminants according to their greatest common divisor with the twist parameter. That keeps every diagonal term and removes the common factors of two different discriminants exactly.

**What remains open.** I can compare the new average to the unknown second moment with a relative error tending to zero. I cannot yet evaluate the average itself. The value needed is **2 per quadratic field**. The comparison below is a written argument for review. [Lean](ShortTwistEnergy.lean) verifies the finite identities, the balancing inequalities and the conditional passage to the exact registered moment. The analytic estimates are outside that file. The [finite computations](ShortTwistEnergyCheck.json) check examples.

## What is being counted

Take all negative fundamental discriminants $D=-d$ with $X/2<d\le X$. Write $N$ for their number, so $N\sim 3X/(2\pi^2)$. Write $m_D$ for the number of isomorphism classes of cubic fields of discriminant $D$. By [Hasse's correspondence as used by Bhargava, Taniguchi and Thorne, equation (3)](https://arxiv.org/pdf/2107.12819#page=1),

$$
T_D=|\mathrm{Cl}(\mathbb Q(\sqrt D))[3]|=2m_D+1.
$$

Here $[3]$ means the subgroup killed by 3. Use the four possible pairs $(c,q\bmod 4)$ in $d=cq$, with $q$ odd and squarefree. They are $(1,3),(4,1),(8,1),(8,3)$. Call each such part a stratum. Within a stratum put $f_q=2m_D-1=T_D-2$. Define

$$
\mathcal E=\sum_D(T_D-2)^2
=N+4\sum_D m_D(m_D-1)=N+48R_2.
$$

$R_2$ counts all two-dimensional subspaces of the 3-torsion groups. Any two different lines span one plane. A plane has four lines, hence 12 ordered pairs of different lines and 48 ordered bases. Equivalently $(T-2)^2-1=(T-1)(T-3)$ counts surjections onto $C_3^2$ because the space of linear forms has size $T$. This works at $T=1$ as well. In particular $\mathcal E\ge N$ without an upper bound for the second moment.

## The test

Use the Jacobi symbol with value 1 at denominator 1. For a positive integer $n$, put

$$
A(n)=\sum_{\text{strata}}\sum_{s\ge1}
\left|\sum_{\substack{q\text{ in the stratum}\\(q,n)=s}}
 f_q\left(\frac{n}{q/s}\right)\right|^2.
$$

Each inner sum can be formed by adding twice the sign for every cubic field and subtracting the sign once for every quadratic field. This takes no prior list of pairs of cubic fields with equal discriminant. A repeated discriminant still contributes once for each of its cubic fields.

For example, take $q=15,39$ and $n=3$. Both ordinary symbols vanish. Both numbers go in the $s=3$ group. The signs there are $(3/5)=-1$ and $(3/13)=1$, so the product is $-1$.

Use the probability density $W$ of 1 plus the sum of 16 independent uniforms on $[0,1/16]$. It has support $[1,2]$. For $Y>0$ put

$$
S(X,Y)=\frac1Y\sum_{n\ge1}W(n/Y)A(n),\qquad H=X^2/Y.
$$

**Relative comparison.** For $1\le H\le X^{2/9}$ and any $\epsilon>0$, I obtain

$$
\left|\frac{S(X,Y)}{\mathcal E}-1\right|
\ll_\epsilon X^\epsilon
\left(\frac H{X^{1/3}}+\frac{H^{9/5}}{X^{2/5}}+\frac H{X^{2/7}}\right).
\tag{1}
$$

Thus any fixed $0<\delta<2/9$ allows $X^{16/9+\delta}\le Y\le X^2$. At $Y\asymp X^{9/5}$ the right side is $O_\epsilon(X^{-1/25+\epsilon})$. These exponents concern the length of the twist average. They give no running time claim for evaluating all the inner sums.

It follows that $S(X,Y)/N\to 2$ if and only if the mean number of surjections onto $C_3^2$ tends to 1. To pass from a window to all discriminants up to $X$, sum over successive halved cutoffs. The finitely many small discriminants contribute a bounded amount. Above any fixed large threshold the relative error on each window is uniformly small, and the energies are nonnegative. The same argument applies to limits per field. Conversely subtract the cumulative totals at $X$ and $X/2$ and use the asymptotic for $N$. For real cutoffs use integer parts in the counts.

This addresses the $p=3,\ k=2$ instance of [R2.H1.R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R2.H1.R2.lean). The full hypothesis needs other moments. The [original problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) asks for the distribution of the entire Sylow group at every odd prime.

## Why the common factor disappears

For two moduli in one stratum write $a=gu,\ b=gv$, where $g=(a,b)$. The numbers $g,u,v$ are pairwise coprime. The two gcd labels agree exactly when $(n,uv)=1$. In that case their common value $s$ divides $g$ and the sign from $g/s$ occurs twice. Its square is 1. If the labels differ, the Jacobi symbol at $uv$ is zero. Therefore the coefficient of $f_a f_b$ in the ordered expansion is always $(n/(uv))$.

The diagonal $a=b$ contributes exactly $\mathcal E$ to $A(n)$ for every $n$. For a distinct pair the conductor $t=uv>1$ is odd, squarefree and 1 modulo 4. Our Fourier convention gives

$$
\widehat W(z)=\int W(x)e^{-2\pi i xz}\,dx
=e^{-3\pi iz}\left(\frac{\sin(\pi z/16)}{\pi z/16}\right)^{16}.
$$

The transform and its first two derivatives are $O((1+|z|)^{-16})$. By Poisson summation the diagonal weight is $1+O(Y^{-16})$, exactly 1 for $Y$ a positive multiple of 16. For a distinct pair, Poisson summation in residue classes and the [quadratic Gauss sum, Radziwiłł and Soundararajan, Lemma 6](https://www.math.mcgill.ca/radziwill/QuadraticTwists.pdf#page=17) give

$$
\frac1Y\sum_n W(n/Y)\left(\frac nt\right)
=\frac1{\sqrt t}\sum_{h\ne0}\left(\frac ht\right)\widehat W(hY/t).
\tag{2}
$$

The character is primitive, its Gauss sum is $+\sqrt t$, and the zero frequency vanishes. The two signs of $h$ combine by twice the real part. If $g\ge X/16$, then $t\le256$. The sum of these pairs is $O(Y^{-16}X\mathcal E)$ by Cauchy–Schwarz.

For $g<X/16$ we have $a,b>X/16$, hence $u,v>1$. After (2), enforce $(u,v)=1$ by $\sum_{k\mid (u,v)}\mu(k)$, where $\mu$ is the Möbius function. Extend the summand using $(h/u)(h/v)$ and the same smooth factor. The new terms with $(u,v)>1$, including $u=v$, cancel exactly. Equation (2) is only used on primitive characters. The expansion leaves two independent sums over $q$ divisible by $gk$ in the stratum. We only need odd squarefree $gk$.

## Estimating one twisted count

Take dyadic intervals $G\le g<2G$, $K\le k<2K$, $J\le h<2J$ with positive integer variables. Write $M=GK$, so $M\le gk<4M$ and $M\le X$ in contributing blocks. Define

$$
L_{g,k}(h)=\max_z\left|\sum_{\substack{q\text{ in the stratum}\\q\le z,\ gk\mid q}}
 f_q\left(\frac h{q/g}\right)\right|.
$$

We suppress factors $O_\epsilon((Xh)^\epsilon)$ in the next estimates. The key input is the average over prescribed ramification in [Bhargava, Taniguchi and Thorne (BTT), Theorems 1.3–1.4, Table 1 and (8)](https://arxiv.org/pdf/2107.12819#page=3).

If $(k,h)>1$, the symbol vanishes. Otherwise fix $h$ and then $r=(g,h)$, a squarefree divisor of $h$. There are nonnegative errors $B_{g,k,h}$ with

$$
L_{g,k}(h)\ll X^{5/6}/M+B_{g,k,h},
\qquad
\sum_{\substack{g,k\\(g,h)=r}} B_{g,k,h}
\ll X^{2/3}(Mh)^{2/3}r^{4/3}.
\tag{3}
$$

Here and below all sums respect the block constraints. To prove (3), first sort by the quadratic algebra at 2. It determines $c$ and $q\bmod 8$. Next sort by the quadratic local conditions at the odd primes dividing $h$.

* At $p\mid h$ with $p\nmid g$, discard the zero terms $p\mid q$. Otherwise the square class of $D$ at $p$ determines the square class of $q/g$ modulo $p$ for fixed $g,c$. It suffices to specify a union of unramified cubic splitting types. The sign of the Frobenius permutation distinguishes the two quadratic types. BTT charges $p^{2/3}$.
* At $p\mid r$, specify the ramified quadratic algebra, which gives the square class of $D/p$ modulo $p$. Since $q/g=(q/p)/(g/p)$, this determines the required local sign. Selecting one partially ramified cubic algebra can cost $p^{8/3}$.
* These data determine $(h/(q/g))$ by quadratic reciprocity, including the power of 2. There are at most $O_\epsilon(h^\epsilon)$ local choices. The sign may depend on $g$ even within a fixed choice. We bound errors absolutely.
* At each prime dividing $gk/r$ allow **all** partially ramified types. Elsewhere exclude total ramification. This last condition is what selects fundamental cubic discriminants, with the prescribed quadratic local algebra at 2.

The main term cancels for each choice. Indeed the unrestricted negative fundamental cubic count has half the leading constant of the quadratic count by the Davenport–Heilbronn theorem and Hasse's formula. After excluding total ramification, Table 1 gives weights $p/(2(p+1))$ for each unramified quadratic sign and $1/(p+1)$ for ramification. For odd $p$ the latter splits equally between the two choices. At 2 the individual ramified weights agree by the factor $3c_2$ multiplying the total ramified mass $1/3$ in BTT, [pages 3 and 29–30](https://arxiv.org/pdf/2107.12819#page=29). These are the quadratic local proportions. Thus $2m_D-1$ cancels the linear term even after local selection. The secondary term in the cubic count is $\ll X^{5/6}/M$ up to the suppressed factor, since every prime dividing $gk$ contributes $O(1/p)$ by the partial ramification row and other local weights are at most 1.

Apply (8) with fixed modulus $\operatorname{rad}(2h)$, varying partial ramification parameter $gk/r\le 4M/r$ and total ramification parameter 1. Here $\operatorname{rad}$ takes the product of distinct prime factors. The fixed and varying primes are disjoint. A given varying parameter occurs at most $O_\epsilon(X^\epsilon)$ times by the divisor bound. For fixed local specifications one can choose the endpoint of largest absolute error separately for each parameter, as (8) allows variable endpoints. Use differences of two such counts for a subinterval and use $X+1$ as an upper endpoint if needed. The factor multiplying $X^{2/3}$ in the summed error is bounded by a constant times

$$
(M/r)^{2/3}
\prod_{\substack{p\mid h\\p\nmid 2r}}p^{2/3}
\prod_{p\mid r}p^{8/3}
\le (Mh)^{2/3}r^{4/3}.
$$

For the quadratic count put $q=gk\,w$ and $Z=X/M$. We count squarefree $w\ll Z$ coprime to $gk$. The fixed conditions above give at most $O(h)$ residue classes modulo 8 times the odd part of $\operatorname{rad}(h)$. They already exclude the primes of $r$ from $w$. Impose coprimality with $gk/r$ by inclusion and exclusion and expand squarefreeness as $\sum_{a^2\mid w}\mu(a)$. Each progression contributes its length divided by its modulus with error at most 1. There are $O(\sqrt Z)$ square divisors to test. Extending the density sum beyond this range costs $O(\sqrt Z)$ by the tail of $\sum a^{-2}$, up to the divisor factor. This gives the same quadratic main term as the local proportions above, by the Chinese remainder theorem. Both the count and its main term are also $O(Z)$ up to divisor factors. The error per pair is therefore

$$
\ll\min(h\sqrt Z,Z)\le Z^{2/3}h^{2/3}.
$$

There are $O(M)$ pairs. This fits (3).

Two more bounds will matter. Dropping the sign and using $|2m_D-1|\le 2m_D+1$ gives

$$
L_{g,k}(h)\ll X/M+D_{g,k},
\qquad \sum_{g,k}D_{g,k}\ll X^{2/3}M^{2/3}.
\tag{4}
$$

Here the errors are independent of $h$. Use the same counts with no odd local conditions beyond $gk\mid q$, retaining both main terms. Finally, for each $h$,

$$
\sum_{g,k}L_{g,k}(h)^2\ll (X/M)\mathcal E .
\tag{5}
$$

Indeed each inner sum has $O(X/M)$ entries and each $q$ occurs for at most $O_\epsilon(X^\epsilon)$ pairs of divisors. Apply Cauchy–Schwarz before summing over the pairs.

## Combining the estimates

In a fixed block, sum by parts in $a$ and $b$. The smooth factor in (2) is

$$
F(a,b)=\frac g{\sqrt{ab}}\widehat W\left(\frac{hYg^2}{ab}\right).
$$

Since $a,b\asymp X$, its absolute value and those of $X\partial_a F$, $X\partial_b F$, $X^2\partial_a\partial_b F$ are at most a constant times $(G/X)(1+JG^2/H)^{-14}$. Each differentiation costs at most one power of the frequency. Thus the relative contribution is bounded by

$$
\ll \frac G{X\mathcal E}(1+JG^2/H)^{-14}
\sum_{g,k,h} L_{g,k}(h)^2 .
\tag{6}
$$

The two partial sums are bounded by the same $L$ because we work in one stratum at a time.

Put $U=X^{5/6}/M$ and $V=X/M$. Absorb constants and the suppressed factors into the estimates. By (3) and (4),

$$
L^2\ll U^2+\min(B^2,VB+D^2).
$$

For $B\le V$ use $B^2\le VB$. For $B>V$ use $V^2<VB$ in (4). Since $r\le 2G$ and $r\mid h$, summing (3) at fixed $h$ costs at most the divisor factor beyond the worst $r$. Square this bound for the sum of $B^2$ at that frequency. This gives

$$
\begin{aligned}
\sum U^2 &\ll X^{5/3}J/M,\\
\sum B^2 &\ll X^{4/3}M^{4/3}J^{7/3}G^{8/3},\\
\sum VB &\ll X^{5/3}M^{-1/3}J^{5/3}G^{4/3},\\
\sum D^2 &\ll J X^{4/3}M^{4/3}.
\end{aligned}
$$

Use also (5) summed over $h$. Sum (6) in dyadic $J$. For each power $J^\alpha$ here, the decay gives $O((H/G^2)^\alpha)$, even for $H/G^2<1$. This follows by geometric sums above and below $H/G^2$. A further $J^\epsilon$ costs at most $X^\epsilon$ for small $\epsilon$. Apply each alternative separately and retain the smaller total. Use $\mathcal E\gg X$ for the first four estimates and cancel $\mathcal E$ exactly in (5). By $\min(A,B+C,D)\le\min(A,B)+\min(C,D)$ for nonnegative entries, the relative contribution at $G,K$ is at most a constant times $X^\epsilon/G$ times

$$
\begin{aligned}
&\frac{H}{X^{1/3}M}\\
&+\min\left(\frac{H^{7/3}M^{4/3}}{X^{2/3}},
             \frac{H^{5/3}}{X^{1/3}M^{1/3}}\right)\\
&+\min\left(\frac{HM^{4/3}}{X^{2/3}},\frac H M\right).
\end{aligned}
$$

Take a weighted geometric mean for each minimum, with first weights $1/5$ and $3/7$ respectively. Both powers of $M$ cancel. Summing the dyadic blocks and the four strata gives (1), after decreasing the initial $\epsilon$ to absorb divisor factors and logarithms.

## Checks and a worked example

The [Lean file](ShortTwistEnergy.lean) contains 23 theorems. In particular, `common_part` and `off_diagonal` verify the character calculation. `two_estimates`, `balance_twisted` and `balance_norm` verify the algebra behind the minima. `original_ratio` uses the class groups and the natural-number subtractions in the original Lean definition. For a cumulative candidate $S$, `second_moment_iff` assumes $S/\mathcal E\to1$ and proves the equivalence of the two limits. I checked that its conclusion matches the indicated specialization of the registered hypothesis. Lean does not supply (1) or the limit 2.

Run `python check-short-twist-energy.py` in this directory with Python 3.11 or later. The [script](check-short-twist-energy.py) reads the hash-checked [census](splitting-pattern-census.txt) from [the PARI/GP calculation](check-splitting-patterns.gp). It checks all 12,160 torsion sizes against the counts of 4,637 cubic fields before testing the following windows. The [report](ShortTwistEnergyCheck.json) includes the exact fractions.

| $X$ | $Y$ | Quadratic fields | Cubic fields | $\mathcal E$ | $S$ rounded | Fourier check |
|---:|---:|---:|---:|---:|---:|---:|
|64|1,792|10|1|10|9.54955982|9.54955982|
|128|6,224|20|5|20|19.99567883|19.99567883|
|256|21,632|38|10|38|38.57857366|38.57857366|
|512|75,296|76|21|76|76.37675256|76.37675256|
|4,096|3,178,704|620|220|764|759.42188519|759.42188519|

At the last cutoff the three discriminants $-4027,-3896,-3299$ each have four cubic fields. Each contributes $7^2-1=48$ above the baseline, so $\mathcal E=620+144=764$. The score differs by about $-0.60\%$. Its value per field is about 1.225. A close comparison to the finite energy does not establish the proposed limit of 2.

I used the least multiple $Y=16m$ at least $X^{9/5}$. The exact weights $W(n/Y)/Y$ are

$$
\frac{\sum_{i=0}^{16}(-1)^i\binom{16}{i}(n-Y-im)_+^{15}}{15!\,m^{16}},
\qquad x_+=\max(x,0).
$$

For $q=sv$ and $n=sj$, the ordinary symbol at $v$ is zero unless $(j,v)=1$. This implements the gcd test by periodic rows. The script packs each row into 16-bit positions with an offset to avoid negative entries. It checks the total cannot carry between positions. I also compared to literal gcd grouping for $X\le512$ and an exact pair expansion for $X\le128$ in the table. All five windows pass the separate Möbius inversion check before summing any characters. There are 384,492 additional pair tests, including 17,496 unequal pairs with the same nontrivial gcd label.

The independent Fourier calculation uses (2) through $J_t=\lceil48t/Y\rceil$ for each conductor. Its discarded tail per pair is at most

$$
\frac{2}{15\sqrt t\,J_t^{15}}\left(\frac{16t}{\pi Y}\right)^{16}.
$$

After aggregating equal conductors the script uses $\pi\ge3$ and $\sqrt t\ge\lfloor\sqrt t\rfloor$ and rounds each bound **up** in units of $10^{-24}$. The total at $X=4096$ is at most $5.121\times10^{-13}$ across 88,870 conductors. This bound covers truncation only. The trigonometric evaluation uses ordinary floating point.

## Remaining estimate and credit

The next step for this route is an independent evaluation $S(X,Y)=2N+o(X)$. Replacing $S$ by the diagonal from (1) returns exactly the unknown moment. The [finite reconstruction argument](TriangularMoments.md#the-remaining-estimate) explains how this term enters a different route to the original distribution. A proof of this one moment would still leave other targets open.

The proof uses Hasse, Davenport–Heilbronn, the local counting estimates of Bhargava, Taniguchi and Thorne, and the quadratic Gauss sum evaluation cited above. The Lean definitions come from Formal Conjectures and Mathlib. [xor2k's #178505](https://github.com/lefttosolve2/open-math-agents/pull/178505) proves the separate R3.H3, and [ordinarybob's #253832](https://github.com/lefttosolve2/open-math-agents/pull/253832) concerns R2.H1.R1.H2. Neither proof is used here. This is supporting research on the personal GitHub repository. It has no separate Left to Solve Activity ID or accepted proof credit.
