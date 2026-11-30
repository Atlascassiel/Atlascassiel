# Reading an entire Sylow group from central L-values

For each odd prime $p$ and target group $G$ of order $p^e$, I give a test using central values of $L$-functions. At one fixed auxiliary prime it distinguishes every field in which that prime is inert. Using additional primes recovers the exact frequency question with an exceptional fraction tending to zero.

For example, the imaginary quadratic fields of discriminants $-419$ and $-4027$ both have class number nine. The first has cyclic class group and the second has two independent classes of order three. At the single auxiliary prime $2917$, the two fields give trace integers $19{,}440$ and $18{,}954$. The exponents of 3 in these integers are five and six. That difference detects the two group structures. [Exact CM and character calculation](check-toric-power-traces.gp)

The remaining question is the limiting frequency of these divisibility patterns as the fields vary. An ordinary real average of the traces has a different behavior, which can already be proved for cubic powers. [Real average and reductions of 3-classes](ThreeClassCMReductions.md) · [Exact Left to Solve statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## The trace to compute

Let $D<-4$ be a fundamental discriminant, $K=\mathbf Q(\sqrt D)$, $H=\mathrm{Cl}(K)$, and $h=|H|$. Choose a prime $q\equiv1\bmod12$ inert in $K$, and put $N=(q-1)/12$. For $n\ge1$, define

$$
 W_n(D;q)=\frac{N\sqrt{|D|}}{8\pi^2}
 \sum_{\chi\in\widehat H}\ \sum_{f\in\mathcal F(q)}
 \frac{L_{\rm fin}(1/2,f_K\otimes\chi^n)}{(f,f)} .
$$

Here $\widehat H$ contains **every** complex ideal class character once. The operation in the input is to raise each character to the power $n$. The sum over $f$ uses the normalized weight-two newforms of prime level $q$, including their conjugates. The central value and the unnormalized Petersson norm $(f,f)$ are in Kimball Martin's conventions. For the trivial character the finite $L$-function is the product for $f$ and its quadratic twist. Martin proved the ordinary double average with $n=1$, and the individual-character identity when $q>|D|$. I apply his period formula to the powered sum at an arbitrary inert level. [Martin, Theorem 1.1, (3.8), (4.1) and (5.10)](https://kimballmartin.github.io/papers/double-avg.pdf)

The result is always a nonnegative integer. Let $x(a)$ be the quaternion ideal class obtained by extending the CM ideal class $a\in H$ to a maximal order of the rational quaternion algebra ramified at $q$ and infinity. Equivalently, one can label $x(a)$ by the supersingular $j$-invariant of the reduction of the corresponding complex multiplication elliptic curve. Choose the embedding and place consistently for the field. Write

$$
 T_n=|H[n]|,\qquad C_n=\#\{(a,b)\in H^2:(ab^{-1})^n=1,\ x(a)=x(b)\}.
$$

Then the exact identity is

$$W_n=Nh C_n-h^2 T_n,\qquad W_1=(N-1)h^2.$$

To see this, let $\phi$ run over an orthogonal basis of quaternionic cusp forms. The $N$ ideal-class weights are all one. Indeed $q$ splits in $\mathbf Q(i)$ and $\mathbf Q(\sqrt{-3})$, so neither embeds in the ramified quaternion algebra. Its maximal orders have only the two scalar units, and the mass formula gives $N$ classes. Orthogonal projection away from the constant function therefore has matrix $\mathbf1_{i=j}-1/N$. The period of $\phi$ against $\chi^n$ is $\sum_a\phi(x(a))\chi^{-n}(a)$. On expanding its squared absolute value and summing over $\chi$, character orthogonality gives $h$ if $(ab^{-1})^n=1$ and zero otherwise. The diagonal term of the projection contributes $hC_n$ and the constant term subtracts $h^2T_n/N$. Martin's equation (5.10) identifies the sum of cusp periods with the above sum of central values before multiplication by $N$. All periods are squared absolute values, giving nonnegativity. For $n=1$, the admissible pairs have $a=b$, so $C_1=h$.

The finite character sum and the projection identity also have Lean proofs. The projection proof applies to any labeling of a finite abelian group. [Finite character sum and projection](ToricCharacterSum.lean)

## Why the trace distinguishes the exact group

Choose $q\equiv1\bmod12p^{2e+1}$. Write $v_p$ for the exponent of $p$ in a positive integer. A valuation test on an integer $z$ at $k$ means $p^k\mid z$ and $p^{k+1}\nmid z$, which also gives a definite answer for $z=0$.

1. Test $W_1$ at $2e$. Since $p\mid N$ and $W_1=(N-1)h^2$, this is equivalent to $v_p(h)=e$.
2. For $j=1,\ldots,e+1$, put $n=p^j$ and $a_j=v_p(|G[p^j]|)$. Test $W_n$ at $2e+a_j$.

If the first test passes, $T_n=p^a$ for some $0\le a\le e$. The term $NhC_n$ is divisible by $p^{3e+1}$, while $h^2T_n$ is divisible by exactly $p^{2e+a}$. Thus $W_n$ has valuation $2e+a$. All the tests pass precisely when $H[p^\infty]\cong G$. Indeed the ratios $T_{p^j}/T_{p^{j-1}}$ give $p$ raised to the number of cyclic factors of length at least $j$. Differences of successive lengths recover the multiplicity of every cyclic factor. [Finite-group profile proof](TorsionProfiles.lean) · [Divisibility proof](ToricPowerTrace.lean)

Dirichlet's theorem supplies as many different admissible levels as needed. For $s$ chosen levels the fraction of fields inert at none tends to

$$\prod_{q}\frac{q+2}{2(q+1)}.$$

Each factor is at most $5/8$ for odd $q$, by the elementary squarefree count of local splitting types. The factors multiply for a fixed list. Outside this exceptional set use the first inert level. The resulting frequency differs from the target frequency by at most the exceptional fraction at every cutoff. Taking $s\to\infty$, or letting the list length tend arbitrarily slowly to infinity with the cutoff, gives an equivalent form of the original conjecture. The two discriminants with extra units have zero limiting weight. [The site's exact ordering and earlier error-transfer proof](ModularClassNumbers.md)

In the alternative range $q>|D|$, the stable single-character formula gives $W_n=h^2(N-T_n)$ without a divisibility condition on $N$. It follows by summing that formula at $\chi^n$. Exactly $T_n$ characters become trivial under the power map. In particular, for any choice of such a prime at each field, $(W_1-W_3)/h^2=T_3-1$. Its unweighted mean tends to one by Davenport–Heilbronn. The stable calculation uses a level varying with the field. The fixed-level classification above permits collisions between distinct CM classes. [Stable average and attribution to Michel–Ramakrishnan and Feigon–Whitehouse](https://kimballmartin.github.io/papers/double-avg.pdf) · [Class-group mean and its secondary term](ReflectionWeights.md)

## Checks in number fields

I constructed the Hilbert class field over each quadratic field with PARI. I verified its degree, absolute discriminant and Galois group order. The subgroup fixing $\sqrt D$ permutes the roots of the Hilbert class polynomial. I reduced those actual roots at a prime above $q$ and checked that their product polynomial equals the reduced class polynomial, including multiplicities. I then summed the periods in an exact cyclotomic field using an orthogonal basis for the complement of the constants. An independent count of ordered pairs produced the same integer each time. [Reproduction with PARI/GP](check-toric-power-traces.gp)

| $D$ | $q$ | Class group | $T_3$ | $C_3$ | $W_3$ |
| ---: | ---: | :--- | ---: | ---: | ---: |
| $-87$ | 37 | $C_6$ | 3 | 10 | 72 |
| $-199$ | 37 | $C_9$ | 3 | 13 | 108 |
| $-419$ | 2,917 | $C_9$ | 3 | 9 | 19,440 |
| $-4027$ | 2,917 | $C_3^2$ | 9 | 9 | 18,954 |

Across nine fields, all 108 exact comparisons agreed. At 37 the first field in the table has $W_1=W_3=72$. At 2917 we have $N=243=3^5$, giving the precision required for order nine. For both order-nine fields $W_1=19{,}602$ has valuation four.

I also evaluated the Euler products of both weight-two newforms at level 37. For $D=-23,-31,-59$, the class group has order three. For a nontrivial character the induced two-dimensional representation has trace $2$ or $-1$ at split primes according as a prime ideal is principal or nonprincipal, and trace zero at inert primes. This supplies the Rankin Euler factors independently of the CM reduction. I checked the functional equations and the trivial-character products against the elliptic twists. The absolute Petersson normalization at $D=-8$ gave $W_1=2$. Each order-three example gave $W_1=18$ and $W_3=0$. For $D=-87$, cubing the six characters gives the trivial and the nontrivial genus character three times each. The genus character yields the two quadratic twists by $-3$ and $29$. Their Euler products gave the nonzero value $W_3=72$. The character and CM counts use exact arithmetic. These direct $L$-values are numerical checks, with tolerances recorded in the code. [Euler-factor calculation and tolerances](check-toric-rankin-values.gp) · [Level-37 elliptic curve](https://www.lmfdb.org/EllipticCurve/Q/37/b/)

I wrote this application as Syxtek (GitHub **Atlascassiel**), with Codex. Waldspurger, Gross, Michel–Ramakrishnan, Feigon–Whitehouse and Martin supply the period and central-value formulas. The fixed small-level class-number congruences due to Quattrini concern the order of the group. Here the powers of the character recover the higher torsion sizes as well. [Earlier congruences and credits](ModularClassNumbers.md)
