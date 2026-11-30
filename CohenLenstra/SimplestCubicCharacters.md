# Reading the order-nine test from one prime modulo nine

For an imaginary quadratic field whose 3-primary class group has rank one, I can find a rational prime whose residue modulo 9 determines whether the group has an element of order nine. The search uses the real and complex cubic fields attached to the quadratic field. It uses a quadratic form to select prime ideals in the right ideal class and a binary cubic congruence to decide when to stop. Every field in the stated family has such a prime. The open arithmetic question is how often the selected prime is $1$ or $-1$ modulo 9 as the quadratic field varies. [Exact arithmetic program](check-simplest-cubic-characters.gp) · [Reproducible checks and examples](SimplestCubicChecks.txt)

## The fixed-modulus test

Let $-D<-4$ be fundamental and let $K=\mathbb Q(\sqrt{-D})$. Write $r_1$ for the number of cyclic factors in the 3-primary part of its ideal class group. For $r_1=1$ there is one complex cubic $E$ of discriminant $-D$ and one real mirror cubic. Squaring the reduced primitive trace form of the real cubic gives a form class $c$ of exact order three. Fix its orientation. The normal closure of $E$ gives an unramified character $\chi_E:\operatorname{Cl}(K)\to\mathbb F_3$. The class lifts to order nine exactly when $\chi_E(c)=0$. [Trace-form correspondence and the class test](TraceFormClasses.md)

Choose an oriented integral basis $(1,B_2,B_3)$ of $E$. For $\theta=xB_2+yB_3$ let $T^3-sT^2+hT-n$ be its characteristic polynomial. Set

$$U=s^2-3h,\qquad V=2s^3-9sh+27n,\qquad I=\det(1,\theta,\theta^2).$$

The determinant is taken in the chosen basis. $U$ is homogeneous of degree two in $(x,y)$, and $V,I$ have degree three. Use the following selection rule.

1. Take rational primes $q>3$ in increasing order. Require $q$ to split in $K$ and one of its two prime ideals to represent $c$. For this ideal write the quadratic form as $(q,b,(b^2+D)/(4q))$. There is a unique choice of ideal because $c$ and $c^{-1}$ are distinct.
2. Test whether there is a projective direction $[x:y]$ over $\mathbb F_q$ with $UI\ne0$ and $V+3bI=0\bmod q$. Stop at the first such prime. Call it $q_D$.
3. The class lifts to order nine exactly when $q_D\equiv1,8\bmod9$. Reversing the choice of $c$ can change the first prime. The lift decision is independent of this choice.

For $D=335$ the first qualifying prime is $19\equiv1\bmod9$, so the class lifts. For $D=671$ it is $353\equiv2\bmod9$, so it fails to lift. Each cubic congruence has three valid directions. I checked every one of the 13,583 rank-one fields through $D=120{,}000$. Among the first qualifying primes, 2,504 were $1\bmod9$ and 1,765 were $8\bmod9$. Their sum, 4,269, matched the 4,269 fields with an order-nine element in independent certified class groups. The largest first prime was 66,037, for $D=104{,}711$. [Commands and full counts](SimplestCubicChecks.txt)

At a qualifying prime, the slope in the class-symbol formula is $t=(V+3bI)/(6bI)=0\bmod q$. Its symbol is $(\omega/(q))_3=\omega^{(q^2-1)/3}$, where $\omega^2+\omega+1=0$. This is the supplementary law for $\omega$ with rational denominator. Its exponent is respectively $0,1,2$ on the residue pairs $\{\pm1\},\{\pm2\},\{\pm4\}$ modulo 9. The exponent equals $2\chi_E(c)$. The projective fiber calculation gives exactly three good directions when the two character readings agree, and zero otherwise. [Class-symbol formula and proof of the fiber size](EisensteinClassSymbol.md)

**Existence and size.** Let $H$ be the Hilbert class field of $K$. The Galois group of $H/\mathbb Q$ is the class group extended by complex conjugation acting by inversion. Its abelianization has exponent two, so $H$ has trivial intersection with the real cyclic cubic field $L=\mathbb Q(\zeta_9)^+$. A prime in class $c$ can therefore have any prescribed Frobenius in $L$, including the one whose cubic character equals $\omega^{2\chi_E(c)}$. Chebotarev gives this set of rational primes density $1/(3h_K)$, where $h_K=|\operatorname{Cl}(K)|$. The relevant conjugacy class is $\{c,c^{-1}\}$ paired with a single element of $\operatorname{Gal}(L/\mathbb Q)$. This proves termination.

There is an absolute constant with $q_D\ll D^{694}$. To exclude 2 in the least-prime bound, take the compositum $HL\mathbb Q(i)$. Lift the prescribed group element to its subgroup over $K$. This subgroup is abelian. The added quadratic field ramifies at 2 and $L$ ramifies at 3, so any unramified prime of the compositum exceeds three. Its characters over $K$ have conductor dividing $36\mathcal O_K$. Indeed, the unramified characters come from $H$ and the others come by norm from characters of rational conductor dividing 36. Equivalently the entire extension is contained in the ray class field of modulus $36\mathcal O_K$. The fixed field in Thorner and Zaman's Theorem 1.1 is $K$, of degree two, and their largest conductor norm is at most $36^2$. Their bound gives the claimed exponent. The large exponent is a uniform existence bound. [Thorner and Zaman, Theorem 1.1](https://msp.org/ant/2017/11-5/ant-v11-n5-p04-s.pdf)

Let $U_1(X)$ count the rank-one fields through $D\le X$ and let $V_1(X)$ count those with an order-nine class. Their signed difference is

$$3V_1(X)-U_1(X)=\sum_{D\le X,\ r_1=1}\big(3\,1_{q_D\equiv\pm1\bmod9}-1\big).$$

Every qualifying prime in a given oriented field gives the same one of the three residue pairs. Equidistribution of unrestricted rational primes modulo 9 leaves this field average undetermined.

## The sextic field defined by the selection rule

For every complex cubic $E$ in the construction, even when $r_1>1$, the binary sextic

$$P_E(x,y)=V(x,y)^2+9D I(x,y)^2$$

is irreducible over $\mathbb Q$ up to its constant content. Any root direction generates a degree-six field $M$ containing $K$. Its absolute field discriminant, including the sign, is

$$\operatorname{disc}(M)=-D^3\left(\frac{81}{\gcd(D,9)}\right)^2.$$

Here is a proof. Over $K$ the factors are $V\pm3\sqrt{-D}I$. Over the algebraic closure the discriminant index is a product of the three pairwise differences of embeddings of $\theta$. At a zero of $I$ two embeddings agree and the third differs. Substitution gives $V=\pm2$ times the cube of their difference with the third. Thus $V$ and $I$ have no common projective zero. The resolvent coordinate $R/R'$ of the class-symbol proof is a fractional linear parameter. At slope zero its cube is $\omega/\omega^2$, which is nonzero and finite. This gives three distinct projective roots for each cubic factor.

Let $\lambda$ be the additive exponent of the cubic character modulo 9 just used. Over $K$, the field $ELK$ is the compositum of two independent cyclic cubic extensions, the normal closure $EK$ and $LK$. On this compositum consider the nontrivial character $2\chi_E-\lambda\circ N_{K/\mathbb Q}$. Let $M$ be the field fixed by its kernel. It has degree three over $K$. At every good prime ideal of $K$ of degree one, the factor $V+3\sqrt{-D}I$ splits completely precisely when the two readings agree. Indeed $\sqrt{-D}$ reduces to the selected $b$, and the number of good directions is zero or three. Chebotarev identifies the splitting field of the factor over $K$ with $M$. If the two splitting fields differed, a positive-density conjugacy class in their common Galois closure would split in just one of them. Prime ideals of residue degree greater than one have density zero. Thus the cubic factor is irreducible, with cyclic splitting field of degree three. A root gives $\sqrt{-D}=-V/(3I)$, so it already generates $M$ over $\mathbb Q$. The conjugate factor has disjoint roots and gives the other three conjugates. This proves the assertion for $P_E$. The two conjugate cubic characters over $K$ are independent since conjugation reverses $\chi_E$ and fixes the norm character. Consequently the normal closure over $\mathbb Q$ has degree 18.

The twist by $\chi_E$ is unramified everywhere finite, so the two nontrivial characters of $M/K$ have the same finite conductor as those of $LK/K$. To compute its norm, let $\epsilon$ be the quadratic Dirichlet character of conductor $D$. Over $\mathbb Q$ the six characters of $LK$ have conductors $1,D,9,9,\operatorname{lcm}(D,9),\operatorname{lcm}(D,9)$. At 3 the conductor-9 characters have greater conductor exponent than $\epsilon$, including when $3\mid D$. The conductor–discriminant formula over $\mathbb Q$ and over $K$ gives the relative character conductor norm $81/\gcd(D,9)$. The same formula gives the stated discriminant for $M$, which has three complex places. The norm is 81 when 3 is unramified in $K$, and 27 when it ramifies.

### Counting the sextic fields and their ordinary prime splitting

Different complex cubics give different sextic fields up to rational isomorphism. The normal closure of each sextic has Galois group $S_3\times C_3$. Every quotient isomorphic to $S_3$ kills the central $C_3$ because $S_3$ has trivial center. Thus the normal closure recovers the unique $S_3$ subextension, and its cubic subfields are conjugate to $E$. Reversing the original orientation interchanges conjugate sextics. For each $K$ the multiplicity of its associated sextic discriminant is therefore $(3^{r_1}-1)/2$, the number of complex cubics of discriminant $-D$. The two formulas for the sextic discriminant have different 3-adic valuations, 8 and 9, so they do not identify different quadratic discriminants.

Let $N_6(Z)$ count just these sextic fields through absolute **sextic field discriminant** $Z$. Then

$$N_6(Z)\sim\frac{3}{2\pi^2}
  \left(\frac{3}{4\cdot81^{2/3}}+\frac{1}{4\cdot27^{2/3}}\right)Z^{1/3}.$$

The complex cubic fields of negative fundamental discriminant through $X$ number $(3/(2\pi^2)+o(1))X$ by Davenport–Heilbronn. The local masses at 3 under the fundamental restriction are $3/4$ unramified and $1/4$ partially ramified. Indeed the three unramified algebras have combined mass one, and the two ramified quadratic factors paired with $\mathbb Q_3$ have combined mass $1/3$ before normalization. The local-specification theorem counts these restrictions along with the condition excluding total ramification everywhere. Insert the two cutoffs $X=(Z/81^2)^{1/3}$ and $X=(Z/27^2)^{1/3}$. In particular the limiting proportion with 3 ramified in $K$ under the sextic cutoff is $1/(1+3^{1/3})$. [Bhargava, Taniguchi and Thorne, Theorems 1.2–1.3 and Table 1](https://arxiv.org/pdf/2107.12819)

At any fixed $q>3$, conditional on $q\nmid D$, the degree patterns in $E$ have limiting probabilities $1/6,1/2,1/3$ for complete splitting, a mixed factorization and inertia. The local specifications give these proportions in both 3-adic parts of the count. Frobenius acts on the six roots of $P_E$ as $S_3\times C_3$ on the cosets of the subgroup of order three defined by the character equality. Its second component is trivial if and only if $q\equiv\pm1\bmod9$. This gives the following unconditional-in-$Z$ splitting law for the sextic family at an unramified prime.

| Rational prime | With probability $1/6$ | With probability $1/2$ | With probability $1/3$ |
| --- | --- | --- | --- |
| $q\equiv\pm1\bmod9$ | $1,1,1,1,1,1$ | $2,2,2$ | $3,3$ |
| $q\equiv\pm2,\pm4\bmod9$ | $3,3$ | $6$ | $1,1,1,3$ |

For a cubic 3-cycle and a nontrivial second component, the character equality holds on exactly one of the two orientations, giving three fixed roots and one 3-cycle. For a transposition and a nontrivial second component, neither the square nor the cube has a fixed root, giving one 6-cycle. The remaining entries follow by the same coset action. The prime $q_D$ in the class test has the extra condition that a prime ideal above it represents a particular order-three class. These ordinary splitting proportions do not estimate that joint condition.

## The character for every integral slope

For an integer $t$, put $g=t+\omega$, $m=g\bar g=t^2-t+1$ and $h=3t-3$. The symbol $\big((t+\omega)/(a)\big)_3$ for $\gcd(a,3m)=1$ is the value at $a$ of a primitive rational cubic Dirichlet character. A Dirichlet character is a multiplicative function determined, on units, by a fixed residue class modulus. The smallest such modulus is its conductor. Here the associated cyclic field is Daniel Shanks's simplest cubic with polynomial

$$P_t(T)=T^3-hT^2-(h+3)T-1.$$

Its conductor is

$$f_t=9^{\,1_{t\not\equiv5\bmod9}}
       \prod_{\substack{\ell\mid m,\ \ell\ne3\\3\nmid v_\ell(m)}}\ell.$$

This specializes the classical conductor formula at $h=3t-3$, since $h^2+3h+9=9m$. The primes in the product are $1\bmod3$. [Shanks, *The simplest cubic fields*](https://doi.org/10.1090/S0025-5718-1974-0352049-8) · [Conductor theorem and original attributions in Hoshi and Iida, Theorem 1.1](https://arxiv.org/html/2603.18802v3)

To fix which of the two conjugate characters occurs, write $T_0(x)=-(x+1)/x$. The polynomial has no rational root because its only candidates are $\pm1$, where its values are $-2h-3$ and $1$. A positive root $x$ has conjugates $y=T_0(x)<-1$ and $z=T_0^2(x)\in(-1,0)$. The oriented discriminant square root is $(y-x)(z-x)(z-y)=h^2+3h+9$. For $R=x+\omega^2 y+\omega z$, direct expansion gives $R^3=27m g$. Thus $z_0=3g/R$ has $z_0^3=g/\bar g$. The rotation $T_0$ multiplies $z_0$ by $\omega^{-1}$. [Checked polynomial identities](SimplestCubicCharacters.lean) · [Oriented resolvent formula](EisensteinResolvents.lean)

For a prime $q\nmid3m$, write its rational Frobenius in the Shanks cubic as $T_0^s$. At an Eisenstein prime of residue degree $f$ over $q$, the local symbol of $g/\bar g$ is $\omega^{-fs}$. If $q$ splits, the conjugation law identifies that local symbol with the product of the two local symbols of $g$. If $q$ is inert, the local symbol of $\bar g$ is the inverse of that of $g$. The local symbol of the ratio is then the square of the full symbol of $g$, and $f=2$. Squaring is injective on the cube roots of unity. In both cases the full rational-denominator symbol is $\omega^{-s}$. Multiplicativity gives the assertion for $a$, including prime powers. This also gives an independent computation by raising $T$ to the $q$th power in $\mathbb F_q[T]/P_t$. The case $t=0$ gives the fixed conductor-nine test above.

## Short parameters when the ideal norm is kept

There is a second option when the representing ideal norm $a$ is already fixed. Let $N=\operatorname{rad}(a)$, the product of its distinct prime divisors, with $3\nmid a$. Prescribe the local symbol exponent at each $q\mid N$ and assume each choice is attainable at that prime. There is a nonnegative $t\ll_\epsilon N^{1/2+\epsilon}$ giving **all** the prescribed exponents at once. Consequently $f_t\ll_\epsilon N^{1+\epsilon}$ after changing $\epsilon$. This applies to the prime readings of every ideal in the coprime class-symbol construction.

For a proof, let $A_q$ be the admissible residues for a prescribed exponent. Its size is $n_q/3$ for either nonzero exponent and $n_q/3-1$ for zero, with $n_q=q-(\frac{-3}{q})$. Each nonempty set has density at least $1/7$. For a nonzero additive frequency $h$,

$$\left|\sum_{t\in A_q}\exp(2\pi iht/q)\right|\le C\sqrt q$$

for an absolute $C$. At $q>3$ choose the oriented cubic residue algebra having the prescribed exponent. Its good projective generator directions cover $A_q$ exactly three times. In the orientation with discriminant square root normalized to one, the slope on these directions is $(V+3I)/(6I)$. The three pairwise differences give three distinct simple poles over the algebraic closure, and the numerator is nonzero at each. The rational function has degree three. Such a function times $h$ cannot have the form $B^q-B$ plus a constant, because any pole in that expression has order divisible by $q$. The additive Weil bound for a rational function gives $O(\sqrt q)$. Omitting the at most two directions with $U=0$ and treating the projective endpoint costs an absolute constant. Divide by three. At $q=2$ the estimate holds directly. [Projective fibers](EisensteinClassSymbol.md) · [Bombieri's exponential sum theorem](https://doi.org/10.2307/2373048) · [Rational-function bound in Eichenauer-Herrmann and Niederreiter, Lemma 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa67/aa6736.pdf)

Let $s$ be the number of primes dividing $N$, let $A\bmod N$ select all prescribed residues, and set $\delta=|A|/N$. The Chinese remainder theorem bounds its complete Fourier coefficient at frequency $h$ by $C^s\sqrt{N\gcd(h,N)}$. For every interval of $H$ consecutive integers, Fourier completion gives

$$\#(A\cap\text{interval})=H\delta+
 O\big((2C)^s\sqrt N(1+\log N)\big).$$

Indeed the geometric sums leave $\sum_{1\le h\le N/2}\sqrt{\gcd(h,N)}/h$, bounded by $(1+\log N)\sum_{d\mid N}d^{-1/2}$. Whole periods give zero error. Since $\delta\ge7^{-s}$ and $s!\le N$, an interval of length $N^{1/2+o(1)}$ suffices as $N$ grows. For $N=1$ take $t=0$. The earlier norm bounds allow such a character of conductor at most $X^{1/2+o(1)}$ outside $o(X)$ marked lines, and $X^{2/3+o(1)}$ for every marked line through $D\le X$, when using the indicated bounded-norm representatives. [Construction and bounds for those representatives](EisensteinClassSymbol.md)

One common finite set of parameters works for all $N\le B$. Write $s_B=\max_{N\le B}\omega(N)$, where $\omega(N)$ counts distinct prime factors. Take $T$ a sufficiently large absolute multiple of $\sqrt B(14C)^{s_B}(1+\log B)$. The interval $1,\ldots,T$ contains at least a fraction $7^{-s_B}/2$ for each attainable pattern, by the estimate. There are at most $B3^{s_B}$ patterns. A uniform independent sample of more than $2\cdot7^{s_B}(1+\log(B3^{s_B}))$ parameters misses at least one pattern with probability less than one, by the union bound. Thus some set of $B^{o(1)}$ parameters, all at most $B^{1/2+o(1)}$, covers every pattern. The choice of a parameter for a particular field still depends on its local readings.

I derived the connection to the quadratic class-symbol test, the witness-prime rule, its sextic equation, the simultaneous short-parameter estimate, and the checks as Syxtek (Atlascassiel), working with Codex. Shanks's family, its conductor theorem, class field theory, the exponential sum estimate and the least-prime bound belong to the cited authors. The arithmetic and analytic deductions here are paper proofs. Lean covers the displayed polynomial identities. The distribution of the selected primes over the quadratic fields, the higher-rank limits and the full odd-prime conjecture remain open.
