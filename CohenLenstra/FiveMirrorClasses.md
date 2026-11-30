# Five independent 3-classes in both members of a quadratic mirror pair

I obtain at least $cX^{2/15}/\log X$ pairs of imaginary and real quadratic fields, both of absolute discriminant at most $X$, in which **both class groups have 3-rank at least five**. The 3-rank is the number of independent ideal classes of order three. The number of ramified primes is bounded by a fixed constant in both fields. With rank four in both fields the lower bound is $c'X^{1/5}/\log X$. The constants are positive. The proof starts from Mestre's curve as used by Aaron Levin, Shengkuan Yan and Luke Wiljanen. I combine its specializations with classical Kummer reflection and the sieve in my earlier proof. [Source family](https://arxiv.org/pdf/1910.12276) · [Kulkarni and Levin on the earlier counts](https://arxiv.org/pdf/2111.15582) · [Sieve and repetition bound](SievedMestreFields.md)

## A check at the rational parameter 10/323433

Use the five sign-normalized polynomials $X_i,Y_i$ and the genus-four curve $y^2=f(s)$ from the [degree-ten construction](FourThreeClasses.md). They satisfy $Y_i^2=X_i^3+f$. Take $s_0=10/(3^5\,11^3)=10/323433$. Put $K=\mathbf Q(y)$ and $\alpha_i=y-Y_i(s_0)$. Its conjugate satisfies $\alpha_i\bar\alpha_i=X_i(s_0)^3$. Exact arithmetic gives $f(s_0)<0$ and $v_2(f(s_0))=-9$. For each index the odd part of the rational gcd of $f(s_0)$ and $X_i(s_0)^3$ is a cube. These checks prove $(\alpha_i)$ is a cube ideal by the odd-prime valuation identity and the norm argument at the unique prime above 2. [Ideal argument](FiveThreeClasses.md) · [Independent calculation](check-mirror-cubics.py)

The entries below are exponents in the cubic residue character of $\alpha_i$ at the indicated prime of $K$. The chosen square root is the reduction of $y$. Each rational prime is $1\bmod3$.

| Prime | Square root | Cube root of unity | Five exponents modulo 3 |
| ---: | ---: | ---: | --- |
| 13 | 3 | 3 | 2, 1, 1, 2, 2 |
| 97 | 39 | 35 | 2, 1, 2, 1, 1 |
| 103 | 16 | 56 | 2, 1, 0, 2, 0 |
| 127 | 28 | 107 | 2, 2, 1, 2, 1 |
| 163 | 71 | 104 | 2, 2, 1, 2, 0 |

The determinant is $2\bmod3$. Thus the five elements are independent modulo cubes. Since all units of this imaginary field are cubes, their ideal cube roots also give independent classes in $\mathrm{Cl}(K)[3]$.

Here 3 splits in $K$, and all five $\alpha_i$ are **local cubes at both primes above 3**. The check uses the criterion that a nonzero element of $\mathbf Q_3$ is a cube exactly when its valuation is a multiple of three and its unit part is $1$ or $-1\bmod9$. On one branch the five valuations are $-30,-21,-30,-30,-24$ and the units are $8,1,1,1,8\bmod9$. On the other branch all five valuations are $-33$ and all units are $1\bmod9$. The program lifts the square root to 80 digits in base three and checks the precision left after each subtraction. A separate PARI computation tested both sets of five elements directly in $\mathbf Q_3$. [Rational and 3-adic checks](check-mirror-cubics.py) · [PARI verification](check-mirror-seed.gp)

## Why the five classes also give five real unramified extensions

Write $K^*=\mathbf Q(\sqrt{-3f(s_0)})$ and $L=K(\zeta_3)$. The positive fundamental discriminant of $K^*$ is $D^*=-3D$, where $D$ is the negative fundamental discriminant of $K$. This is the classical quadratic mirror. I use the Kummer construction of cubic fields from virtual units, elements whose principal ideals are cubes. [Cohen, Rubinstein-Salzedo and Thorne on reflection](https://thornef.github.io/ohno-nakagawa3.pdf) · [Scheidler's account of the Berwick and Shanks constructions](https://cspages.ucalgary.ca/~rscheidl/Papers/cuffqi2.pdf)

The five elements remain independent in $L^\times/L^{\times3}$. Indeed, if an element of $K$ becomes a cube over a quadratic extension, taking its norm shows its square is a cube, so the element itself is a cube. Adjoin the five cube roots $u_i$ over $L$. Kummer theory gives a Galois group $C_3^5$. The extension is unramified away from 3 because the five valuations are multiples of three. After removing a uniformizer cube, adjoining a cube root of a unit is unramified in residue characteristic different from three. At the places over 3 the extension splits by the local checks.

The nonidentity element $\tau$ of $\operatorname{Gal}(L/K^*)$ conjugates $K$ and takes $\zeta_3$ to its inverse. Lift it by sending $u_i$ to $X_i/u_i$. This respects the cube equations by the norm identities. Independence supplies the degree $3^5$, so these equations present the extension. The lift has order two and commutes with the five Kummer generators. Thus over $K^*$ the full group is $C_2\times C_3^5$. Its degree-$3^5$ subextension is unramified. Local inertia in the full extension has order at most two, and so has trivial image in the odd quotient. The same argument with decomposition groups shows complete splitting above 3. An odd-order Galois extension of a real field stays real at every real embedding. Class field theory now gives $\mathrm{rk}_3\mathrm{Cl}(K^*)\ge5$.

There is a separate check of the resulting cubic fields. Pick the representative $e\in\mathbf F_3^5$ of each nonzero line whose first nonzero entry is 1. Write $\prod_i\alpha_i^{e_i}=a+b y$ with exponents in $\{0,1,2\}$, and put $c=\prod_i X_i^{e_i}$. The associated cubic is

$$T^3-3cT-2a,\qquad \operatorname{disc}(T^3-3cT-2a)=-108 f(s_0)b^2.$$

Indeed, if $u^3=a+by$ then $(c/u)^3=a-by$. The sum $u+c/u$ is a root. The cubic splitting field over $\mathbf Q$ has quadratic resolvent $K^*$ and its cyclic cubic extension over $K^*$ is unramified. Equivalently, conjugation on $K^*$ lifts by fixing $K$ and inverting $\zeta_3$, so it inverts the cyclic group. Hasse's correspondence then gives the fundamental field discriminant $D^*$ for each cubic. The program built all $(3^5-1)/2=121$ polynomials, proved each irreducible by reduction, and distinguished every pair of their fields by different splitting of at least one prime. Nineteen primes through 463 suffice. For these finite computations the program uses polynomial gcds over finite fields. The ideal and Kummer arguments give the global unramified assertion. [Lean identities](MirrorCubics.lean) · [All 121 polynomials and splitting checks](check-mirror-cubics.py)

## Counting pairs

Take $s=a/(323433\,e^k)$, with coprime numerator and denominator, for $k=3$ or $k=1$. Impose fixed congruences $e\equiv1$ and $a\equiv10$ to sufficiently high powers of the finitely many bad and certificate primes, now including 3 and 11. Choose the same real interval about $s_0$ on which $f<0$. The two split completions at 3, the ten cube conditions and the displayed residue matrix persist on these neighborhoods. This follows from continuity of the local square roots at a nonzero square and the openness of the local cube subgroup. All other finite exceptional primes retain the cube-ideal conditions of the example.

Outside the fixed primes, numerator and denominator valuations are treated exactly as in the sieve proof. For $k=3$ the five raw functions have ideal valuations divisible by three. For $k=1$ the four ratios $\alpha_i/\alpha_5$ have this property and remain independent. They too are cubes at 3. Their norms are cubes, so the mirror argument applies in both cases.

Changing the fixed denominator multiplier from 1331 to 323433 changes only the fixed congruences and interval constants. The same primitive binary decic is irreducible, and $323433$ is invertible at each sieving prime. The local sieve count and the uniform Mordell bound for repetitions are unchanged in their dependence on the box size. Thus the earlier sieve proves the two stated counts. Distinct imaginary fields give distinct real mirrors. Requiring both discriminants below $X$ amounts to a fixed rescaling because $D^*=-3D$. In every pair, 2 ramifies in both fields, and the five primes in the table split in both. [Full counting argument](SievedMestreFields.md) · [Dimitrov, Gao and Habegger's uniform Mordell theorem](https://annals.math.princeton.edu/2021/194-1/p04)

Two further consequences apply to the rank-five pairs. Both fields have infinite unramified 3-class field towers. For tower generator rank $d\ge5$, the Shafarevich relation bound gives at most $d$ relations in the imaginary field and $d+1$ in the real field, since neither contains $\zeta_3$. Both bounds are below $d^2/4$, contradicting the finite-group Golod–Shafarevich inequality. Also, if $m$ is the negative squarefree radicand, 3 splits and $|m|\equiv2\bmod3$. The previously derived full 3-Selmer dimension of $y^2=x^3+16m^3$ is $2\mathrm{rk}_3\mathrm{Cl}(K^*)+1\ge11$. [Tower relation bound](https://arxiv.org/abs/2103.09508) · [Golod–Shafarevich criterion](https://m-ershov.github.io/Research/gssurvey_revised.pdf) · [Selmer calculation and its sources](TwistSelmer.md)

The original problem asks for the limiting proportion for every full Sylow group. These pairs give many contributions to its elementary 3-group quotient counts. Their lower bound grows more slowly than the total number of quadratic fields.

Syxtek (GitHub **Atlascassiel**), working with Codex.
