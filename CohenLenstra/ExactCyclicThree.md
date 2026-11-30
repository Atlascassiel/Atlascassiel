# Infinitely many quadratic fields with each exact cyclic 3-Sylow group

For every $e\ge 1$, infinitely many imaginary quadratic fields have 3-Sylow class group **isomorphic to** $C_{3^e}$. Their fundamental discriminants can be chosen pairwise coprime. The prime 2 is inert in all of them, and 3 is unramified. I obtain this result by counting ordinary elliptic curves with odd trace over a finite field and keeping track of the exact power of 3 in that count. For arbitrarily large $X$, the number through absolute discriminant $X$ is at least $c_e X^{1/3^e}/\log X$. Their conjectured frequencies remain open in this work. [Original Lean statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Lean part of the proof](CyclicThreeCertificate.lean) · [The companion result at 5](ExactCyclicFive.md) · [Finite checks](FrobeniusOrbitChecks.txt)

## A witness for every prime in two residue classes

Put $k=3^e$. For every prime $q\ge5$ with $q\equiv 2$ or $5\pmod9$, there exists a negative fundamental discriminant $-D$ with the following properties.

* $D<4q^k$, $-D\equiv5\pmod8$, and $3\nmid D$.
* The prime $q$ splits in $K=\mathbb Q(\sqrt{-D})$. Either prime ideal above it has exact order $k$ and generates the entire 3-Sylow subgroup of the ideal class group.
* There are positive odd integers $t,f$ with $q\nmid t$ and $4q^k=t^2+Df^2$. Every odd prime dividing $D$ is a prime at which $q$ is a nonzero square.

For instance, $q=5,e=2$ gives $D=1291$, $t=2767$, $f=11$ and class group $C_9$. The identity is $4\cdot5^9=2767^2+1291\cdot11^2$. At the same prime I verified examples of full class groups $C_3,C_9,C_{27},C_{81},C_{243},C_{729}$. The theorem concerns the 3-primary subgroup. Other primes may divide the class number in the fields it produces. [Reproducible examples](check-frobenius-orbits.gp)

## An exact count over a finite field

Write $Q=q^k$, first assuming only $q\ge5$, $q\equiv2\pmod3$. Then $Q\equiv2\pmod3$. There are $(Q^3-Q)/3$ monic irreducible cubics over $\mathbb F_Q$. Each has three distinct roots of degree three and every element of degree three supplies one root. Translation of the variable gives a unique zero quadratic coefficient in characteristic different from three. Thus $(Q^2-1)/3$ irreducible cubics have the form $x^3+ax+b$.

Each gives a nonsingular elliptic curve $y^2=x^3+ax+b$ with no rational point of order two. Its Frobenius trace $t$ is odd because its group of rational points has odd order $Q+1-t$. Neither $a$ nor $b$ is zero. If $b=0$ the cubic has root zero. If $a=0$ it has a root because cubing is bijective on $\mathbb F_Q$. Each such elliptic $j$-invariant has exactly $Q-1$ coefficient pairs: they are $(u^2a,u^3b)$ for $u\in\mathbb F_Q^\times$. Equality of $j$ means equality of $a^3/b^2$; for a second pair put $u=(b'/b)/(a'/a)$. These substitutions also preserve irreducibility by scaling the roots. The number of distinct $j$ with odd trace is consequently

$$W=(Q+1)/3. \tag{1}$$

All these $j$ are ordinary. Indeed a supersingular $j$ lies in $\mathbb F_{q^2}$ and hence, if it belongs to $\mathbb F_Q$, in $\mathbb F_q$ because $k$ is odd. For a $j$ in $\mathbb F_q$ other than $0,1728$, choose a short Weierstrass model there. Over $\mathbb F_Q$ every model with this $j$ has the same action on 2-torsion, since quadratic twisting scales the three roots. The permutation at $Q$ is the $k$th power of a permutation of three points, and $3\mid k$. It cannot be a 3-cycle. This contradicts irreducibility. The two exceptional $j$ were removed by $ab\ne0$. The same argument over $\mathbb F_{q^{k/3}}$ shows that all the counted $j$ have degree exactly $k$ over $\mathbb F_q$. [Sutherland on supersingular invariants](https://doi.org/10.1112/S1461157012001106)

## Grouping the count by the quadratic field

For an ordinary isogeny class with positive trace $t$ and $q\nmid t$, write $t^2-4Q=-Df^2$, with $-D$ fundamental. The Frobenius element $\pi=(t+f\sqrt{-D})/2$ generates the $k$th power of one prime $\mathfrak q$ above $q$. In fact $q$ divides neither $Df$ nor $t$, and the Frobenius polynomial has distinct roots $0,t$ modulo $q$. For odd $t$ the fundamental discriminant is $5\bmod8$ and $f$ is odd. Also $t^2-4Q\equiv t^2+1\not\equiv0\pmod3$. In particular $K$ has only the units $\pm1$. [Waterhouse, ordinary elliptic curves in §4](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf)

The class of $\mathfrak q$ has order exactly $k$ in the **maximal order**. Otherwise $\mathfrak q^{k/3}=(\beta)$ and $\pi=\pm\beta^3$. Write $s=\operatorname{Tr}(\beta)$. Its norm is the odd integer $q^{k/3}$. The trace of its cube is $s^3-3q^{k/3}s$, an even integer for either parity of $s$. This contradicts the odd trace. The same units argument makes the absolute trace unique for this field at $q,k$, since the other prime gives the conjugate. Conversely every positive odd $t<2\sqrt Q$ prime to $q$ supplies this ordinary isogeny class.

For any fixed $t$, each order of conductor $a\mid f$ supplies $h(-Da^2)$ isomorphism classes of elliptic curves over $\mathbb F_Q$ in the trace-$t$ isogeny class. Here $h$ is the proper ideal class number. Each geometric $j$ under consideration appears exactly once at positive trace. Its two quadratic twists have opposite nonzero traces. Nontrivial twists at $j=0,1728$ have already been excluded. By the order class-number formula, $h(-Da^2)=h(-D)\,a\prod_{\ell\mid a}(1-\chi_{-D}(\ell)/\ell)$, including $a=1$. The multiplier is an integer. Thus (1) becomes

$$\sum_{\substack{1\le t<2\sqrt Q\\t\ {\rm odd},\ q\nmid t}} h(-D)
\sum_{a\mid f}a\prod_{\ell\mid a}\left(1-\frac{\chi_{-D}(\ell)}\ell\right)
=\frac{q^{3^e}+1}{3}. \tag{2}$$

Here $D,f$ on the left are determined by $t$. The class number formula uses the maximal-order unit index one, which follows from excluding $D=3,4$. The ordinary curve count and the quadratic order formula are classical inputs. [Bisson and Sutherland, §2.1](https://arxiv.org/pdf/0902.4670) · [Quadratic order class-number formula](https://doi.org/10.1073/pnas.2005984117)

If $q\equiv2,5\pmod9$, then $v_3(q+1)=1$ and $v_3(q^{3^e}+1)=e+1$ by lifting the exponent. Equivalently, each cubing multiplies the previous $x+1$ by $x^2-x+1$, which is $3\bmod9$ when $x\equiv-1\pmod3$. Therefore the right side of (2) has valuation exactly $e$. Every $h(-D)$ on the left is divisible by $3^e$, since the field contains the marked class of that order. If all of them were divisible by $3^{e+1}$, the right side would also be divisible by $3^{e+1}$. At least one has valuation exactly $e$. Its cyclic subgroup generated by the mark has the full Sylow order. This proves the prime-by-prime claim. Finally $\ell\mid D$ gives $t^2\equiv4q^k\pmod\ell$; $q$ is unramified and $k$ is odd, so $q$ is a nonzero square modulo each such odd $\ell$. [Lean extraction theorem](CyclicThreeCertificate.lean)

## Infinitely many different fields

Given any finite set of primes to avoid in the discriminant, omit 2 and 3, which are already avoided. Choose $q\equiv5\pmod9$ and a nonzero quadratic nonresidue modulo each remaining prime. The Chinese remainder theorem gives a reduced residue class. Dirichlet's theorem gives a prime $q$ in it. The last conclusion of the prime-by-prime result forces the new discriminant to avoid the entire finite set. Apply this with the primes dividing all earlier discriminants. Each new field has discriminant prime to every earlier one, and $D>1$ ensures it is different.

For fixed $e$ the construction gives at least $c_e\log\log X$ such pairwise coprime discriminants up to $X$, for all sufficiently large $X$. To see the bound, write $B_n=9\prod_{i\le n}D_i$. The progression modulus divides $B_n$. A least-prime bound $q\ll B_n^L$ with absolute $L$ gives $D_{n+1}<4q^k\ll_k B_n^{kL}$. Thus $\log B_{n+1}\le C_k\log B_n$ with fixed $C_k>1$. All the first $n$ discriminants are at most $B_n$, and $\log B_n\le C_k^n\log B_0$. This proves the count. The same construction allows any additional fixed set of primes to be avoided. This lower bound permits zero density. The original question asks for a specific positive limiting fraction for each finite abelian group at every odd prime. [Xylouris on Linnik's least-prime bound](https://arxiv.org/abs/0906.2749)

## A power lower bound along a sequence of discriminant cutoffs

Fix $k=3^e$ and a finite set $S$ of primes. Let $\mathcal F$ be the set of all absolute fundamental discriminants $D$ for which the imaginary quadratic field has 3-Sylow group $C_k$, has 2 inert and 3 unramified, and has discriminant prime to every member of $S$. Write $N(X)=\#\{D\in\mathcal F:D\le X\}$. I obtain

$$\limsup_{X\to\infty}\frac{N(X)\log X}{X^{1/k}}>0. \tag{3}$$

This counts distinct fields, allowing different discriminants to share primes. For $k=3$ it gives at least $cX^{1/3}/\log X$ fields for arbitrarily large $X$, with some $c>0$. The preceding section separately constructs a pairwise coprime sequence for which the weaker bound holds at every sufficiently large cutoff.

Suppose (3) fails. Then $N(X)=o(X^{1/k}/\log X)$ and $N(X)\ll X^{1/k}$. Write $h_D=h(-D)$. Siegel's lower bound gives $h_D\gg_\epsilon D^{1/2-\epsilon}$. Choose $0<\epsilon<1/2-1/k$. Summing in intervals $[2^jZ,2^{j+1}Z)$ gives

$$\sum_{D\in\mathcal F}h_D^{-1}<\infty,\qquad
\sum_{\substack{D\in\mathcal F\\D>Z}}D^{-1/2}\ll Z^{1/k-1/2}.$$

The constants may depend on $k,S$. In particular the argument supplies no explicit numerical constant in (3). [Siegel's bound, stated by Beckwith](https://research-information.bris.ac.uk/ws/files/202779400/Full_text_PDF_final_published_version_.pdf)

Choose a fixed $B$ so that $\sum_{D>B}\varphi(k)/(2h_D)<1/8$, with the sum over $\mathcal F$. Collect the primes in $S$ and the prime divisors of the $D\le B$ in $\mathcal F$. Remove 2 and 3. Impose $q\equiv5\bmod9$ and require $q$ to be one fixed nonzero nonsquare modulo each collected prime. These conditions define a reduced residue class modulo $M$, of prime density $\delta=1/\varphi(M)$. Every prime $q\ge5$ in this progression has a witness from (2). Its $D$ lies in $\mathcal F$, satisfies $D>B$, is coprime to $M$, and obeys $D<4q^k$.

For a fixed $D$ coprime to $M$, the Hilbert class field of $\mathbb Q(\sqrt{-D})$ and $\mathbb Q(\zeta_M)$ have disjoint finite ramification. Their intersection is $\mathbb Q$ by the Minkowski discriminant bound. Both fields are Galois over $\mathbb Q$. Thus, within our progression, the relative prime density for splitting with an ideal class of exact order $k$ is $\varphi(k)/(2h_D)$. Indeed the Hilbert class field has Galois group of order $2h_D$ over $\mathbb Q$. The relevant elements lie in its class group, which has exactly $\varphi(k)$ elements of order $k$ since its whole 3-Sylow is $C_k$. Inversion preserves this set. Chebotarev gives the stated density. Consequently for any fixed $B'>B$, fields with $B<D\le B'$ supply, in the limit, at most one eighth of the progression primes. Fields sharing a prime with $M$ cannot be witnesses. [Milne on class fields, ramification and prime densities](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

For $D\le Y^{1/4}$, Zaman's Corollary 1.2 bounds the number of rational primes up to $Y$ represented by any one primitive positive form of discriminant $-D$ by $C Y/(h_D\log Y)$ with an absolute $C$ for all sufficiently large $Y$. The theorem applies with $\epsilon=1$, since $Y\ge D^4$. A prime whose ideal class has order $k$ is represented by one of at most $\varphi(k)$ reduced forms. After fixing $M$, choose $B'$ so large that $C\varphi(k)\sum_{D>B'}1/h_D<\delta/8$. The fields with $B'<D\le Y^{1/4}$ then cover at most $\delta Y/(8\log Y)$ primes. This estimate even counts primes outside the progression. [Zaman, Corollary 1.2](https://arxiv.org/pdf/1710.08914)

For larger $D$, one reduced form $A u^2+buv+cv^2$ represents $O(1+Y/\sqrt D)$ distinct primes up to $Y$. Its least positive value is $A$, so take $A\le Y$. If $v=0$, only the prime $A$ can occur. Otherwise

$$4Aq=(2Au+bv)^2+Dv^2.$$

There are $O(\sqrt{AY/D})$ nonzero choices of $v$, and $O(\sqrt{Y/A})$ integers $u$ for each $v$. The bound on $u$ uses $A\le Y$ to absorb the endpoint term. Thus fields with $Y^{1/4}<D\le4Y^k$ account for at most

$$O_k\!\left(N(4Y^k)+Y\sum_{D>Y^{1/4}}D^{-1/2}\right)=o(Y/\log Y).$$

The first term uses the assumed little-oh estimate. The second has a power saving because $1/k<1/2$. Together the three ranges cannot cover the $(\delta+o(1))Y/\log Y$ progression primes guaranteed by the prime number theorem in arithmetic progressions. This proves (3).

## What the same orbit count detects at other primes

Let $p$ be any odd prime, $k=p^e$ and $m=k/p$. Exactly $q^k-q^m$ geometric $j$-invariants have degree $k$ over $\mathbb F_q$. They are ordinary, since every supersingular $j$ has degree at most two. For an ordinary quadratic order $\mathcal O$ at which $q$ splits and is prime to its conductor, Frobenius acts on the $h(\mathcal O)$ corresponding invariants by the class of an ideal over $q$. Their common orbit length is the order of that class. Summing $h(\mathcal O)$ over orders with this length $k$ gives $q^k-q^m$. [Bisson and Sutherland on the ordinary class-group action](https://arxiv.org/pdf/0902.4670)

An order can have orbit length $k$ while the maximal order of its field has shorter orbit length. The latter fields already occur at $q^m$. For each, compute the conductors in which an ideal above $q$ has principal $k$th power, and remove the conductors for which its $m$th power was already principal. The test is whether a generator of that prime-ideal power belongs to the order. For discriminants $-3,-4$ the calculation includes the extra unit multiples. Subtract the class numbers of those remaining conductors from $q^k-q^m$, obtaining $U$. Each term still counted has maximal-order mark of exact order $k$, and is a multiple of that field's class number by the order class-number formula. If $U/k$ is nonzero modulo $p$, some field has whole $p$-Sylow $C_k$. The test can also return zero in the presence of witnesses. At $q=3,p=7,e=1$ it returned zero and direct enumeration found 59 such fields. I have no proof of nonvanishing for every odd $p$ and exponent. The odd-trace restriction in (2) supplies the stronger conclusion specifically at 3. [General test and direct comparison](check-frobenius-orbits.gp)

Hartung used class-number relations to study indivisibility by three. Here I use the odd-trace class-number sum together with the exact order of the prime ideal to extract each prescribed cyclic 3-Sylow. I wrote this deduction and the computations as Syxtek (Atlascassiel), working with Codex. The elliptic-curve classification is due to Deuring and Waterhouse. Bisson and Sutherland give the ordinary class counts in the cited form. The finite valuation and group deductions are recorded in Lean. The elliptic count, its identification with (2), and the prime-progression argument are paper proofs. [Hartung's paper](https://doi.org/10.1016/0022-314X(74)90022-5) · [Computations and reproduction](FrobeniusOrbitChecks.txt)
