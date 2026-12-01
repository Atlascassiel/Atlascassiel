# Measuring the class number in the four-cubic family

In the fixed-slope family below, the full 3-Sylow group is $C_3\times C_3$ in exactly **19 of the 46 fields** with $|D|\le10^{15}$. A 3-Sylow group consists of all ideal classes whose order is a power of three. I verified the full groups by two independent class-number calculations and exact composition of quadratic forms. One field has $C_3^4$, and another has $C_{729}\times C_3$. These are finite counts in a family selected to have at least two independent cubic characters. [Complete census](SexticNormCensus.tsv) · [Construction of the four cubics](FirstPrimeTwoPairs.md)

The character sum $S(d)$ below determines whether the group is precisely $C_3^2$. I obtain an exact formula with about $\sqrt d/2$ nonnegative terms, and a limiting distribution for its **size** after division by $\sqrt{|D|}$. Its first $Y$ ordinary character terms become uniform modulo 27, even though the full sum is always divisible by nine. This rules out one way of estimating the required residue. The density of the full residues 9 and 18 remains open. [Exact Cohen–Lenstra conjecture and other contributors](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## An exact sum over odd traces

Take any squarefree $d>1$ with $d\equiv13\bmod24$. Put $D=-3d$, $\chi_d(m)=(d/m)$, the Kronecker symbol, and $h(D)=|\mathrm{Cl}(\mathbf Q(\sqrt D))|$. Both $d$ and $D$ are fundamental discriminants. The finite Dirichlet class-number formula gives $S(d)=\sum_{m\le d/3}\chi_d(m)=h(D)/2$. Write $R(m)=\sum_{\ell\mid m}(-3/\ell)$. Then

$$
 S(d)=\sum_{\substack{1\le b<\sqrt d\\ b\text{ odd}}} R\big((d-b^2)/4\big),\qquad
 R(m)=\prod_{p\equiv1(3)}(v_p(m)+1)
      \prod_{p\equiv2(3)}{\bf1}_{\,2\mid v_p(m)} .
$$

Here $v_p(m)$ is the exponent of $p$ in $m$. All factors away from the prime divisors of $m$ equal one. For $d=91837$ the usual sum runs to 30,612. The new formula has 152 possible positive odd traces, of which 78 contribute. It gives $234\equiv18\bmod27$. [Derivation from the finite Dirichlet formula](FirstPrimeTwoPairs.md#a-finite-test-for-the-exact-elementary-group)

To prove the identity, let $E=\mathbf Z[\omega]$, $\omega=(-1+\sqrt{-3})/2$. In the quaternion algebra $(-3,-1)$ take the order $\mathcal O=E+Ej$ with $j^2=-1$ and $ja=\bar a j$. Its norm is $N_E(x)+N_E(y)$ on $x+yj$. The trace-pairing determinant on $1,\omega,j,\omega j$ is $-9$. The algebra is definite, so it ramifies at a finite prime, which must divide the reduced discriminant 3 of this order. Hence the order is maximal and 3 is the only finite ramified prime. In each Eisenstein coordinate every point is within squared distance $1/3$ of a lattice point. This gives Euclidean division with remainder norm at most $2/3$ times the divisor norm and one right ideal class. The order has twelve units, six in each coordinate axis. [Voight, quaternion orders and embeddings](https://jvoight.github.io/quat-book.pdf)

The lattice $2x-\operatorname{tr}(x)$ for $x\in\mathcal O$ has norm $3b^2+4N_E(z)$ with $(b,z)\in\mathbf Z\times E$. Gross's optimal-embedding formula gives $6h(D)$ representations of $3d$ here. The local factor at 3 is $1-\chi_D(3)=1$, the order's unit factor is $12/2=6$, and the quadratic unit factor is one since $D<-4$. Now $3\mid N_E(z)$ precisely when $z=\sqrt{-3}\,w$ for a unique $w\in E$. The equation becomes $b^2+4N_E(w)=d$. Both signs of $b$ occur, and $w\ne0$ since $d$ is nonsquare. Each norm $m>0$ occurs $6R(m)$ times by unique ideal factorization in $E$ and its six units. Dividing by twelve proves the formula. [Gross, §§12–13](https://wstein.org/papers/bib/Gross-Heights_and_the_Special_Values_of_L-series.pdf) · [Krishnamoorthy, Theorem 5.1](https://arxiv.org/pdf/1504.03971) · [Theta-series normalization](ModularClassNumbers.md#recovering-a-class-number)

## Counting the fields and their local signs

Set $F(s,v)=s^6-56s^3v^3+676v^6$ and $P(t)=F(t,1)$. Let $\mathcal F_X$ consist of distinct $D=-3F(s,v)$ with $X<|D|\le2X$. Require $s,v>0$ odd, $1\le s/v\le12/5$, $3\mid v$, $3\nmid s$, $5\mid s+v$, $5\nmid v$, and $d=F(s,v)$ squarefree. These are the fixed-slope parameters with first inert primes $2,2,2,5$. They give $9\mid S(d)$, and the full 3-group is $C_3^2$ exactly for $S(d)\equiv9,18\bmod27$. [Field discriminants, independence and splitting](FirstPrimeTwoPairs.md)

Let $\rho_F(p^2)$ count residue pairs modulo $p^2$ with $p^2\mid F$. Define

$$
 A=\frac{2^{1/3}-1}{2\,3^{1/3}}\int_1^{12/5}P(t)^{-1/3}\,dt,\qquad
 C=A\,\frac8{900}\prod_{p>5}\left(1-\frac{\rho_F(p^2)}{p^4}\right).
$$

Then $C>0$ and $|\mathcal F_X|=CX^{1/3}(1+O((\log X)^{-1/2}))$. The density of $u=|D|/X$ on $1<u\le2$ is $u^{-2/3}/(3(2^{1/3}-1))$ in the limit. To see the real factor, set $B=X^{1/6}$, scale both coordinates by $B$, and integrate $v\,dv\,dt$ at $t=s/v$. The congruences select eight of the 900 pairs modulo 30. In each, $d$ is a unit at 2, 3 and 5. For $p>5$, the pair $(1,0)$ survives. The loss at a good prime is $O(1/p^2)$ by simple-root lifting.

**Distinctness.** Put $k=\mathbf Q(\sqrt3)$, $a=(3\sqrt3-1)^2$, $a'=(3\sqrt3+1)^2$, $\alpha=\sqrt[3]a$, $\beta=\sqrt[3]{a'}$, taking real roots. The two primes above 13 give valuations $(2,0)$ on $a$ and $(0,2)$ on $a'$, in a suitable order. This follows from $N(3\sqrt3\pm1)=-26$ and the distinct residues $\sqrt3\equiv\pm4\bmod13$. Thus $x^3-a$ is irreducible over $k$. Since $\alpha^3=28-6\sqrt3$, $k\subset\mathbf Q(\alpha)$, and $P$ is irreducible of degree six. At the prime where $v(a')=2$, the discriminant $-27a^2$ is a unit. The extension $k(\alpha)$ is unramified there. An element whose cube is $a'$ would have nonintegral valuation, so $\beta\notin\mathbf Q(\alpha)$.

A rational projective linear transformation preserving the roots of $P$ sends the real root $\alpha$ to one of $\alpha,\beta$. It must fix $\alpha$. A nonidentity rational linear fractional map has fixed points of degree at most two. Thus the rational linear automorphisms of $F$ are $I$ and $-I$. On the smooth sextic surface $F(s,v)=F(s',v')$, a rational line with nonzero common value must project isomorphically to both coordinate pairs. Indeed a projection of rank one would make the restricted form a power of a linear form. The other projection would have rank one with the same linear factor, contradicting that the line comes from a two-dimensional vector space. The rank-two projections therefore give an automorphism. In the positive sector only the identical pairs survive. Each of the finitely many nonrational lines contains at most one rational projective point. Squarefree values force each parameter pair primitive. Thus the off-diagonal collisions cost $O_\epsilon(B^{3/\sqrt6+\epsilon}+B^{1+\epsilon})$ by the projective-surface estimate. This also bounds the error in a count weighted by any function of absolute value at most one. [Stewart and Xiao, equation (2.5), using Salberger](https://arxiv.org/html/1605.03427)

**Uniform squarefree sieve.** Put $L=\lfloor(\log X)/40\rfloor$. For all primes at most $L$, and any two additional primes at most $(\log(2X))^{96}$, take independent residue pairs at each $p>5$ uniformly modulo $p^2$ conditional on $p^2\nmid F$. At 2, 3 and 5 use the prescribed residues. The joint sign law in the fields differs from this product law in total variation by $O((\log X)^{-1/2})$. This means the error is uniform over all sets of sign patterns, even as their number grows. The same bound holds in each fixed subinterval of $1<u\le2$ of positive length.

For the proof, let $M$ be 30 times the product of these prime squares for $p>5$. The prime number theorem gives $M\le X^{1/20+o(1)}$. Counting the lattice points of one residue class in the bounded scaled sector incurs error $O(B/M+1)$. Summing over classes costs $O(BM+M^2)=o(B^2(\log X)^{-1/2})$. The Chinese remainder theorem gives the product local measure. Bound the remaining square-divisor loss by the loss in an enclosing positive box, ignoring the prescribed congruences. In this box subtract the full squarefree count from the count sieved through $L$ at **all** primes. The former has error $O(B^2/(\log B)^{0.7043})$ by Xiao's theorem. The finite sieve has the preceding lattice error and its truncated product differs from the full product by $O(1/L)$. This bounds the error for every set of residues at once. Combining with the collision bound proves both the count and the stated local convergence. [Xiao, Theorem 1.1, incorporating the squarefree estimates of Greaves and Helfgott](https://arxiv.org/html/1505.05587)

Write $Z_p$ for the resulting independent symbols $(d/p)$. Here $Z_2=-1$, $Z_3=1$, $Z_5=-1$. At each $p>5$ other than 13, let $r,n_+,n_-$ count the projective directions with symbol $0,+1,-1$. The direction at infinity has sign $+1$. Then

$$
 \Pr(Z_p=\pm1)=\frac{n_\pm}{p+1-r/p},\qquad
 \Pr(Z_p=0)=\frac{r(1-1/p)}{p+1-r/p}.
$$

The origin modulo $p$ is discarded. In any root direction a fraction $1/p$ of the lifts are discarded, by smoothness. The only possible bad prime above 5 is 13, since the discriminant of the two cubics in $P$ is supported at 2, 3 and 13, as is their resultant. Modulo 13 the form is $s^3(s^3-4v^3)$. Four is a noncube and all lifts of its sole root direction $s=0$ give $13^2\mid F$. Direct enumeration gives counts $18252,0,8112$ of retained residue pairs at signs $-1,0,+1$. At a good prime the smooth projective curve $y^2=P(t)$ has genus two. Counting points in the affine chart and the two points at infinity gives $n_+-n_-=\#C(\mathbf F_p)-(p+1)$. The Weil bound gives $|n_+-n_-|\le4\sqrt p$. In particular $\mathbf E Z_p=O(p^{-1/2})$ and $\Pr(Z_p=0)=O(p^{-1})$. [Weil, *Numbers of solutions of equations in finite fields*](https://doi.org/10.1090/S0002-9904-1949-09219-4) · [Stoll's notes, Hasse–Weil bound for smooth hyperelliptic curves](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf#page=15)

## Short sums and the size of the full sum

Take integers $Y=Y(X)\to\infty$ with $Y\le L$, a fixed odd $m\ge3$, and $S_Y(d)=\sum_{1\le n\le Y}\chi_d(n)$. For any residue $j\bmod m$,

$$
 \Pr_{\mathcal F_X}(S_Y\equiv j\bmod m)
 =\frac1m+O_m\!\left(e^{-c_mY/\log Y}+(\log X)^{-1/2}\right).
$$

This also holds after subtracting any integer-valued function of the signs at primes $\le Y/2$. Each prime $Y/2<q\le Y$ occurs only in the term $n=q$. Condition on the smaller primes in the product measure. For every nontrivial additive character modulo odd $m$, the two phases at $Z_q=\pm1$ are distinct. Both signs have probability bounded below at every sufficiently large $q$, so the absolute local Fourier coefficient is at most $\gamma_m<1$. Multiply over the primes in this interval, use the prime number theorem and invert the finite Fourier transform. The local convergence proved above transfers the bound to the actual fields.

On the other hand $S(d)\equiv0\bmod9$ throughout this family. Agreement with $S(d)\bmod27$ requires a corrected short sum to vanish modulo nine. Thus its limiting upper agreement rate is at most $1/9$. In particular, the omitted tail $S-S_Y$ is itself asymptotically uniform modulo nine. This proves a failure of additive truncation, including the stated small-prime corrections. The exact residue target has a different Fourier expression. On these fields,

$$
 {\bf1}_{\,\mathrm{Syl}_3=C_3^2}
 =\tfrac23\big(1-\operatorname{Re}\exp(2\pi i S(d)/27)\big).
$$

To compute the distribution of the **size** of the full sum, let

$$
 \mathcal L=\prod_p(1-\chi_{-3}(p)Z_p/p)^{-1}.
$$

The product is positive and converges almost surely. Indeed the means of the logarithms are absolutely summable by $\mathbf E Z_p=O(p^{-1/2})$, and their variances sum by $\sum_p p^{-2}<\infty$. For every fixed $k>0$, $\mathbf E\mathcal L^k=\prod_p\mathbf E(1-\chi_{-3}(p)Z_p/p)^{-k}$ converges. The same bound at $2k$ gives uniform integrability. For uniform $D\in\mathcal F_X$, the limiting joint law of

$$
 (|D|/X,\ S(d)/\sqrt{|D|},\ S_Y(d)\bmod m)
$$

consists of three independent variables. They are the real variable $U$ with the density above, $\mathcal L/(2\pi)$, and a uniform residue modulo $m$. All fixed positive moments of the middle variable converge, also in each fixed residue and discriminant subinterval after conditioning.

Here is the approximation needed for this thin family. Dirichlet's analytic class-number formula gives $S(d)/\sqrt{|D|}=L(1,\chi_D)/(2\pi)$. Take $Q=2X$, $A_0=12$, $y=(\log Q)^{96}$ in Granville and Soundararajan's short Euler product estimate. Apart from at most $Q^{1/6}$ primitive characters, $L(1,\chi_D)$ equals the Euler product through $y$ with relative error $O(1/\log X)$. Our discriminants give distinct primitive characters and $|\mathcal F_X|\asymp X^{1/3}$. The exceptions therefore have vanishing contribution to every fixed moment, since $L(1,\chi_D)\ll\log Q$ by periodicity and partial summation. [Granville and Soundararajan, Proposition 2.2, equation (2.1)](https://arxiv.org/pdf/math/0206031)

For $L<p\le y$, take logarithms. The quadratic and higher terms in the log product contribute $O(1/L)$. The mean square of $\sum_{L<p\le y}\chi_D(p)/p$ is $O(1/L+(\log X)^{-1/2})$. In fact the diagonal is $O(1/L)$. For distinct $p,q$ the local law approximates the mean of $\chi_D(p)\chi_D(q)$ by the product of its model means, with uniform error $O((\log X)^{-1/2})$. The means sum with weights $1/p$ to $O(L^{-1/2})$, and $\sum_{L<p\le y}1/p=O(1)$ by Mertens' theorem. These estimates also hold in each fixed discriminant subinterval. Both finite products are at most $O(\log y)=O(\log\log X)$. The mean value theorem in the log variable and Cauchy–Schwarz now replace their $k$th powers in mean with error $o(1)$, even with an indicator of a residue attached.

For the product through $L$ the uniform local error costs at most $O_k((\log\log X)^k(\log X)^{-1/2})$. Weighting the model by this product to power $k$ preserves independence. At each large $q$ the tilt changes probabilities by a factor $1+O_k(1/q)$, so the short-sum Fourier contraction still applies. This proves the moment assertion. For weak convergence use the characteristic function of the log product, replacing $k$ by $it$ with $t$ real. Its modulus is one, and the additional factor at a prime $q>Y/2$ differs from one by $O_t(1/q)$. Every nontrivial residue frequency still decays. The zero frequency converges by almost sure convergence of the model. Integration against the limit law of $U$ proves the joint statement.

For example, the main term for the actual class-number sums is

$$
 \sum_{D\in\mathcal F_X}S(d)
 \ \sim\ \frac{C\,\mathbf E\mathcal L}{2\pi}
 \frac{2(2^{5/6}-1)}{5(2^{1/3}-1)}\,X^{5/6}.
$$

The extra factor is $\mathbf E\sqrt U$. Restriction to one short-sum residue divides this main term by $m$. The model also gives positive limiting lower proportions with $S(d)/\sqrt{|D|}>K$ and with $S(d)/\sqrt{|D|}<1/K$ for every fixed $K>0$. Force the signs through a sufficiently large finite cutoff at all large primes to be respectively positive or negative for $\chi_D$. Both finite events have positive probability. Mertens' theorem makes the finite products arbitrarily large or small, and the independent remaining log tail tends to zero in probability. The two open inequalities transfer by weak convergence. None of these size estimates evaluates the additive frequency at $1/27$ in the full integer sum.

The constants can be bounded explicitly. I obtain $0.000137427\le C\le0.000137575$ and $0.36869\le\mathbf E\mathcal L/(2\pi)\le0.38548$. The GP file counts projective signs at every prime through $W=10{,}000$ and uses rational arithmetic. At a good prime the square-divisor loss is $1/p^2+r(p-1)/p^3\le7/p^2$. Hence the omitted squarefree factor lies in $[1-7/W,1]$. The real integral is bracketed by the endpoint sums on 2,000 equal subintervals, with rational cube-root brackets of length $10^{-10}$. Monotonicity follows since $1\le t\le12/5$ and $P(t)=(t^3-28)^2-108$ decreases there.

For the mean Euler product put $e_p=\mathbf E(1-\chi_{-3}(p)Z_p/p)^{-1}$. At $p>W$ its difference from one in absolute value is at most $(4\sqrt p+1)/(p^2-1)<4.02p^{-3/2}$. There are eight possible residues of these primes in each block of 30 consecutive integers. Starting at $N=9990$, monotonicity and the integral test give $\sum_{p>W}|e_p-1|\le4.02\cdot8(N^{-3/2}+1/(15\sqrt N))<0.022$. The remaining product is between $1-0.022$ and its reciprocal. The rational bounds $333/106<\pi<355/113$ suffice for the displayed interval. [Reproducible local factors and rational bounds](check-sextic-character-law.gp)

## Every cubic character in the census

There are **274 cubic fields** across these 46 quadratic discriminants. For each cubic I computed its first inert rational prime and the largest $j$ for which its cubic character lifts to a character of order $3^j$. At $D=-359883708591$ there are 40 cubics. Of these, 27 are first inert at 2, nine at 5, three at 13 and one at 29. Exactly one of the 27 first inert at 2 lifts to order 27. [All 46 discriminants, with a count for each first prime and lift exponent](SexticCubicMarks.tsv)

| First inert prime | Exponent 1 | Exponent 2 | Exponent 3 | Exponent 4 | Exponent 5 | Exponent 6 |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 173 | 16 | 6 | 2 | 0 | 1 |
| 5 | 60 | 6 | 0 | 0 | 0 | 0 |
| 13 | 3 | 0 | 0 | 0 | 0 | 0 |
| 17 | 3 | 0 | 0 | 0 | 0 | 0 |
| 19 | 2 | 0 | 0 | 0 | 0 | 0 |
| 29 | 1 | 0 | 0 | 0 | 0 | 0 |
| 37 | 1 | 0 | 0 | 0 | 0 | 0 |

There is an exact count at the first two primes for every field in the family. Let $r$ be the dimension of its cubic character space over $\mathbf F_3$. Evaluating at fixed primes above 2 and 5 gives a surjection to $\mathbf F_3^2$. Indeed the two constructed characters are nonzero at 2 and have respectively nonzero and zero values at 5. Each of the nine value pairs has $3^{r-2}$ preimages. Six pairs have first value nonzero. Two have first value zero and second nonzero. Modding out by the two nonzero scalars on each character line, and recalling that 3 ramifies, yields respectively $3^{r-1}$ cubics first inert at 2 and $3^{r-2}$ first inert at 5. The remaining $(3^{r-2}-1)/2$ have first prime above 5. In particular $C_3^2$ occurs exactly when **three** cubics are first inert at 2 and **no** cubic first inert at 2 or 5 lifts to order nine. The first condition forces $r=2$. At that rank these two primes cover every line. [Cubic-character correspondence and the rank test](FirstInertPrimes.md) · [Lean fiber counts](SexticCharacterDigits.lean)

There are 900 unordered pairs of distinct cubics of the same discriminant both first inert at 2, and 78 both first inert at 5. Imposing $9\parallel h(D)$ leaves exactly **57 pairs**, all first inert at 2. Their discriminants are the 19 elementary-group fields, each with three such pairs. The conditional mean of three here reflects our family selection. The target average over the full class-number slice is $1/3$. [Unrestricted slice and its target](FirstInertPrimes.md)

For the computation let $n$ be the prime-to-three part of the certified class number. Raising a reduced form and every class-group generator to the $n$th power kills the prime-to-three part and preserves all 3-primary information. Exact form composition tabulates this group's coordinates modulo three. At a split prime $q$, either prime ideal above $q$ gives the same vanishing test on a cubic character. We check primes in order. On factors of orders $3^{e_i}$, a character with coordinates $(c_i)$ has maximum lift exponent $\min_{c_i\ne0}e_i$. The GP verifier checks all character lines, their multiplicities at 2 and 5, the sizes of the spaces at every lift depth, and the individual output rows. [Reproducible form calculation](check-sextic-character-law.gp) · [Character lifting argument](FirstInertPrimes.md)

## Reproducing the finite results

| Full 3-Sylow group | Fields | Full 3-Sylow group | Fields |
|---|---:|---|---:|
| $C_3^2$ | 19 | $C_{729}\times C_3$ | 1 |
| $C_9\times C_3$ | 14 | $C_3^3$ | 1 |
| $C_9^2$ | 2 | $C_{81}\times C_3^2$ | 1 |
| $C_{27}\times C_3$ | 5 | $C_3^4$ | 1 |
| $C_{81}\times C_3$ | 1 | $C_{27}\times C_3^3$ | 1 |

The table includes every distinct discriminant in the specified parameter sector with $|D|\le10^{15}$. The two rank-four examples are $D=-239126936213271$ for $C_3^4$ and $D=-359883708591$ for $C_{27}\times C_3^3$. At $D=-2024612045751$ the factor $C_{729}$ occurs. The 46 residues of $S$ modulo 27 comprise 27 zeros, ten nines and nine eighteens.

From this directory compile the C++ file with a C++17 compiler and optimization. With no argument the program regenerates the entire TSV through $10^{15}$. It visits 162,011,941 odd traces and finds 46,288,565 positive norm weights. The GP verifier enumerates the parameter pairs independently. It compares the character sum, the norm formula and the class number on all 191 squarefree $d\equiv13\bmod24$ through 5,000. It also tests all pairs modulo $p^2$ for $p=7,11,13,17,19$. [C++ census](check-sextic-norm-sums.cpp) · [Exact output](SexticNormCensus.tsv) · [PARI/GP verification](check-sextic-character-law.gp)

For all 46 fields, GP uses PARI to propose generators, checks the form discriminants and relations, and tests one vector on every projective line in the proposed group's $p$-torsion for each $p$ dividing its order. A nonzero kernel would contain such a line. This proves the size $h_0$ of the generated subgroup by exact form composition. The Python check separately counts possible primitive least ideals to give an integer upper bound $U_D$ for the full class number. It finds $h_0\le h(D)\le U_D<2h_0$ in all 46 cases, so the index is one. The largest ratio is $985152/498924<1.975$. This verifies the full class groups independently of the ternary norm formula and of any assumption supporting PARI's generator search. [Independent integer bounds](check-sextic-class-bounds.py) · [Proof of the class-number bound](PrimitiveIdealClassCertificates.md#a-deterministic-upper-bound)

Seven supporting declarations passed Lean 4.33.1 and its axiom audit. They cover the Eisenstein norm identity, ramification at three, the elementary residue test, the necessary short-sum agreement condition, the two-sign Fourier identity, equal sizes of surjective fibers, and the two evaluation counts. The asymptotic arguments above are written mathematics. The site submission and credit records are tracked in the checkpoint. [Lean source](SexticCharacterDigits.lean) · [Activity draft](SexticCharacterDigitsActivity.txt) · [Submission receipts and open obligations](Resume.md)

Syxtek (GitHub **Atlascassiel**) with Codex. The field construction draws on Craig and Hasse. The analytic inputs above are due to Gross, Krishnamoorthy, Weil, Greaves, Helfgott, Salberger, Stewart, Xiao, Granville and Soundararajan. On the problem Activity, @perturbedmuffin identified the gap between mean 3-torsion and the higher information required by the conjecture. The frequencies over all imaginary quadratic fields, for every odd prime and full group type, remain open. [Problem and contributor Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
