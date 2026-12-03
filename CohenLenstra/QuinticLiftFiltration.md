# Recovering the entire 5-class group from unramified lifts

For the fixed elliptic curve $E=X_0(11)$, two tests identify the imaginary quadratic fields whose 5-primary class group is exactly $C_5\times C_5$. Both tests take place in the 5-Selmer group of the quadratic twist. They apply to every negative fundamental discriminant $D$, including twists of high rational rank. The class number can be omitted from the test.

Let $F_1$ consist of the Selmer classes whose two coordinates are unramified characters and virtual units as defined below. Let $F_2$ consist of the classes for which these coordinates lift to order 25 with the same unramified conditions. Then the exact group is $C_5\times C_5$ if and only if
$$
3\leq\dim_{\mathbf F_5} F_1\leq4,\qquad F_2=0.
$$
For example, $D=-12451$ and $D=-50783$ both give dimension three at the first level. At the second level the dimensions are zero and one. Their 5-primary groups are $C_5^2$ and $C_{25}\times C_5$ respectively. The latter has class number 250. The first and second levels together exclude it without a separate class-number test. [Reproduce the comparison](check-quintic-lift-filtration.gp) · [Earlier descent on the conductor-eleven curve](QuinticSelmerObstruction.md)

## The lift spaces

Take $K=\mathbf Q(\sqrt D)$ and $A=\mathrm{Cl}(K)$, the ideal class group. A virtual unit of level $m$ is a class of $\alpha\in K^\times/K^{\times m}$ for which the valuation at every finite prime is a multiple of $m$. Write $\mathcal V_m$ for this group. For $m=5^k$, sending $\alpha$ to the ideal class of the $m$th root of its principal ideal identifies $\mathcal V_m$ with $A[m]$. Indeed every ideal class killed by $m$ gives such a generator. The kernel is the group of ordinary units modulo their $m$th powers, which is trivial in every imaginary quadratic field for these $m$.

Use the splitting $E[5]\simeq C_5\oplus\mu_5$ over $\mathbf Q$ described by Fisher. Over $K$ take the minus part for complex conjugation to obtain the cohomology of the twist. Unramified characters and virtual units are anti-invariant. On ideals this follows from the principal norm. If $(\alpha)=I^m$, the norm of $\alpha$ is the $m$th power of the positive rational norm of $I$. Define $U_k$ and $W_k$ to be the respective images of
$$
\operatorname{Hom}(A,\mathbf Z/5^k)\longrightarrow\operatorname{Hom}(A,\mathbf F_5),
\qquad
\mathcal V_{5^k}\longrightarrow\mathcal V_5.
$$
The maps reduce the character and the element respectively. Class field theory places both images in the two global coordinates. Define $F_k$ as the intersection of $U_k\oplus W_k$ with the full 5-Selmer group of $E^D$. Thus $F_1\supset F_2\supset\cdots$. These are lifts in the two indicated coefficient groups. A lift to the elliptic curve's $5^k$-Selmer group would require additional conditions on $E[5^k]$. [Fisher's descent and coefficient groups](https://www.dpmms.cam.ac.uk/~taf1000/papers/desc11.pdf#page=7) · [Česnavičius, the class group and the flat-cohomology calculation for this curve](https://www.imo.universite-paris-saclay.fr/~kestutis.cesnavicius/selmer-flat.pdf#page=6)

Write $A_5\simeq\bigoplus_i C_{5^{e_i}}$ and $r_k=\#\{i:e_i\ge k\}$. Both $U_k$ and $W_k$ have dimension $r_k$. On a cyclic group of order $n$, a character to $\mathbf Z/5^k$ sends a generator to a residue $z$ satisfying $nz=0$. Its reduction can be nonzero exactly when $5^k\mid n$. For virtual units, the map on ideal classes is $I\mapsto I^{5^{k-1}}$ from $A[5^k]$ to $A[5]$. A cyclic factor of order $5^e$ therefore contributes one dimension exactly when $e\ge k$. This also explains how the two tests detect components of order greater than 25.

## Why one local equation suffices

Away from 11, the constant coordinate is unramified and the multiplicative coordinate has valuations divisible by five. Both already satisfy the Selmer conditions, including at 5. If 11 is inert or ramified, the two twisted local cohomology groups at 11 vanish. Then $F_k=U_k\oplus W_k$ for every $k$. [Full local descent proof](QuinticSelmerObstruction.md#why-two-local-spaces-must-match)

If 11 splits, identify the two coefficient lines at one prime $\lambda$ above 11 using a local primitive fifth root of unity. Both coordinates of $U_k\oplus W_k$ land in the **same one-dimensional unramified cohomology space**. This holds for characters by definition. For virtual units, remove a local fifth power of a uniformizer. Taking a fifth root of the remaining unit gives an unramified extension, as follows by lifting a root from a finite residue extension at 11. The condition at the conjugate prime follows by anti-invariance. The full Tate-curve condition requires one coordinate to equal a fixed nonzero multiple of the other. On these unramified images the difference is a single linear functional. Its kernel is $F_k$. Thus, with $d_k=\dim F_k$,
$$
d_k=2r_k-\epsilon_k,\qquad \epsilon_k\in\{0,1\},
\qquad r_k=\left\lceil d_k/2\right\rceil .
$$
The equality also holds in the nonsplit case with $\epsilon_k=0$. In particular, $F_k\ne0$ exactly when the class group has an element of order $5^k$. Subtracting $r_{k+1}$ from $r_k$ gives the exact number of cyclic factors of order $5^k$. A proposed group of exponent $5^b$ requires just the first $b+1$ tests, including $F_{b+1}=0$. For $C_5^2$ the two requirements are $r_1=2$ and $r_2=0$. [Six supporting Lean lemmas](QuinticLiftFiltration.lean)

## Long lifts on twists of rational rank zero

Fix $k\ge1$. There is a constant $c_k>0$ such that for all sufficiently large $X$, at least
$$
c_k\,X^{1/2+1/(2\cdot5^k)}/(\log X)^2
$$
negative fundamental discriminants of absolute value at most $X$ have all the following properties. The prime 11 is inert, $L(E^D,1)\ne0$, the rational rank is zero, the Tate–Shafarevich group is finite, and $F_k$ has dimension at least two. On these twists the whole 5-Selmer group maps isomorphically onto $\operatorname{Sha}(E^D)[5]$. In particular the two order-five classes, one in each coordinate, have unramified lifts to level $5^k$ in the sense just defined.

To see the count, fix the nonvanishing construction of Antal Balog and Ken Ono for $X_0(11)$ in their Theorem 2, proof of §4 and Example 2. It supplies fixed $M=M_1M_2$, a Galois extension and a Frobenius conjugacy class such that every product of an even number of distinct allowed primes, times $-M$, has nonzero central value. The primes exclude those dividing $55M$. They have a common residue modulo 4 and a common quadratic character at 11. Their product has quadratic character $+1$ at 11 and is $1$ modulo 4. The fixed factor satisfies $M\equiv1\bmod24$ and $(-M/11)=-1$. The fundamental discriminant is therefore $-4M$ times the product. Kolyvagin's theorem gives rank zero and finite Tate–Shafarevich group in this construction. [Balog and Ono, §4, proof of Theorem 2 and Example 2](https://uva.theopenscholar.com/files/ken-ono/files/077.pdf#page=10)

Keep that same nonvanishing construction and apply their Theorem 1 with $\ell=5^k$. Its restriction on primes dividing $(M,\ell\Delta)$ is unchanged because 5 is the only prime dividing $\ell$. In the proof each product has $2\ell$ different allowed primes. Lemma 6.2 supplies an element of order divisible by $\ell$, so the class group has an element of exact order $5^k$. Theorem 5.1 and the end of §6 give the exponent $1/2+1/(2\ell)$ and the two logarithms. The fixed factors in the discriminant only change the constant. Since 11 is inert, the equality $d_k=2r_k$ proves the claim. This uses their exact-order construction in the proof, which is stronger than merely asking whether the group killed by $\ell$ is nonzero. [Balog and Ono, Theorem 5.1](https://uva.theopenscholar.com/files/ken-ono/files/077.pdf#page=12) · [Lemma 6.2 and the final field count](https://uva.theopenscholar.com/files/ken-ono/files/077.pdf#page=23)

This family also has a density obstruction. With the nonvanishing data held fixed, every prime outside the divisors of $22M$ that ramifies in a constructed quadratic field has the same prescribed quadratic character at 11. The primes of the opposite character have divergent sum of reciprocals by Dirichlet's theorem on primes in progressions. For any finite set of such primes, the upper density of integers divisible by none is bounded by the product of $1-1/p$. These products tend to zero. The entire union of these constructed families over all $k$ therefore has density zero. For every $k\ge2$ the certified long lift itself excludes exact group $C_5^2$.

## Three arithmetic estimates that would give positive density

There is a finite test for progress on the limiting frequency, valid for **every odd prime** $p$. For a quadratic field let $P_2$, $P_3$ and $M$ count distinct unramified abelian extensions over that field with Galois groups $C_p^2$, $C_p^3$ and $C_{p^2}\times C_p$, respectively. Count each extension once. Class field theory identifies these counts with the corresponding quotient kernels of the class group. For every field individually,
$$
P_2-(p^2+p+1)P_3-M\ \le\ \mathbf1_{A_p\simeq C_p^2}\ \le\ P_2 .
$$

To prove it, identify $P_j$ with the number of $j$-dimensional subspaces of the character space $\operatorname{Hom}(A,\mathbf F_p)$. At rank below two all three counts vanish. At rank two there is one plane. If the exponent is $p$ the group is exactly $C_p^2$. If the exponent exceeds $p$, the group admits a quotient $C_{p^2}\times C_p$. At rank three or higher every plane lies in some three-dimensional subspace and each such space contains $p^2+p+1$ planes. This proves the lower bound. A field with exact group $C_p^2$ has one plane, proving the upper bound. Among bounds of this displayed form the two subtracted coefficients are individually smallest possible on abstract class groups. The groups $C_p^3$ and $C_{p^2}\times C_p$ force them separately.

This gives a quantitative intermediate goal. Suppose the three **arithmetic** mean numbers of surjections to the displayed groups tend to one. Each kernel gives exactly as many surjections as its quotient has automorphisms. The three automorphism counts are $|\mathrm{GL}_2(\mathbf F_p)|$, $|\mathrm{GL}_3(\mathbf F_p)|$ and $p^3(p-1)^2$. For the last count, choose the image of the order-$p^2$ generator and then a point outside its order-$p$ line in the subgroup killed by $p$. Averaging the displayed inequality gives
$$
\liminf_{X\to\infty}\Pr_X(A_p\simeq C_p^2)
\ \ge\ \frac{p-2}{p(p-1)^3(p+1)} .
$$
The matching upper bound on the limsup is $1/|\mathrm{GL}_2(\mathbf F_p)|$. Here $\Pr_X$ weights all negative fundamental discriminants of magnitude at most $X$ equally. At $p=5$ the three hypothetical means would give a lower bound of $1/640$ and an upper bound of $1/480$. The exact predicted frequency is about one in 631.3. The arithmetic moment assumptions remain unproved here. More generally, proving just a positive lower limit for the average of the single signed combination in the display would already prove positive lower density. [Wood on surjection moments and the Cohen–Lenstra model](https://arxiv.org/abs/1504.04391)

For all 30,392 fields in the census the sums of $(P_2,P_3,M)$ are $(39,0,2)$ at five. The unconditional lower bound gives $39-31\cdot0-2=37$, equal to the independently counted exact total. The verifier also tested the inequality on 180 pairs of first and second ranks at five odd primes and checked both optimal coefficients. [Reproduce the quotient counts](check-quintic-lift-filtration.gp)

## Checks and remaining estimate

PARI counted class numbers by primitive reduced binary quadratic forms through $|D|=100000$. Of all 30,392 fields, 23,667 had class number coprime to 5. For all other 6,725 it certified the whole class group. At each of the 3,145 split fields in this latter set it computed the Artin values of a prime over 11, the residue coordinates of generators of principal ideal powers, and the nullity of the resulting row for all four possible nonzero Tate scalars. Reconstructing the cyclic factors from these dimensions agreed with the certified group in every case. The certificate supplies a basis for this local calculation. It is a finite consistency check on the written proof. [Verifier and worked examples](check-quintic-lift-filtration.gp)

The order check has a second implementation. I composed all 668,270 reduced forms in those 6,725 fields and counted the classes killed by $5^k$ for $k=1,2,3,4$. Dividing consecutive counts gave $5^{\lceil d_k/2\rceil}$ for each field and level. This second calculation uses the quadratic forms themselves and does not read the class-group decomposition, its generators, or the local rows.

| Exact 5-primary group | All fields through 100,000 |
|---|---:|
| Trivial | 23,667 |
| $C_5$ | 5,694 |
| $C_{25}$ | 932 |
| $C_5\times C_5$ | 37 |
| $C_{125}$ | 60 |
| $C_{25}\times C_5$ | 2 |

The two fields with group $C_{25}\times C_5$ both passed the first test and failed the second. The matched pair from the previous calculation, $D=-25747$ and $D=-12451$, gave $(d_1,d_2)=(2,2)$ and $(3,0)$. Three inert fields of rational rank zero give another check. At $D=-724,-5204,-174164$ the whole $\operatorname{Sha}[5]$ is isomorphic to $C_5^2$ each time. The *class groups* have cyclic 5-parts of orders 5, 25 and 125 respectively. Their nonzero subspaces $F_k$ persist for exactly one, two and three levels. [Definitions and reproducible checks](check-quintic-lift-filtration.gp)

The remaining question for $C_5^2$ is the limiting proportion, over **all** negative fundamental discriminants, with $3\le d_1\le4$ and $d_2=0$. The conjecture predicts $\prod_{j\ge1}(1-5^{-j})/480$. The identity above removes the prior class-number restriction and the density-zero error term. It gives no asymptotic independence or main term for the two tests. The other 5-primary shapes have analogous finite tests, and the original question also includes every other odd prime. [Exact Lean target and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

Syxtek (GitHub **Atlascassiel**), working with Codex. Tom Fisher and Kęstutis Česnavičius provide the underlying descent and flat-cohomology comparison. Antal Balog and Ken Ono provide the nonvanishing and circle-method field count, drawing on K. Soundararajan's ideal-order criterion and V. Kolyvagin's rank-zero theorem. **perturbedmuffin** contributed the earlier first-moment observation and **xor2k** holds the earlier R3.H3 filing.
