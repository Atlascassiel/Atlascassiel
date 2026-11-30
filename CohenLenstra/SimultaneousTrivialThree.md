# Two imaginary quadratic fields with trivial 3-Sylow groups

Fix a prime $q\equiv1\pmod4$. For at least $c_qX^{5/6}$ negative fundamental discriminants $D$ with $|D|\le X$ and $q\nmid D$, **both** $\mathbf Q(\sqrt D)$ and $\mathbf Q(\sqrt{qD})$ have trivial 3-Sylow class group. In fact the number of pairs where both groups are trivial exceeds the number where both are nontrivial by at least this order of magnitude. Here $c_q>0$ and $X$ is sufficiently large. The proof uses the secondary term in the cubic-field count. The leading terms alone cancel. [Bhargava, Taniguchi and Thorne, Theorems 1.2 and 1.3](https://arxiv.org/pdf/2107.12819) · [Byeon's related result starting with a positive discriminant](https://www.math.snu.ac.kr/~dhbyeon/19_scholz.pdf)

This addresses the trivial group in the original problem at $p=3$ and imposes a second condition on its quadratic twist. The exact conjectural proportion for the single field is $\prod_{j\ge1}(1-3^{-j})$. The following lower bound leaves that limit open.

## The finite identity

Let $m(D)$ count cubic fields with field discriminant $D$. By Hasse's correspondence it equals $(|\mathrm{Cl}(D)[3]|-1)/2$. Thus $m(D)=0$ exactly when the 3-Sylow group is trivial. Write $N$ for the number of allowed $D$, $Z_{00}$ for the count with $m(D)=m(qD)=0$, and $Z_{++}$ for the count with both positive. Let $M_1=\sum m(D)$ and $M_2=\sum m(qD)$ on that same sample. Write $(u-1)_+=\max(u-1,0)$. Then

$$Z_{00}-Z_{++}
=N-M_1-M_2+\sum_D\big((m(D)-1)_+ +(m(qD)-1)_+\big).$$

For each field, the indicator of a positive count is $m-(m-1)_+$. Substituting in the pair of indicators proves the identity. In particular $N-M_1-M_2$ is a lower bound. Through $X=10{,}000$ at $q=5$, the figures are $N=2534$, $Z_{00}=1029$, $Z_{++}=276$, $M_1=901$, $M_2=934$, and 54 repeats. Both sides equal 753. I checked five primes using cubic fields and quadratic forms independently. [Finite identity in Lean](PairedTrivialSylow.lean) · [PARI reproduction](check-paired-trivial.gp)

## Why the second term survives

Multiplication by $q$ gives an exact bijection from the fundamental discriminants in the sample to negative fundamental discriminants divisible by $q$ through $qX$. The condition $q\equiv1\bmod4$ preserves the discriminant rule at two. An odd prime dividing a fundamental discriminant has valuation one. Thus $M_1$ counts negative fundamental cubic discriminants unramified at $q$ through $X$, with their multiplicities, and $M_2$ counts the ramified ones through $qX$.

Put $\kappa=3/\pi^2$. The number of all negative fundamental discriminants up to $X$ is $\kappa X+O(\sqrt X)$. The bijection and successive subtraction at $X/q,X/q^2,\ldots$ give $N=\kappa Xq/(q+1)+O(\sqrt X)$ with an absolute error constant. In the negative fundamental cubic count the unrestricted leading coefficient is $\kappa/2$ and the secondary coefficient is $-\sqrt3\,b$, with

$$ b=\frac{-4\zeta(1/3)}{5\Gamma(2/3)^3}
  \prod_\ell\left(1-\frac{\ell^{1/3}+1}{\ell(\ell+1)}\right)>0. $$

The unramified and partially ramified local leading weights are in the ratio $q:1$. For the secondary weights put $t=q^{-1/3}$, $U=(1+t)(1+t^2)$ and $R=t^3(1+t)^2$. Their ratio is $U:R$ by the local mass table. All other primes have the usual fundamental-discriminant condition. The two leading terms add to $\kappa Xq/(q+1)$, and the two secondary terms have the same sign. Consequently

$$N-M_1-M_2=\sqrt3\,b\,\frac{U+q^{5/6}R}{U+R}X^{5/6}
  +O_\epsilon\big((qX)^{2/3+\epsilon}q^{2/3}+\sqrt X\big).$$

The error factor $q^{2/3}$ is the one in Theorem 1.3 for a union of splitting types. For fixed $q$ this proves the claim. The factor multiplying $\sqrt3\,b$ exceeds one. It is about 1.53948 at $q=5$. The conclusion is uniform, with one positive lower constant, for $q\le X^{1/8-\delta}$ and any fixed $0<\delta<1/8$. Choose $\epsilon$ sufficiently small relative to $\delta$. [Local mass table, equation (7), and fundamental-discriminant count](https://arxiv.org/pdf/2107.12819) · [Signs and normalization of the secondary coefficient](ReflectionWeights.md)

For fixed $q$ the same inequality applies to every interval $X<|D|\le X+H$. The counting error at its two endpoints is $O_{q,\epsilon}(X^{2/3+\epsilon})$ for $H\le X$. The secondary term changes by at least a positive constant times $H X^{-1/6}$. Thus every such interval with $X^{5/6+\delta}\le H\le X$ contains $\gg_{q,\delta} H X^{-1/6}$ pairs with both groups trivial, for all sufficiently large $X$.

For any fixed odd squarefree $q>1$ with $q\equiv1\bmod4$, the same bijection uses $\gcd(D,q)=1$ in the source and $q\mid D'$ in the image. The local conditions factor over primes $p\mid q$. In the displayed formula the relative coefficient becomes

$$\prod_{p\mid q}\frac{U_p}{U_p+R_p}
+q^{5/6}\prod_{p\mid q}\frac{R_p}{U_p+R_p},$$

where $U_p,R_p$ are the above expressions evaluated at $p$. Each of the two leading coefficients, after scaling the second cutoff, is $\tfrac12\kappa\prod_{p\mid q}p/(p+1)$. The quadratic count has twice this coefficient with an $O_q(\sqrt X)$ error by squarefree counting in finitely many residue classes. This proves the fixed composite case, including $q=21$ and $33$ in the finite check.

## The real mirrors and the degree-eight field

Scholz's reflection theorem says the 3-rank of the real mirror of an imaginary quadratic field is at most the 3-rank of the imaginary field. Both real mirrors therefore have trivial 3-parts in every pair counted above. Discard the finitely many $D$ for which the squareclasses of $q,-3,D$ are dependent. Put

$$B=\mathbf Q(\sqrt q,\sqrt{-3}),\qquad L=B(\sqrt D).$$

The entire 3-Sylow group of $L$ is isomorphic to the 3-Sylow group of $B$. Indeed for a multiquadratic extension the odd-primary class group is the product of the odd-primary groups of its quadratic subfields over $\mathbf Q$. One can see this from the character idempotents of the elementary abelian 2-group acting on the 3-part. Extension of ideals identifies the invariant part for each subgroup with the class group of the fixed field at three. The norm composed with extension is multiplication by a power of two, which is invertible there. The four additional quadratic subfields are the two imaginary fields and their two real mirrors, all with trivial 3-part. [Scholz reflection](https://www.math.u-bordeaux.fr/~kbelabas/research/mean3-99.pdf) · [Lemmermeyer on odd class groups in biquadratic extensions](https://bibliotekanauki.pl/articles/1391635.pdf)

For fixed $q$, the conductor-discriminant formula gives $|\operatorname{Disc}L|\ll_q |D|^4$, as four of its seven quadratic subfields vary and each has discriminant $O_q(|D|)$. Each $L$ contains only seven quadratic subfields, so the multiplicity from $D$ is bounded. There are consequently $\gg_q Y^{5/24}$ distinct such degree-eight fields through absolute discriminant $Y$. At $q=5$ their 3-part is trivial. At $q=29$ it is $C_3$. With $D=-7$, PARI certified the two conclusions directly in degree eight. The degree-eight discriminants are 121,550,625 and 137,552,716,161 respectively. [Class-group certificates for both examples](check-paired-trivial.gp)

Muneeswaran, Krishnamoorthy and Bhakta also study imaginary biquadratic fields. Their Theorem 4 varies both parameters and gives a positive proportion in an elongated rectangle. The arguments here fix the real squareclass and the base field $B$ before varying the imaginary discriminant. [Their Theorem 4 and parameter range](https://arxiv.org/pdf/2411.08772)

## More simultaneous twists at the threshold

Choose fixed positive odd squarefree integers $t_i$ and signs $\epsilon_i$ giving distinct signed twists. Let $d$ vary over positive odd squarefree integers coprime to all $t_i$. The fields $\mathbf Q(\sqrt{\epsilon_i\,2t_i d})$ have fundamental discriminants $\epsilon_i\,8t_i d$. Write $a$ for the number of negative signs and $b_+$ for the number of positive signs. If $3a+b_+<6$, a positive lower proportion of these parameters gives trivial 3-parts in all the fields. At the threshold $3a+b_+=6$, at least $c X^{5/6}$ parameters $d\le X$ give trivial 3-parts in all the fields. This includes two imaginary twists, one imaginary and three real twists, and six real twists.

For each projection the image is exactly the fundamental discriminants of its sign with 2-adic valuation three, with all primes of $t_i$ ramified, and with the other primes dividing $\prod_j t_j$ unramified. This gives fixed local specifications in the cubic-field count. If $M$ denotes the common parameter count, the mean leading terms for the numbers of cubic companions sum to $(a/2+b_+/6)M$. This follows from the imaginary and real first means, respectively 2 and $4/3$ for the size of the 3-torsion. Each individual cubic count has a strictly negative secondary coefficient. The integral defining every allowed local secondary mass is positive. The squarefree parameter count has error $O(\sqrt X)$ for the fixed twists. Subtracting the sum of the cubic counts from $M$ proves both conclusions by the union bound. Byeon's simultaneous indivisibility arguments use the first means. At equality the secondary term supplies the stated count. [Byeon's real-twist argument](https://www.math.snu.ac.kr/~dhbyeon/54_3_rational_5_r.pdf) · [Secondary terms with prescribed local algebras](https://arxiv.org/pdf/2107.12819)

The same counts hold for any fixed, distinct, signed squarefree integers $s_i$, including even ones, with fields $\mathbf Q(\sqrt{s_i d})$. Take squarefree $d\equiv7\bmod8$ coprime to all $s_i$. Each discriminant is then $c_i s_i d$ for a fixed $c_i\in\{1,4\}$. The 2-adic squareclass of $s_i d$ identifies the chosen residue of $d$ modulo eight. At each odd prime dividing some $s_j$, require ramification exactly when it divides $s_i$. These local conditions describe the image in each projection in both directions. At two the main weights for each quadratic squareclass in the cubic count are proportional to the quadratic weights. For a ramified quadratic algebra $F$ the sole cubic algebra is $F\times\mathbf Q_2$ with that same discriminant and automorphism count. For unramified resolvent the square class combines the fully split and inert cubic types, of weights $1/6+1/3$; the other unramified class has weight $1/2$. This verifies the main term comparison even at two. In particular every positive squarefree multiplier $s>1$ gives $\gg_s X^{5/6}$ distinct parameters for which both $\mathbf Q(\sqrt{-d})$ and $\mathbf Q(\sqrt{-s d})$ have trivial 3-part.

I also get simultaneous bounds for fixed additive shifts of radicands. For example $\gg X^{5/6}$ distinct real quadratic squareclasses occur as the product of two consecutive radicands $n,n+1$ for which both imaginary class groups have trivial 3-part. [Shifted fields, rank thresholds and multiplicity proof](ShiftedThreeRanks.md)

Syxtek (GitHub **Atlascassiel**), working with Codex. The asymptotic estimates are written deductions from the cited counting theorems. The finite identity, local factors and numerical examples have separate checks. The full Cohen–Lenstra statement remains open.
