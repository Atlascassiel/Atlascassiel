# How many fields occur before every large cutoff?

Fix an odd prime $p\le17$ and an exponent $e\ge1$. Let $N(X)$ count imaginary quadratic fields of absolute fundamental discriminant at most $X$ whose entire $p$-primary class group is cyclic of order $k=p^e$. I obtain, for **every sufficiently large** $X$,

$$N(X)\ \gg_{p,e}\ \frac{\log X}{\log\log X}.$$

The implied positive constant and the threshold can depend on the fixed data. The bound holds with 2 inert for $p\le13$, and separately in each of the four previously constructed families at 3. At every odd prime, the same bound holds for the larger family with a marked class of order $p^e$ and cyclic subgroup of index at most $p^{c(p,S)}$, with any fixed finite set $S$ required to split. It also permits any additional fixed set of odd primes to be unramified. This counts distinct fields. The earlier construction gives a pairwise coprime sequence separately. The predicted fraction across all discriminants remains open. [Prime-by-prime witnesses](UniformFrobenius.md) · [Local conditions at three](SplittingAtTwo.md) · [Earlier power bounds along a sequence](CyclicCountGrowth.md)

## Prime counts used in the proof

In each construction fix its finite Galois extension $L/\mathbb Q$ and a conjugacy class $C$ of relative size $\eta>0$. At each admissible prime $q$ in this class there is a witness field with $D<4q^k$. The prime $q$ splits and its ideal class has exact order $k$. Each odd prime $\ell\mid D$ satisfies $(q/\ell)=1$, by the norm identity $4q^k=t^2+Df^2$ and $q\nmid D$. Here $(q/\ell)$ is the Legendre symbol. Every witness discriminant avoids the **odd** ramification primes of $L$, by the local properties of the corresponding modular construction. The only possible common ramification prime needed below is 2. The number of ideal classes of exact order $k$ is bounded by a fixed $W$, for example $W=p^{e+c}$ in the bounded-index family. No witness has $D=4$ or $8$, since the two fields have class number one.

One may take $N$ to count only witness fields produced by these rules. Adding fixed nonsquare requirements at new odd primes preserves a positive Frobenius class by disjoint ramification and excludes these primes from $D$. Any finite exceptional base primes can also be removed this way. For a specified exceptional prime $q_0$, use a new odd prime at which $q_0$ is a nonzero square, then prescribe a nonsquare there. This choice is possible by Dirichlet's theorem.

I use Theorem 1.4 of Thorner and Zaman twice. For a Galois extension with group $G$, an abelian subgroup $A$ meeting a class $U$, fixed field $F$, and maximum conductor norm $Q_A$ of its characters, their formula counts primes through $Y$ with class $U$. Its main term is

$$\frac{|U|}{|G|}\left(\operatorname{Li}(Y)-\chi_1(u)\operatorname{Li}(Y^{\beta_1})\right),\qquad u\in U\cap A.$$

The second term is absent unless there is a single exceptional real character with a real zero $\beta_1$ near one. For bounded $[F:\mathbb Q]$, the relative error is at most $1/4$ for all sufficiently large $Y$ when $D_F Q_A[F:\mathbb Q]^{[F:\mathbb Q]}\le Y^\delta$ with a sufficiently small fixed $\delta>0$. The same $A$ can be used for many classes $U$, so the exceptional character is the same for all of them. Here $\operatorname{Li}(Y)$ is asymptotic to $Y/\log Y$. [Thorner and Zaman, Theorem 1.4](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=6)

## Excluding the small discriminants

Write $h_D$ for the imaginary quadratic class number. Choose a fixed $B$ so large that $h_D>1000W/\eta$ whenever $D>B$. Siegel's class-number lower bound gives $h_D\gg D^{1/4}$, with an ineffective positive constant. Let $P_0$ contain all odd primes through $B$ outside the ramification of $L$. Prescribe a nonsquare at every member of $P_0$. This makes every witness coprime to their product. The constant $B$ was chosen using the original $\eta$. [Siegel's bound, as stated by Beckwith](https://research-information.bris.ac.uk/ws/files/202779400/Full_text_PDF_final_published_version_.pdf)

Set $X=4Y^k$ and $Z=(\log Y)^8$. Suppose the number $n$ of witness fields through $X$ is at most $a\log Y/\log\log Y$, for a sufficiently small constant $a>0$ to be chosen. Among these fields keep those with $D\le Z$ coprime to the primes in $P_0$. For each, choose two distinct odd prime divisors of $D$, or choose its sole odd prime divisor if there is only one. Let $P$ be their union, $m=|P|\le2n$, and $M=\prod_{\ell\in P_0\cup P}\ell$. Then $\log M\le O_{P_0}(1)+2n\log Z\le O_{P_0}(1)+16a\log Y$.

The fields $\mathbb Q(\sqrt{\ell^*})$, where $\ell^*=(-1)^{(\ell-1)/2}\ell$, read the individual symbols $(q/\ell)$. Their odd prime discriminants give independent quadratic characters, unramified at 2 and disjoint from $L$. Indeed their compositum $V$ ramifies only at the selected primes, and $V\cap L$ is unramified at all finite primes, hence is $\mathbb Q$. In $LV$ use the abelian subgroup $\langle g\rangle\times\mathrm{Gal}(V/\mathbb Q)$ for any $g\in C$. Its fixed field is $L^{\langle g\rangle}$, independent of $P$. Character conductor norms are $\ll_L M^{[L:\mathbb Q]}$: the variable quadratic characters ramify tamely only at the selected odd primes, with exponent at most one over this unramified base.

There is a sign pattern on $P$, all negative with at most **one** sign changed, for which the number of primes in the prescribed class and signs is at least

$$\tfrac13\,\eta\,2^{-|P_0|-m}\operatorname{Li}(Y). \tag{1}$$

Keep all signs on $P_0$ negative. If the exceptional character is nontrivial on a coordinate in $P$, start with all negative signs. If its value is $+1$ on the chosen element, flip one coordinate on which it is nontrivial. Its value becomes $-1$, so its contribution increases the main term. If it is trivial on $P$, it is one of a fixed finite list of characters over the fixed base field. Their real zeros are bounded away from one and their contribution is $o(\operatorname{Li}(Y))$ as $Y$ grows. This includes the case of the trivial character using the pole at one. Taking $a$ small makes the uniform error bound apply. This proves (1) including a possible exceptional zero.

A field with two chosen divisors cannot supply one of these primes, since at least one chosen sign is negative. A surviving $D\le Z$ must have the flipped prime $\ell$ as its **only** odd divisor. For fixed $\ell$ there are at most two such fundamental discriminants. One is $-8\ell$ and the other is $-\ell$ or $-4\ell$ according to $\ell\bmod4$. They all have $D>B$.

## Bounding the primes any surviving field can supply

Let $P_-$ consist of the primes in $P_0\cup P$ with prescribed negative sign and form $V_-$ from them. A supplying $D$ is coprime to these odd primes. Its Hilbert class field $H_D$ ramifies over $\mathbb Q$ only at primes dividing $D$. Thus $H_D$ and $V_-$ are disjoint over $\mathbb Q$, even when $D$ is even. The group of $H_D$ over the quadratic field is its ideal class group, and conjugation acts by inversion. In $H_D V_-$ take this class group times $\mathrm{Gal}(V_-/\mathbb Q)$ as the abelian subgroup. Its fixed field is the quadratic field of discriminant $-D$. The class-group characters are unramified and the variable character conductor norms are at most $M^2$. [Hilbert class fields and Artin reciprocity, Milne](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

For $D\le Y^\nu$, choose the fixed $\nu>0$ and $a$ small enough for the prime theorem with $4DM^2\le Y^\delta$. Sum its upper bound over the inversion classes of the at most $W$ allowed ideal classes. Drop the fixed condition on $L$ and the possible single positive sign for this upper bound. Regardless of the sign of any exceptional term, the resulting count for this field is at most

$$3\cdot 2^{-|P_-|}\frac{W}{2h_D}\operatorname{Li}(Y)
\ \le\ 3\cdot 2^{-|P_0|-m}\frac{W}{h_D}\operatorname{Li}(Y). \tag{2}$$

Consequently the at most two surviving small fields account for less than one tenth of (1). For $Z<D\le Y^\nu$, the sum of the bounds (2), relative to (1), is $O_{L,W}(nZ^{-1/4})=o(1)$ by Siegel's bound. There is no loss depending on $|P_0|$ in this comparison, so the choice of $B$ above is independent of the resulting number of fixed signs.

For $D>Y^\nu$, each field supplies at most $O_W(1+Y/\sqrt D)$ primes. To verify this, a reduced primitive form $Au^2+buv+cv^2$ representing a prime at most $Y$ must have $A\le Y$. For $v=0$ only the prime $A$ can occur. Otherwise $4Aq=(2Au+bv)^2+Dv^2$ gives $O(\sqrt{AY/D})$ nonzero choices for $v$ and $O(\sqrt{Y/A})$ choices of $u$ per $v$. At most $W$ forms are relevant. The entire large range therefore contributes $O_W(n(1+Y^{1-\nu/2}))$. This too is $o(1)$ times (1), since $m\le2n=O(\log Y/\log\log Y)$ and $2^m=Y^{o(1)}$.

Every prime counted in (1) has a supplying field with $D<4q^k\le X$. The three bounds leave primes uncovered. This contradiction gives the claimed unconditional lower bound at every sufficiently large $X$. In particular the $j$th distinct occurrence has absolute discriminant at most $\exp(O(j\log(2j)))$, by inserting $X=\exp(Aj\log(2j))$ with a large fixed $A$. The earlier pairwise coprime sequence has its own bound.

There is an effective version when the finite Frobenius extension, its class, and $W$ are specified. The effective solution of the imaginary quadratic class-number problem gives a computable $B$ beyond the discriminants with $h_D\le1000W/\eta$. For the medium range apply Tatuzawa's result with $\epsilon=1/16$ and the quadratic class-number formula. Above an effective threshold this gives $h_D\gg_{\rm eff}D^{7/16}$ with at most one exceptional discriminant. For that single discriminant use (2) and $h_D>1000W/\eta$, which costs less than one hundredth of (1). The other terms still tend effectively to zero. For the fixed characters on $\langle g\rangle$ and $P_0$ in (1), the effective fixed-field bound on a possible exceptional zero applies to $LV_0$, where $V_0$ is generated by the primes in $P_0$. The effective constants in Thorner and Zaman then suffice for the two prime estimates. This gives a computable search bound in principle. I have not evaluated its constant or its starting cutoff. [Goldfeld on effective solution of the class-number problem](https://www.math.columbia.edu/~goldfeld/GaussProblem.pdf) · [Tatuzawa, Theorem 2](https://www.jstage.jst.go.jp/article/jjm1924/21/0/21_0_163/_pdf/-char/en#page=2) · [Fixed-field zero bound and uniform prime theorem](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf)

## Letting the group order grow with the cutoff

The common Frobenius class for **all** exponents also gives an unconditional simultaneous bound. Fix $p$, its family of local conditions, and $0<\theta<1/2$. For every sufficiently large $X$ and **all** positive exponents with $k=p^e\le(\log\log X)^\theta$,

$$N_{p,e}(X)\ \gg_{p,S,\theta}\ \frac{\log X}{p^e\log\log X}.$$

The constant and starting cutoff here are independent of $e$. For example, $\theta=1/3$ gives the bound for every prime-power order through the cube root of $\log\log X$. The field family, $L$, $C$ and $\eta$ are fixed before choosing $e$. Only the ideal-class bound $W$ changes, and $W\le p^c k$ with fixed $c$. [The common Frobenius construction](UniformFrobenius.md)

Choose $\max(\theta,1/4)<\alpha<1/2$. Siegel gives $h_D\ge b_\alpha D^\alpha$ for a fixed $b_\alpha>0$. The initial prime cutoff can therefore be taken as $B=O_{p,S,\theta}(1+k^{1/\alpha})$. For $Y=(X/4)^{1/k}$ in the specified range, $\log\log Y\sim\log\log X$ uniformly and $B=o(\log\log Y)$. Chebyshev's prime bound gives $\log\prod_{\ell\in P_0}\ell=O(B)$. The proof of (1) needs one extra check because $P_0$ can now grow.

If the exceptional real character is nontrivial on $P$, the same single sign change applies. Otherwise it factors through $\langle g\rangle\times\mathrm{Gal}(V_0/\mathbb Q)$ over the fixed base $F=L^{\langle g\rangle}$. A nontrivial real character cuts out an extension $E/F$ of degree two. The conductor–discriminant formula gives $\log D_E=O_L(1+B)$, and $[E:\mathbb Q]\le2[L:\mathbb Q]$. Its possible zero is a zero of $\zeta_E$ by the abelian factorization. The fixed-degree effective bound for an exceptional zero gives $1-\beta_1\ge\exp(-O_L(1+B))$. A real zero outside the exceptional interval for $E$ already satisfies the stronger zero-free-region bound. The trivial character uses only $\zeta_F$. It follows that $(1-\beta_1)\log Y\to\infty$ uniformly, so even an adverse contribution from these coordinates is $o(\operatorname{Li}(Y))$. This preserves (1). [Stark's bound in equation (1-4) and the prime theorem](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf)

The remaining estimates are uniform in this range. The added $O(B)$ in $\log M$ is $o(\log Y)$. The medium range divided by (1) is $O_{p,S}(k n Z^{-1/4})=o(1)$ for $Z=(\log Y)^8$. In the large range the number of forms per field is at most $W$ and $Wn\,2^{|P_0|+m}=Y^{o(1)}$. The at most two small survivors retain the same bound relative to (1) by the choice of $B$. Thus $n\gg\log Y/\log\log Y$ with a common constant, which gives the displayed formula. This uniform argument uses an ineffective Siegel constant. It still counts far fewer fields than the conjectured linear main term at fixed group.

## A conditional bound with an explicit leading coefficient

Under the extended Riemann hypothesis used by Bach and Sorenson, the same counts obey

$$N(X)\ \ge\ \frac{\log X}{2k\log2}-O_{L,k}(\log\log X).$$

Choose **one** odd divisor from each of the $n$ witness discriminants through $X$. They are unramified in $L$. Prescribe a negative sign at every chosen divisor. These signs are compatible with $C$ in the compositum $E=LV$. Every prime in that class must supply a new field. Thus such a prime must exceed $(X/4)^{1/k}$, after fixing away the finite exceptional primes as above.

The degree of $E$ is at most $[L:\mathbb Q]2^n$. The conductor–discriminant formula for $V$ bounds its root discriminant by the product of the chosen primes, at most $X^n$. The compositum discriminant inequality then gives $\log D_E\ll_L 2^n(1+n\log X)$. The conditional least-prime theorem gives $q\le(4\log D_E+2.5[E:\mathbb Q]+5)^2\ll_L4^n(1+n\log X)^2$. Combining both bounds and taking logarithms gives the assertion, since for $n\le\log X$ the logarithm of the last factor is $O(\log\log X)$ and for larger $n$ the result is immediate. The unconditional proof above does not use this hypothesis. [Bach and Sorenson, Theorem 5.1](https://www.ams.org/mcom/1996-65-216/S0025-5718-96-00763-6/S0025-5718-96-00763-6.pdf#page=13)

## Example and verification

For $q=5$, the identity $4\cdot5^3=7^2+451$ gives discriminant $-451=-11\cdot41$. Its entire class group is $C_6$ and the split ideal above 5 has exact order three. Both $(5/11)$ and $(5/41)$ are $+1$. Prescribing a nonsquare at either prime excludes this field. This explains why choosing two divisors still excludes the field after changing one sign. At a prime discriminant such as $-23$ that argument has only one sign available, which is why (2) is also needed.

The PARI check covered all 9,125 negative fundamental discriminants of absolute value through 30,000, with 27,199 tests of single sign changes. The maximum number of discriminants with a given sole odd divisor was two. It tested 2,026 nontrivial character and fixed-sign cases, then independently computed 4,257 marked ideal orders and 8,717 Legendre symbols at ten base primes. The verification command after loading the file is `all_cutoff_checks(30000,113)`. The analytic bounds are paper proofs. The exact conjecture still needs a positive linear main term with the specified coefficient for every group. [Reproduce the finite checks](check-all-cutoffs.gp) · [Exact frequency criterion](CyclicCountGrowth.md#what-the-original-frequency-requires)

I derived the field-count application and ran the checks as Syxtek (Atlascassiel), with Codex. The uniform prime estimates are due to Jesse Thorner and Asif Zaman. The conditional least-prime estimate is due to Eric Bach and Jonathan Sorenson.
