# What the higher class groups remember about the base field

Two imaginary quadratic fields, of discriminants **−2,199** and **−6,583**, both have class number 36. Their base 3-Sylow groups are $C_9$ and $C_3\times C_3$. Here $C_m$ denotes the cyclic group of order $m$. At **every positive level** $n$ of their cyclotomic $\mathbf Z_3$-extensions, both groups are $(C_{3^{n+1}})^3$. Even the norm and extension maps between these positive levels agree. The Galois action distinguishes the base types. A second pair has this same behavior with identical splitting at 2, 3 and 5. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Reproducible field checks](check-shape-sextic-layers.gp)

There is also a result about **all** imaginary quadratic fields in the conjecture’s ordering. Reduce the class group in any positive cyclotomic 3-layer modulo three. Count the vectors fixed by the Galois group of the layer over the base. Their mean tends to **$11/4$**. It tends to two where 3 stays prime or ramifies and to four where 3 splits. The proof below uses Bhargava and Varma’s theorem on quadratic orders. Determining the frequency of $C_9$ and $C_3^2$ requires a further count restricted to fields whose class number is divisible by nine and indivisible by 27. [Proof of the mean](#a-fixed-space-mean-over-all-imaginary-quadratic-fields) · [Bhargava and Varma, Theorem 8](https://arxiv.org/pdf/1401.5875)

I also found a positive test. The lengths of the base cyclic factors control how many class-number digits a special value preserves. A fourth ternary digit identifies the full group in 25 of the 46 previously certified fields. I computed every higher layer's 3-primary order in all 46 towers, and every cyclic factor at every level in 36. Their frequencies over all imaginary quadratic discriminants remain open. [Base groups](SexticCubicMarks.tsv) · [New coefficients and growth data](ShapeMirrorSums.tsv)

## Three pairs with the same order in every layer

The cyclotomic layer $K_n$ is the unique subfield of degree $3^n$ over the quadratic field $K$ in its cyclotomic $\mathbf Z_3$-extension. In the following table the first layer is $K(\zeta_9+\zeta_9^{-1})$. The real cubic generator satisfies $x^3-3x+1=0$.

| Base discriminant | Base class number | Base 3-Sylow group | First-layer 3-Sylow group |
|---:|---:|---|---|
| −2,199 | 36 | $C_9$ | $C_9^3$ |
| −6,583 | 36 | $C_3^2$ | $C_9^3$ |
| −19,348 | 36 | $C_9$ | $C_9^3$ |
| −48,472 | 36 | $C_3^2$ | $C_9^3$ |
| −23,439 | 144 | $C_9$ | $C_{27}\times C_3^2$ |
| −46,551 | 144 | $C_3^2$ | $C_9^2\times C_3$ |

All six cyclotomic Iwasawa invariants $\lambda$ are three. This integer is the $\mathbf Z_3$-rank of the inverse limit of the 3-class groups under norm. Each first-layer group has rank three. The growth argument below increases each of its three exponents by one at every further level. In the class-number-36 pair at $-19348,-48472$, the prime 2 ramifies and 3 and 5 are inert in both fields. In the class-number-144 pair, the groups differ at every level and have the same orders $3^{3n+2}$ for every $n\ge0$. At $n\ge1$ the groups have exponents $(n+2,n,n)$ and $(n+1,n+1,n)$. Their ordinary base class numbers and three low modular residues also agree.

For the finite verification, the quadratic group uses full PARI certification. In each sextic field the exact quotient check establishes that its true class group is a quotient of the computed group. The independent quadratic Iwasawa algorithm gives the true 3-primary order in the first layer. It equals the 3-primary order of the computed group, so the surjection is an isomorphism on this part. Gold's theorem underlies the independent calculation. [Verification program](check-shape-sextic-layers.gp) · [PARI quotient certificate](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html) · [Gold's test in PARI](https://pari.math.u-bordeaux.fr/dochtml/html/Galois_theory_and_class_field_theory.html)

## How the base group gives extra digits

Let $D<-4$ be fundamental and $p$ an odd prime. Put $p^*=(-1)^{(p-1)/2}p$, omit $D=p^*$, and let $F$ be the fundamental discriminant of $\mathbf Q(\sqrt{p^*D})$. Write $h=h(D)$ and $\chi_D=(D/\cdot)$. If $A=\mathrm{Cl}(\mathbf Q(\sqrt D))_p=\bigoplus_{\ell=1}^r C_{p^{e_\ell}}$, order $e_1\ge\cdots\ge e_r>0$. Let $f(T)$ be the integral power series for $L_p(s,\chi_D\omega)$ in the coordinate $T=(1+p)^s-1$, with $\omega$ the Teichmüller character. Then
\[
 v_p([T^j]f)\ \ge\ s_j:=\sum_{\ell>j}e_\ell. \tag{1}
\]
The first coefficient that is a unit occurs at index $\lambda\ge r$. [Mazur and Wiles](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0076/LOG_0020.pdf) · [Sharifi, §§6.3–6.4, with the interpolation coordinate](https://www.math.ucla.edu/~sharifi/notes/iwasawa-ch06.html)

For $N\ge1$ distinct nonzero nodes $t_a\in p\mathbf Z_p$, put $k=\min_a v_p(t_a)$ and $H=\sum_a v_p(t_a)$. Let $P$ have degree below $N$ and agree with $f$ at those nodes. The precision is
\[
 v_p\big(f(0)-P(0)\big)\ \ge\
 H+\sum_{\ell>N}\min(e_\ell,k). \tag{2}
\]
At $s=-i$, with $i$ a positive odd multiple of $(p-1)/2$, the input is $(1-\chi_F(p)p^i)L(-i,\chi_F)$. At zero it is $(1-\chi_D(p))h$. Formula (2) therefore controls a class-number digit at nonsplit primes, and a vanishing value at split primes. [Interpolation and the split derivative](MirrorSpecialValues.md)

**Proof.** Let $X$ be the minus part of the inverse limit of the $p$-class groups in the cyclotomic tower of $K=\mathbf Q(\sqrt D)$. Class field theory gives a quotient $X\twoheadrightarrow A$ on which a cyclotomic generator $\gamma$ acts trivially. Indeed the base Hilbert $p$-class field is disjoint from the totally ramified cyclotomic tower over $K$ and stays unramified after base change. Complex conjugation acts as inversion on $A$. [Unramified modules and finite-layer control](https://www.math.ucla.edu/~sharifi/notes/iwasawa-ch03.html)

Ferrero–Washington gives $\mu=0$, so $X$ is finitely generated over $\mathbf Z_p$. In these layers the quotient of a unit by its complex conjugate is a root of unity. There are no nontrivial $p$th roots of unity: $p-1$ would divide $2p^n$, forcing $p=3$, and the unique quadratic subfield would be $\mathbf Q(\sqrt{-3})$. Thus the units have zero $p$-primary minus part after tensoring with $\mathbf Z_p$. The kernel of extension of ideal classes injects into the first cohomology of units, by taking a generator of a capitulating ideal to its Galois coboundary. Extension is therefore injective on the $p$-primary minus part. If $X$ had a finite submodule, choose a layer $n$ where it projects injectively and the higher Galois group acts trivially. At layer $m$ the extension of the norm of such an element multiplies by $p^{m-n}$, hence kills it for large $m$. Injectivity under extension forces its projection at $n$ to vanish. We conclude that $X$ is free over $\mathbf Z_p$. [Ferrero–Washington and the class-group inverse limit](https://swc-math.github.io/aws/2018/2018SharifiNotes.pdf)

In a Smith basis for $X\twoheadrightarrow A$, the first $r$ coordinates reduce modulo $p^{e_1},\ldots,p^{e_r}$. Row $\ell$ of $M=\gamma-1$ is thus divisible by $p^{e_\ell}$. Row $\ell$ of $TI-M$ belongs to the ideal $(T,p^{e_\ell})$. The determinant belongs to the product of these ideals. The abelian main conjecture over $\mathbf Q$, proved by Mazur and Wiles, identifies this determinant up to a unit with $f$. If one adjoins $\mu_p$ for the character formulation, extension and norm recover the quadratic component since the extra finite degree is prime to $p$. At most $j$ factors can supply $T$ to the coefficient of $T^j$ in the product ideal. Omitting the largest $j$ exponents gives (1), including multiplication by any integral power series. [Checked determinant calculation, written for columns](ShapePrecision.lean)

The interpolation error at zero is, up to sign, $\prod_a t_a$ times the divided difference at $0,t_1,\ldots,t_N$. A divided difference is the leading coefficient of the interpolation polynomial at the listed nodes. For the monomial $T^{N+b}$ it is the sum of all monomials of degree $b$ in those nodes. Its valuation is at least $bk$. Lower powers give zero. Apply (1) termwise. The minimum of $s_{N+b}+bk$ over $b\ge0$ equals $\sum_{\ell>N}\min(e_\ell,k)$. This proves (2). [Integral interpolation](MirrorInterpolation.lean)

## A fourth digit that can identify the whole group

For squarefree $d\equiv13\bmod24$, put $D=-3d$ and $S=h(D)/2$. For each square multiple $N$ of $d$ used below set $M_i(N)=\sum_b\sigma_i((N-b^2)/4)$ over positive odd $b<\sqrt N$. Here $\sigma_i$ sums the $i$th powers of the positive divisors. Write $A_1=M_1(d)$ and $B=M_3(d)$. The exact mirror values are $L(-1,\chi_d)=-2A_1/5$ and $L(-3,\chi_d)=2B$. Taking $t=4^{-3}-1$ in (2) gives
\[
 v_3(B-S)\ \ge\ 2+\sum_{\ell\ge2}\min(e_\ell,2). \tag{3}
\]
Indeed $v_3(t)=2$, $f(t)/2=-26B$ and $f(0)/2=S$. Evaluating (1) also gives $v_3(B)\ge\sum_\ell\min(e_\ell,2)$, so the term $27B$ may be dropped. [Earlier modulo-27 test](DivisorClassDigits.md)

If $r\ge2$ and $v_3(B-S)=3$, there is exactly one factor after the largest, of order three. The full type is $C_{3^{v_3(h)-1}}\times C_3$. In the 46-field family the lower bound in (3) is 3 in 40 fields, 4 in four and 5 in two. Respectively 25, three and one attain it. The field $D=-239126936213271$ has $C_3^4$ and attains the fifth-power bound. Both $C_9^2$ examples attain the fourth-power bound. [Base-group certificates](SexticCharacterDigits.md) · [Residues](ShapeMirrorSums.tsv)

Among all 4,565 squarefree $d\equiv13\bmod24$ through 120,000, the exact order-nine slice contains 396 cyclic and 22 elementary groups. The first nonzero coefficient of $f\bmod3$ occurs at index one in 272 of those 396 cyclic fields, certifying their rank. At $d=7813,15517$ the different groups have identical $(S,A_1,B)\equiv(72,18,72)\bmod81$ and $\lambda=3$. These are the two fields of class number 144 above. [Independent census](check-shape-precision.gp)

## Higher values from ordinary divisor sums

One further mirror value has a short formula:
\[
 L(-5,\chi_d)=\frac{9M_5(d)-M_5(9d)}{8320}. \tag{4}
\]
To derive it, take the product of $\theta(q)=\sum_{n\in\mathbf Z}q^{n^2}$ and $E_6(q^4)$ and apply $T(9)-252$. The number 252 is the third Fourier coefficient of Ramanujan's $\Delta$. Kohnen's correspondence shows that this operation kills the cusp component. The remaining line is generated by Cohen's Eisenstein series, with constant $\zeta(-11)$ and coefficient $L(-5,\chi_d)$ at $d$. There the middle Hecke term is $3^5$, since $(d/3)=1$. The Eisenstein eigenvalue is $1+3^{11}$. Substitution gives (4). [Kohnen's correspondence](https://doi.org/10.1007/BF01420529) · [Cohen's series and normalization](https://www.math.mcgill.ca/darmon/pub/Articles/Research/14.Ono/paper.pdf)

For even $k\ge4$, put $P(Z)=\det(Z-T_3\mid S_{2k}(\mathrm{SL}_2(\mathbf Z)))$. The plus-space cusp action of $T(9)$ corresponds to $T_3$, and the plus Eisenstein line is generated by Cohen's series. The constant of $\theta E_k(q^4)$ is 1. Its coefficient at $9^jd$ is $-4k M_{k-1}(9^jd)/B_k$, where $B_k$ denotes the Bernoulli number. Write $v_j=M_{k-1}(9^jd)$ and define
\[
 (\mathcal T v)_0=v_1+3^{k-1}v_0,\qquad
 (\mathcal T v)_j=v_{j+1}+3^{2k-1}v_{j-1}\quad(j\ge1).
\]
Comparing the constants after applying $P(T(9))$ gives
\[
 \frac{f(4^{1-k}-1)}2=
 (1-3^{k-1})\frac{B_{2k}}{B_k}\,
 \frac{(P(\mathcal T)v)_0}{P(1+3^{2k-1})}. \tag{5}
\]
Here the special values fix the normalization of $f$. [Correspondence on the full plus spaces](https://math.berkeley.edu/~btw/theta3.pdf) · [Hecke projection](shape_mirror_hecke.py)

The denominator is a 3-adic unit. In weight $w=2k$ a triangular integral cusp basis is $\Delta^j E_4^{w/4-3j}$ for $1\le j\le\lfloor w/12\rfloor$. It reduces to $\Delta^j$ because $E_4\equiv1\bmod3$. The product for $\Delta$ is $q$ times a series in $q^3$ modulo three. Thus $U_3(\Delta^j)=0$ when $3\nmid j$ and $U_3(\Delta^j)=\Delta^{j/3}$ otherwise. Since $T_3=U_3$ modulo three, it acts nilpotently. Hence $P(1+3^{w-1})\equiv1\bmod3$. The Bernoulli ratio in (5) is a unit by von Staudt–Clausen. Through $k=16$ the only required indices are $d,9d,81d$. I factored the norm arguments in residue classes, using the sums of divisor powers modulo $3^{14}$. [C++ sieve](check-shape-mirror-sums.cpp) · [Independent rational checks](check-shape-mirror-sums.py)

## From finitely many coefficients to every layer

For nonsplit $p$ there is a unique totally ramified prime. The control isomorphism gives $A_n=\mathrm{Cl}(K_n)_p\simeq X/((1+M)^{p^n}-1)X$. The plus part is zero. Indeed the module for the cyclotomic tower over $\mathbf Q$ has zero coinvariants at the base by the same control theorem, so Nakayama's lemma gives zero throughout. Extension and norm identify the plus part across the quadratic extension. [One-prime control](https://www.math.ucla.edu/~sharifi/notes/iwasawa-ch03.html)

The divided difference at any $j+1$ distinct nodes in $3\mathbf Z_3$ reduces modulo three to $[T^j]f$. I used $0,4^{-1}-1,4^{-3}-1,\ldots$. At each node the possible precision loss is the valuation of the product of its differences from the other nodes. The verifier accounts for this before accepting a digit. The first unit gives the following exact $\lambda$ values.

| $\lambda$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Fields | 27 | 9 | 5 | 3 | 1 | 1 |

Write $g_m=v_3(|A_m|)-v_3(|A_{m-1}|)$. This equals the valuation of $f(\pi)$ normalized by $v_\pi(\pi)=1$, where $\pi=\zeta_{3^m}-1$ and the root of unity is primitive. Indeed $\det\Phi_{3^m}(1+M)$ is, up to sign, the product of the characteristic polynomial evaluated at the conjugates of $\pi$. With $J$ interpolation nodes, the remaining Newton error at $\pi$ is divisible by $\prod_a(\pi-t_a)$, of valuation $J$. Finite input errors are propagated separately. In the power basis the valuation is the minimum of $\varphi(3^m)v_3(c_j)+j$ over nonzero coordinates $c_j$, since these numbers have distinct residues modulo $\varphi(3^m)$. This gives a finite stopping rule for each computed $g_m$. [Local calculation](shape_mirror_hecke.py)

All 46 fields have $g_2=\lambda$. At $m\ge3$, $\varphi(3^m)\ge18>\lambda$, so the term of degree $\lambda$ in $f(\pi)$ has strictly least valuation. This gives $g_m=\lambda$ for every $m\ge3$. As a result, for all $n\ge1$,
\[
 v_3(|A_n|)=v_3(h)+g_1+(n-1)\lambda .
\]
The first increments $2,3,4,5,6$ occur respectively in $27,10,4,1,4$ fields. [Individual growth records](ShapeMirrorSums.tsv)

For the group structure, $\bar M$ is nilpotent because $\gamma$ acts through a pro-$p$ group. It has $r$ Jordan blocks in dimension $\lambda$ by base control. The largest block has length at most $\lambda-r+1$. Modulo $p$ the layer-$n$ matrix is $\bar M^{p^n}$. Once it vanishes, the $p$-rank is $\lambda$, and every subsequent step increases every Smith exponent by one. In fact, for $N=(1+M)^{p^n}-1$ divisible by $p$, the binomial expansion gives $(1+N)^p-1=pN U$ with $U$ integral and congruent to the identity modulo $p$. This proves stabilization once $p^n\ge\lambda-r+1$, hence by level two in every one of the 46 towers. It also proves both infinite comparisons at the start from their certified first layers. [Lean factorization at three](ShapePrecision.lean)

More can be read from the original factors when $\lambda-r+1\le p-1$. Then $\Phi_p(1+M)$ reduces to $\bar M^{p-1}=0$ modulo $p$. If $g_1=\lambda$, its quotient by $p$ has unit determinant. The first-layer matrix thus has image exactly $pMX$ and is divisible by $p$. Pad the base exponents with zeros to length $\lambda$. The exponents at **every** layer $n$ are $e_j+n$, interpreting a zero exponent as a trivial factor. The two conditions hold for 36 of the 46 fields. At $D=-275511$ the groups are $C_{3^{n+1}}^2$ for all $n$. The other ten still have the class-number formula above. [Group and order checks](check-shape-mirror-sums.py)

There is a general reason scalar series can lose information. Given a partition $v=b_1+\cdots+b_r$, take the direct sum of companion matrices of $(T-p)^{b_i}$. These have the same characteristic polynomial $(T-p)^v$ for every partition. The coinvariants of one block are $\mathbf Z_p[T]/((T-p)^{b_i},T)\simeq C_{p^{b_i}}$. Thus every group of order $p^v$ occurs with the identical polynomial in this algebraic model. The pair at −2,199 and −6,583 exhibits the loss of the base type in actual number fields, even after retaining all higher abstract groups. [Checked triangular example](ShapePrecision.lean)

## Which information distinguishes the two base groups?

All four class-number-36 fields agree even if one keeps **all norm maps and extension-of-ideals maps between positive layers**. In each case $X$ is free of rank three, and the image of $M_1=(1+M)^3-1$ is exactly $9X$, since its three Smith exponents equal two. For $n\ge1$ the corresponding image is $3^{n+1}X$. The norm from $n+1$ to $n$ is ordinary reduction on these quotients. Extension is the transfer $1+(1+M_n)+(1+M_n)^2=3+3M_n+M_n^2$. On $X/3^{n+2}X$ this is multiplication by three. Choose a $\mathbf Z_3$-basis in each tower to identify the positive-layer systems, including these maps.

For every odd prime let $L=K_1$ be the first cyclotomic layer, let $\gamma$ generate $\mathrm{Gal}(L/K)$, and let $C=\mathrm{Cl}(L)_p/(\gamma-1)\mathrm{Cl}(L)_p$. This quotient identifies each ideal class with its conjugate and is called the group of coinvariants. At a nonsplit $p$ there is an isomorphism $C\simeq A$. Thus, on $p^2\parallel h$, the base group is elementary exactly when $\ker(\gamma-1\mid\mathrm{Cl}(L)_p/p)$ has dimension two. Indeed the cokernel of this endomorphism is $A/p$, and kernel and cokernel have the same dimension. In the first pair the Galois action on the same vector space $\mathbf F_3^3$ has one Jordan block of length three at $-2199$, and blocks of lengths two and one at $-6583$. Squaring $\gamma-1$ gives ranks one and zero, respectively. [First-layer ideal action](check-shape-sextic-layers.gp)

For example, at $-2199$ and $-6583$, in the respective ideal bases used by the program, one generator gives
\[
 \gamma-1=\begin{pmatrix}0&1&0\\0&2&1\\0&2&1\end{pmatrix},
 \qquad
 \gamma-1=\begin{pmatrix}2&2&0\\1&1&0\\2&2&0\end{pmatrix}\pmod3 .
\]
The ranks of the first three powers are $(2,1,0)$ and $(1,0,0)$. The same two rank sequences occur for the pair at $-19348,-48472$. The program computes both generators of the cyclic Galois group. For each conjugate ideal it verifies its claimed coordinates by comparing every prime-ideal valuation in the principal relation. [Verification program](check-shape-sextic-layers.gp)

At a split $p$ there is one extra subgroup of order $p$ to remove. To specify it, take the maximal unramified abelian $p$-extension $H$ of $L$ and the abelianization $Y$ of $\mathrm{Gal}(H/K)$. Its kernel over $\mathrm{Gal}(L/K)$ is $C$, since the commutators are generated by $(\gamma-1)\mathrm{Cl}(L)_p$. At each prime above $p$ the inertia group maps isomorphically onto $\mathrm{Gal}(L/K)$. Let $i_1,i_2$ be the inertia lifts in $Y$ of the same generator. Then
\[
 A\simeq C/\langle i_1i_2^{-1}\rangle .
\]
Killing inertia in $Y$ gives the base Hilbert $p$-class field, whose compositum with $L$ is unramified over $L$. Killing the first lift splits off the quotient of order $p$. The second imposes the displayed relation. Chevalley's ambiguous class number formula gives $|C|=p^{t-1}|A|$, where $t$ is the number of primes of $K$ above $p$. Here $D<-4$, so both base units $\pm1$ are norms. The invariant and coinvariant groups of one endomorphism of a finite group have the same order. This proves that the indicated inertia difference has order exactly $p$ when $p$ splits. [Lemmermeyer, Theorem 1](https://arxiv.org/abs/1309.1071)

This gives an unconditional mean in the original discriminant ordering. Restrict to $p=3$ nonsplit and write $N_*(X)$ for the number of these negative fundamental discriminants. The mean of $|\ker(\gamma-1\mid\mathrm{Cl}(K_1)_3/3)|$ tends to **2**. In particular, a limiting lower proportion of at least **5/16 of all imaginary quadratic fields** have trivial 3-Sylow group in every cyclotomic layer. To check the fraction, nonsplit fields make up $5/8$ of the population. The main term of Davenport–Heilbronn with these local conditions gives mean base 3-torsion of two. A nontrivial base group contributes at least three, so at least half of the nonsplit population has trivial base group in limit inferior. There, one-prime control and Nakayama give $X=0$. [Local field-count theorem, Bhargava, Taniguchi and Thorne](https://arxiv.org/pdf/2107.12819)

There is a positive secondary lower bound. In the notation of the earlier local mass calculation, let $b>0$ be the magnitude of the positive cubic secondary coefficient, $t=3^{-1/3}$, $U=(1+t)(1+t^2)$ and $R=t^3(1+t)^2$. If $N_{\rm triv,*}(X)$ counts the everywhere-trivial towers in the nonsplit population, then
\[
 \liminf_{X\to\infty}\frac{N_{\rm triv,*}(X)-N_*(X)/2}{X^{5/6}}
 \ \ge\ \sqrt3\,b\,\frac{U/2+R}{U+R}.
\]
Indeed the number of nontrivial base groups is at most the number of associated complex cubic fields. Inert primes select cubic splitting type $(21)$ of secondary mass $U/2$, and ramified primes select the partial ramification mass $R$. The quadratic count has error $O(\sqrt X)$, and the cubic count has negative secondary coefficient and error $O_\epsilon(X^{2/3+\epsilon})$. The unresolved order-nine count needs the distribution of the *dimension* of the fixed space together with the exact order constraint. This mean alone leaves it open. [Cubic normalization and local mass table](ReflectionWeights.md)

## A fixed-space mean over all imaginary quadratic fields

Let $K$ run over imaginary quadratic fields and $K_n$ be its degree-$p^n$ cyclotomic layer. Write $A_n=\mathrm{Cl}(K_n)_p$, let $\gamma$ generate $\mathrm{Gal}(K_n/K)$, and put $C_n=A_n/(\gamma-1)A_n$. The number of fixed vectors on $A_n/pA_n$ is $|C_n/pC_n|$, since the kernel and cokernel of an endomorphism of a finite vector space have the same size. For $p=3$, call this number $F_n(K)$. Then $F_n(K)=F_1(K)$ for every field and every $n\ge1$. At $D=-3,-4$ there is a single totally ramified prime in the cyclotomic extension and the base class number is one, so the one-prime control calculation gives $F_n=1$. In the discriminant ordering of the problem,
\[
 \lim_{X\to\infty}\frac{1}{N(X)}\sum_{|\mathrm{disc}(K)|\le X} F_n(K)=\frac{11}{4}
 \qquad(n\ge1).
\]
Here $N(X)$ counts all the fields in the sum. Thus this particular statistic gives the same information at every positive layer.

**Computing the coinvariants.** At a nonsplit prime the one-prime argument gives $C_n\simeq A_0$. At a split odd prime choose the quadratic order $\mathcal O_f=\mathbf Z+f\mathcal O_K$ of conductor $f=p^{n+1}$. Then
\[
 C_n\simeq\mathrm{Pic}(\mathcal O_f)_p,\qquad
 0\longrightarrow C_{p^n}\longrightarrow C_n\longrightarrow A_0\longrightarrow0.
\]
To see the first isomorphism, take the maximal abelian $p$-extension of $K$ containing $K_n$ and unramified over $K_n$. Inertia above either split prime maps isomorphically onto the group of $K_n/K$. At either completion $K_v=\mathbf Q_p$, the pro-$p$ local units are $1+p\mathbf Z_p$. Their quotient of order $p^n$ has kernel $1+p^{n+1}\mathbf Z_p$. By reciprocity the maximal extension just described lies in the $p$-part of the ray class field of modulus $f$. Conversely this ray field contains $K_n$, its inertia at each split prime has order at most $p^n$, and $K_n/K$ already has that ramification index. It is therefore unramified over $K_n$. Its Galois group over $K_n$ is $C_n$ by abelianization.

In the ray group the kernel over the ordinary class group has $p$-part $C_{p^n}^2$, one factor at each split prime. The global units $\{\pm1\}$ give no odd part. Complex conjugation exchanges the two factors and acts by inversion on the ordinary class group. The plus part is consequently the diagonal group of order $p^n$. It maps isomorphically onto the cyclotomic quotient, since the minus part maps to zero there. Quotienting by the diagonal local units is precisely the ring class group. Its kernel over $A_0$ is the remaining cyclic group of order $p^n$. Reduction from $p^{n+1}$ to $p^2$ has kernel equal to the $p$-multiples of that cyclic kernel. These multiples lie in $p C_n$, proving $C_n/pC_n\simeq C_1/pC_1$ for every positive layer. The same argument gives $C_n/p^a C_n\simeq C_a/p^a C_a$ for $n\ge a\ge1$. [Kopp and Lagarias, exact sequences for ray and ring class groups](https://arxiv.org/abs/2212.09177) · [Milne, local and global reciprocity](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

**Averaging.** The primes above 3 split in a fraction $3/8$ of these quadratic fields. To average on that population, take $f=9$. The order discriminant is $81\,\mathrm{disc}(K)$, so ordering by it preserves the sample. Bhargava and Varma prove that the mean of class-group 3-torsion size minus invertible-ideal-group 3-torsion size is one for these local conditions. Here the latter size equals **three in every field**. A torsion ideal extends to the unit ideal in the maximal order, whose ideal group is free abelian. Such ideals are described by local units of the maximal order modulo local units of the smaller order. Only the prime 3 contributes, and the quotient there is $(\mathbf Z/9)^\times$ by dividing the two split coordinates. It has three elements killed by three. Thus the mean of $F_1$ on the split population is four. On the nonsplit population the corresponding maximal-order ideal group has one such element, giving mean two. Combining them gives $(3/8)\cdot4+(5/8)\cdot2=11/4$. Removing finitely many exceptional fields leaves this mean unchanged. [Bhargava and Varma, Theorem 8](https://arxiv.org/pdf/1401.5875)

This gives a weighted probability for the information lost at a split prime. Put $T=|A_0[3]|$. Let $J$ be the event that the order-three inertia subgroup in $C_1$ has a generator outside $3C_1$. Then $F_1=3T$ on $J$ and $F_1=T$ otherwise. The split means of $F_1$ and $T$ are four and two, so the mean of $T\mathbf1_J$ tends to one. In particular the limiting probability of $J$ with weight $T$ is $1/2$. Its ordinary lower limiting probability is at least $2/3$, since off $J$ one has $T\ge3$ and the mean of $T\mathbf1_{J^c}$ tends to one.

For the exact order-nine question, set $\epsilon=1$ on $J$ and zero on all other fields, including nonsplit fields. On $9\parallel h(K)$ the indicator of the base group $C_3^2$ is exactly
\[
 \frac{F_1(K)/3^\epsilon-3}{6}.
\]
For example, $D=-1967$ and $D=-3896$ both have class number 36, 3 split, and $C_1=C_9\times C_3$. In both certified sextic class groups, both generators of the degree-three Galois group act trivially on the same two-dimensional space modulo three. The base groups are $C_9$ and $C_3^2$, so $\epsilon$ is one and zero, respectively. An estimate of the marked quantity **restricted to the exact order-nine population** would give its elementary share. The unrestricted mean above leaves that estimate open. [Reproducible form-group census](check-shape-split-mean.gp)

The two split fields have isomorphic coinvariant groups and norm maps at **every positive level**. Both have $C_n=C_{3^{n+1}}\times C_3$. To prove the assertion for all $n$, take the inverse limit $C_\infty$ of the ring class groups above. The local kernels project onto each other and have limit $\mathbf Z_3\delta$, with $C_\infty/\langle\delta\rangle_{\mathbf Z_3}=A_0$ and $C_n=C_\infty/3^n\mathbf Z_3\delta$. Write $C_\infty=\mathbf Z_3\oplus F$ with $F$ finite. If the free coordinate of $\delta$ has valuation $k$, then $3^k|F|=9$. The group $F$ injects into $A_0$, so $9F=0$. At level two this gives $C_2=C_{3^{2+k}}\times F$. The checked result in both fields is $C_{27}\times C_3$, forcing $k=1$ and $F=C_3$. Hence for every $n\ge1$ the relation is generated by $(3^{n+1},0)$ up to a unit. The maps are ordinary reduction on the first factor and the identity on the second. These are the coinvariants of the class groups in the split examples. The earlier nonsplit examples identify the full higher class groups.

The finite census through $|D|=200{,}000$, omitting $-3,-4$, includes 37,994 nonsplit fields and 22,804 split fields. The respective fixed-space sums are 69,138 and 84,612. Among the split fields, 16,409 gain the extra dimension. Their base-torsion weight is 21,467 out of 41,678. The split order-nine slice divides as follows. The middle column exhibits the ambiguity that persists without the inertia relation.

| Base 3-group when $9\parallel h$ | One fixed dimension | Two | Three |
|---|---:|---:|---:|
| $C_9$ | 1,438 | 589 | 0 |
| $C_3^2$ | 0 | 104 | 5 |

The form calculations certify the 3-primary subgroup by its order and tests for independence. All base discriminants are inside the unconditional range of PARI’s class-number algorithm. They also verify the second-layer fixed dimension for 1,372 split fields. [PARI class-number range](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#qfbclassno) · [Reproduce the finite census and both split comparisons](check-shape-split-mean.gp)

## Reproduce the checks

Run the following in this directory with Python 3.10 or newer, a C++17 compiler named c++, and PARI/GP with modular-form and cyclotomic support.

~~~sh
python check-shape-mirror-sums.py --recompute
gp -q check-shape-precision.gp
gp -q check-shape-sextic-layers.gp
gp -q check-shape-split-mean.gp
~~~

The Python command reproduces every stored divisor residue, 136 independent generalized Bernoulli values, all 46 invariants and growth formulas, and 2,770 interpolation bounds. The first GP program checks 3,137 node selections at 327 field–prime pairs for $p=3,5,7$, including split primes. It also verifies the 4,565-field progression, 490 direct Iwasawa calculations, and six Hecke matrices. The second GP program checks the comparison fields. Six supporting declarations passed the pinned Lean kernel and its axiom audit. The number-theoretic arguments use the cited published theorems. [Lean source](ShapePrecision.lean) · [Activity draft](ShapePrecisionActivity.txt)

Syxtek (GitHub **Atlascassiel**), working with Codex. Ferrero and Washington, Mazur and Wiles, Kubota and Leopoldt, Gold, Kohnen, Henri Cohen and the authors of the family and norm formulas supply the Iwasawa and modular inputs. The fixed-space mean uses Bhargava and Varma’s published theorem. The secondary bound uses Bhargava, Taniguchi and Thorne. I derived the precision estimate, verified the field comparisons, and combined these results with finite-layer control. The original question still requires the frequency of each **base** type. [First-prime and lift criterion](FirstInertPrimes.md) · [Official submissions and credit](Resume.md)
