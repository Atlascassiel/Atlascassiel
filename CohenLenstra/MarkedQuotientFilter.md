# Recovering a field count from marked unramified extensions

For every odd prime $p$ and every finite abelian $p$-group $G$, I obtained a positive weight that selects fields with exactly that Sylow group. It sums over **all** unramified $G$-quotients attached to each field. The contribution from extra quotients has an explicit upper bound independent of the class number and rank. On any finite list of fields, rounding down the sum gives the exact count once the stated bound is below one. The original conjecture still requires an average of these weights over imaginary quadratic fields. [Exact registry statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Prime-ideal interpretation and a worked family](SexticPrimeWitnesses.md)

## What one marked quotient measures

Let $A=\mathrm{Cl}(K)$, with $K$ imaginary quadratic. Use additive notation for the class group. Put $g=|G|$, $d=\dim_{\mathbf F_p}(G/pG)$ and $\exp G=p^e$. For the trivial group set $d=e=0$. A mark is a subgroup $U$ with $A/U\simeq G$. Each such subgroup gives one unramified extension over $K$ by class field theory. Write $\nu_G(A)$ for the number of marks. Set

$$B=A/p^{e+1}A,\qquad m=|B|/g,\qquad z=1/m.$$

Use $m,z$ only when a mark exists. Then $m$ is a power of $p$, since $p^{e+1}A\subset U$. The marked extension is Galois over $\mathbf Q$, with complex conjugation acting by inversion on $G$. Among rational primes that split completely in that extension, the fraction whose ideal class in $K$ belongs to $p^{e+1}A$ tends to $z$. Indeed these two subgroups have index $g$ and $|B|$ in $A$. Their full splitting densities are $1/(2g)$ and $1/(2|B|)$ by Chebotarev in unramified class fields. A prime and its conjugate give the same answer. Thus for $k$ independent draws, with replacement, the limiting probability of $k$ successes is $z^k$. This includes the trivial mark, for which one samples primes split in $K$. [Power-subgroup interpretation and finite norm tests](SplitPrimeReadings.md)

If $A$ has Sylow group $G$, there is exactly one mark and $z=1$. Conversely, a mark with $z=1$ gives $B\simeq G$ and $p^e A=p^{e+1}A$. The finite $p$-part of $p^e A$ is therefore zero, by iterating multiplication by $p$. It follows that $A_p\simeq G$. The extra power $e+1$ detects cyclic factors longer than those of the target.

## Bound on the number of marks

Every map from $A$ to $G$ factors through $B$. Duality of finite abelian groups identifies onto maps $B\to G$ with injections of the dual of $G$ into the dual of $B$. Each dual is abstractly isomorphic to the original finite group, as follows on its cyclic factors. An injection is specified by the images of $d$ generators. Dividing by $|\mathrm{Aut}(G)|$ counts distinct kernels. Consequently,

$$\nu_G(A)\, z^d\le C_G,\qquad C_G=\frac{g^d}{|\mathrm{Aut}(G)|}.$$

This bound absorbs the multiplicity on fields with many marks. For instance, $\nu_G(A)z^k$ itself gives a positive upper approximation to the target indicator. For $k\ge d$ its excess is at most $C_G p^{d-k}$, since a mark on any other group has $z\le1/p$.

## A polynomial with a smaller error

For a nonnegative integer $L$, define

$$P_L(z)=\prod_{j=1}^L\frac{p^jz-1}{p^j-1},\qquad
  W_{G,L}(A)=\nu_G(A)\,z^d P_L(z)^2.$$

Set the weight to zero if there are no marks. For **every** finite abelian group $A$,

$$0\le W_{G,L}(A)-\mathbf1_{A_p\simeq G}
 \le b_{G,L}:=\frac{C_G}{\left(\prod_{j=1}^L(p^j-1)\right)^2}.$$

At $z=1$ the weight is exactly one. For $m=p^j$, $1\le j\le L$, it vanishes. The remaining marks satisfy $0\le p^jz\le1$ for all $j\le L$. Bound each numerator in absolute value by one and apply the mark-count bound. The square gives a nonnegative contribution. The bound decreases like $p^{-L(L+1)}$ for fixed $p,G$, up to constants.

On $N$ fields, take $L$ with $N b_{G,L}<1$. Then **the floor of the total weight is the exact integer count**. For fixed $p,G$, degree $d+2L=O_{p,G}(\sqrt{\log(2N)})$ suffices. Expanding $z^dP_L(z)^2$ expresses the total as a finite linear combination of marked prime moments of orders $d$ through $d+2L$. Each moment sums one $k$-prime probability per marked extension. The prime-density limit here is taken for each fixed field before expanding the discriminant window. The proof gives no uniform sampling cutoff for those weighted moments. [Four kernel-checked inequalities and rounding step](MarkedQuotientFilter.lean)

## A check at three

For $G=C_3^2$, $g=9,d=2,|\mathrm{Aut}(G)|=48$. With $L=3$, $\prod_{j=1}^3(3^j-1)=416$. On 9,172 fields the total error is at most $61911/692224<0.09$. Computing the degree-eight polynomial from the independently certified groups gives the integer **4,464**. In this window all excess terms actually vanish. In the control group $A=C_3^6$, the 11,011 marks each have $z=1/81$. Their total positive weight is $11011/3486784401$. [Underlying field certificates](SexticFullGroups.md) · [Exact rational verifier](check_marked_quotient_filter.py)

I also recovered each observed type at 5, 7 and 11. Including absent targets as controls, the verifier checks 33 target counts at 3, ten at 5, eight at 7 and six at 11. Fifty small examples compare the injection formula with direct enumeration of onto maps. These are checks against known group decompositions. They provide reproducible tests for an independent arithmetic moment estimate. Run $\texttt{python3 -I -B check_marked_quotient_filter.py}$ from this directory.

## The remaining estimate in the original ordering

Let $\mathbb E_X$ average over the site's imaginary quadratic fields through its discriminant cutoff. The proved inequality gives $\mathbb E_X W_{G,L}-b_{G,L}\le\Pr_X(A_p\simeq G)\le\mathbb E_X W_{G,L}$, uniformly in $X$. Hence it would suffice to show that the averages of the displayed finite combinations of marked prime moments approach the claimed mass as $L$ increases after $X$:

$$\lim_{L\to\infty}\limsup_{X\to\infty}
 \left|\mathbb E_X W_{G,L}-
 \frac{\prod_{j\ge1}(1-p^{-j})}{|\mathrm{Aut}(G)|}\right|=0.$$

This condition is also necessary by the same uniform bound. The missing input is an average over *actual* discriminants of the simultaneous $p^{e+1}$-power conditions inside marked unramified extensions. Individual-field splitting densities and the finite recovery formula do not evaluate it. For the first nontrivial example at three one must already count the corresponding ninth-power events. [Earlier bounded field averages](SplitPrimeReadings.md) · [Specific ninth-power witnesses](SexticPrimeWitnesses.md)

Syxtek (GitHub **Atlascassiel**) with Codex. The underlying conjecture and weights are due to Cohen and Lenstra. The prime interpretation uses classical class field theory and Chebotarev. The site discussion by **perturbedmuffin** identifies the gap between an available first moment and the required group distribution. The polynomial, its error estimate and the reported checks are the contribution documented here. [Problem Activity and contributor record](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
