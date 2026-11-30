# One tame character sum recovers the Sylow group

Suppose an imaginary quadratic field has class number divisible by an odd prime $p$. I obtain a certificate that its $p$-Sylow group is cyclic. It consists of **one rational prime and one finite sum of quadratic character values**. If the group is noncyclic, every eligible prime fails the test. If the group is cyclic, the test succeeds at a fraction $(1-1/p)^2$ of the eligible primes. The prime limit is taken for that individual field.

At higher precision, the distribution of the same scalar recovers the entire Sylow group. The two class groups of order nine at $D=-419,-4027$ give different answers already at precision three. For the first field the prime 7 certifies cyclicity. For the second, every eligible sum is divisible by three. I also obtained a bounded prime search valid outside $O_{p,\epsilon}(X^\epsilon)$ fields, and an interpretation in ordinary class numbers of extensions of degree $2p^s$. [Finite prime bound](TamePrimeBounds.md) · [Class number growth in the extensions](TameClassTowers.md) · [Exact field calculations](check-tame-class-derivative.gp)

## Computing the certificate

Let $D<-4$ be a fundamental discriminant, $d=|D|$, and $\chi(a)=(D/a)$. Compute $h=-d^{-1}\sum_{a=1}^d a\chi(a)$ and put $t=v_p(h)$. Assume $t\ge1$. For precision $p^j$, $1\le j\le t$, take a split rational prime $\ell$ with $\ell\equiv1\bmod p^{j+v_p(d)}$. A stronger fixed congruence may be used for all the precisions. Let $g$ generate $\mathbf F_\ell^\times$. For $1\le b<\ell$ write $u_b$ for the least nonnegative residue of $b/\ell\bmod d$ and set
\[
 c_b=h-\sum_{0\le a<u_b}\chi(a),\qquad
 W_\ell=\prod_{b=1}^{\ell-1}b^{c_b}\ \in\mathbf F_\ell^\times,\qquad
 \delta_\ell=\operatorname{ind}_g(W_\ell)\pmod{p^j}.
\]
Here $\operatorname{ind}_g(b)$ denotes the discrete logarithm in the finite multiplicative group. The cyclicity certificate at $j=1$ is the inequality $W_\ell^{(\ell-1)/p}\ne1$. It is independent of $g$ and involves no numerical complex $L$-value or class group computation. The input condition $p\mid h$ matters.

These integers are the coefficients of a twisted Dirichlet value at zero. In fact
\[
 c_b=-\frac1{d\ell}\sum_{\substack{1\le a\le d\ell\\ a\equiv b\bmod\ell}}a\,\chi(a).
\]
Write $a=b+\ell r$ and use $\chi(\ell)=1$. The quadratic character sums to zero over $r\bmod d$. Shifting the starting residue by one subtracts its character value from the coefficient, and the coefficient with starting residue zero is $h$. This proves the stated formula. For a nontrivial character $\psi$ of $\mathbf F_\ell^\times$ of $p$-power order, $L(0,\chi\psi)=\sum_b c_b\psi(b)$. At the trivial character the imprimitive value is zero because $\ell$ splits, so $\sum_b c_b=0$. If $\psi(g)=1+\pi$, the first coefficient in the expansion at $\pi=0$ is $\sum_b c_b\operatorname{ind}_g b$. This explains the term *derivative*. [Dirichlet values and the quadratic class number formula](https://sites.math.duke.edu/~dasgupta/papers/Gross.pdf)

## Why the finite sum follows one ideal

Choose a prime $\mathfrak l$ over $\ell$, let $n$ be its ideal class order and choose $(\alpha)=\mathfrak l^n$. Let $u$ be its nonzero residue at the other prime over $\ell$. Then
\[
 \delta_\ell=-2(h/n)\operatorname{ind}_g(u)\pmod{p^j}.
\]
The possible signs of the generator disappear in this odd-order quotient.

For a proof put $a_\ell$ equal to the unique representative of $a/d\bmod\ell$ in $\{1,\ldots,\ell\}$ for $1\le a<d$ coprime to $d$. In the coefficient at $b=dr\bmod\ell$, reindex the sum by residues $a\bmod d$. The least residue of $r-a_\ell$ modulo $\ell$ is $r-a_\ell+\ell\mathbf1_{r<a_\ell}$. Also $\sum_a\chi(a)a_\ell=(\ell-1)h$: write $da_\ell=a+\ell b_a$ with $b_a$ the least residue of $-a/\ell\bmod d$ and use oddness of $\chi$. It follows that $c_{dr}=h-\sum_{a_\ell>r}\chi(a)$. Since the coefficients sum to zero, the factor $d$ in $dr$ cancels from the product. Wilson's identity now gives
\[
 W_\ell=(-1)^h\prod_a ((a_\ell-1)!)^{-\chi(a)}\pmod\ell .
\]
This identity also holds when $\ell<d$. The index $a_\ell=\ell$ includes the multiples of $\ell$.

Write $\Gamma_\ell$ for Morita's $\ell$-adic gamma function. Its reduction at $a/d$ is $(-1)^{a_\ell}(a_\ell-1)!$. The Gross–Koblitz formula identifies $\prod_a\Gamma_\ell(a/d)^{d\chi(a)}$ with the unit part of a product of Jacobi sums. Here are the factors. For one representative of each $\ell$-orbit of units modulo $d$, take $J(a)=g(a)^d$ as in §1 of Gross and Dasgupta, writing $g(a)$ for their Gauss sum. The product $\prod_{\text{orbits}}J(a)^{\chi(a)}$ belongs to $K=\mathbf Q(\sqrt D)$. Its Gauss uniformizer factor is $(-\ell)^{-dh}$ because $\sum_a a\chi(a)/d=-h$. Its ideal is $(\overline{\mathfrak l}/\mathfrak l)^{dh}$ with the place above $\ell$ chosen as in their §3. Its complex absolute value is one. Therefore it equals $(\bar\alpha/\alpha)^{dh/n}$ up to a unit $\pm1$. As $\alpha\bar\alpha=\ell^n$, removal of the uniformizer gives
\[
 \prod_a\Gamma_\ell(a/d)^{d\chi(a)}=\pm\bar\alpha^{2dh/n}
\]
in that completion. Reducing modulo $\ell$ and applying the discrete logarithm gives $d\delta_\ell=-2d(h/n)\operatorname{ind}_g(u)$ in the odd-primary quotient. Work first modulo $p^{j+v_p(d)}$ and then cancel $d$ to obtain the result. [Gross and Dasgupta, §§1–3, with the Jacobi sum factorization and the Gross–Koblitz gamma product](https://sites.math.duke.edu/~dasgupta/papers/Gross.pdf)

## The prime average for each group

Write the Sylow group $A$ as a product of cyclic groups of orders $p^{a_i}$, with $t=\sum_i a_i$. Choose ideal classes $I_i$ of exactly those orders generating $A$ and generators $(\alpha_i)=I_i^{p^{a_i}}$. Omit primes dividing their representatives. Put $h'=h/p^t$. Write $x_i$ for the coordinates of the $p$-part of $[\mathfrak l]$, and $y_i$ for the finite logarithm of $\bar\alpha_i$ reduced at $\mathfrak l$. The preceding ideal identity yields
\[
 \delta_\ell\equiv-2h'\sum_i p^{t-a_i}x_i y_i\pmod{p^j}.
\]
Indeed $\mathfrak l^{h'}=(\gamma)\prod_i I_i^{h'x_i}$. Raising to $p^t$ gives a generator of $\mathfrak l^h$. The factor $\bar\gamma^{p^t}$ contributes zero modulo $p^j$ at the unit place. This formula ties the two lists of coordinates to the **same prime**.

They are independent and uniform in the following sense. Work over $L=K(\mu_{p^{t+1}})$, first conditioning on complete splitting in $L$. The same argument uses $K(\mu_{p^{j+v_p(d)}})$ for a single precision, with only $j_i=\max(0,j-t+a_i)\le\min(j,a_i)$ roots needed in its Kummer extension. The Hilbert $p$-class field gives the uniform element $x$ of $A$. It is disjoint from the cyclotomic extension over $K$ because the cyclotomic inertia at $p$ has its full $p$-part. Adjoining $p^{a_i}$th roots of the $\bar\alpha_i$ over $L$ gives the independent dual coordinates. To check independence modulo $p$, taking ideals in a product which is a $p$th power gives a relation on the independent classes $[\bar I_i]^{p^{a_i-1}}$. Every exponent in the product was divisible by $p$. An element of $K$ cannot acquire its first $p$th root in the abelian extension $L/K$: a nontrivial degree-$p$ radical subfield would be Galois and would contain $\mu_p$, whose degree over $K$ is greater than one and prime to $p$. Repeated division of exponents proves independence at the stated higher powers, absorbing intervening roots of unity already in $L$.

The Hilbert and Kummer extensions have trivial intersection over $L$. On orders modulo $p$, $\operatorname{Gal}(L/K)$ acts trivially on the Hilbert group and by the nontrivial cyclotomic character on the Kummer group. A nonzero common abelian $p$-quotient would give an incompatible nonzero quotient modulo $p$. Chebotarev now makes the two coordinates independent. Orienting a rational prime by a place over it changes the finite logarithm by a common unit or conjugates both coordinates. The valuations and normalized character sums below are invariant under those changes. [Class-group and Kummer independence argument at a conductor prime](RingPrimeChanges.md) · [Chebotarev in families](https://arxiv.org/html/2405.08383v1)

Let $R_j(z)$ be the mean of $\exp(2\pi i uz/p^j)$ over the units $u\bmod p^j$. It is $1$ if $p^j\mid z$, $-1/(p-1)$ if $p^{j-1}\mid z$ but $p^j\nmid z$, and zero otherwise. Then
\[
 \lim_{\ell}\operatorname{mean} R_j(\delta_\ell)=
 \frac{|A[p^{\,t-j}]|}{p^t}.
\]
The limit ranges over eligible primes in increasing order. Conditional on $x$, the average over $y$ vanishes unless $p^{t-j}x=0$, when it equals one. For $j=0$ use the constant one. Thus $p^t$ times these prime means gives every torsion size. At known group order the sizes through exponent index $\lfloor t/2\rfloor$ already determine the group. This is a finite number of tests for each proposed group. [Finite pairing and type recognition in Lean](TamePairingProfile.lean) · [Proof of the half-order bound](HalfOrderProfile.lean)

More explicitly, put $a=\max a_i$ and let $m$ count the factors of order $p^a$. Every derivative is divisible by $p^{t-a}$. A fraction $(1-p^{-m})(1-1/p)$ has valuation exactly $t-a$. After dividing by $p^{t-a}$ the first possible nonzero residue is a dot product of two independent uniform vectors in $\mathbf F_p^m$. The first vector is nonzero with probability $1-p^{-m}$, and a nonzero linear form on the second vector is nonzero with probability $1-1/p$. In particular a unit derivative occurs precisely in the nontrivial cyclic case, with the density stated at the beginning.

At order nine the conjectured conditional proportion of cyclic groups is $8/9$, by the two automorphism counts. It is now equivalent, provided the order-nine sample eventually exists with a well-defined conditional limit as in R1.H2, to a mean success probability of $32/81$ for this explicit character certificate over that sample. The formula holds at every finite cutoff after multiplying the true conditional cyclic proportion by $4/9$, taking the prime means for each field first. The conjectural outer limit needs a field-counting theorem. More generally, $3^t$ times the prime mean for $j=t-1$ is the ordinary size of 3-torsion for $t\ge1$. Assign one at $t=0$. Its unconditional field mean tends to two by Davenport–Heilbronn. This first mean leaves the individual shape frequencies open.

## Checks

I tested 714 eligible field–prime pairs at $p=3,5,7$. The quadratic character product, the principal ideal norm equation in 216 examples, and direct Bernoulli coefficient sums at 18 primes agreed. The independently computed global class coordinates and fixed Kummer generators reproduced the derivative in all 712 comparisons away from their representative ideals. Through prime 3,200 the unit test succeeded at 53 of 109 primes for $D=-419$ and at none of 104 for $D=-4027$. At $D=-3299$ the type was $C_9\times C_3$. None of 109 first-level tests was a unit, but 18 of 35 tests at the next precision were nonzero modulo nine. [Reproduce the field calculations](check-tame-class-derivative.gp)

Syxtek (GitHub **Atlascassiel**), with Codex. The class number and Jacobi sum formulas, Gross–Koblitz and Chebotarev are prior results. Kurihara proved higher Fitting-ideal formulas using Stickelberger elements under his stated hypotheses. I use a single split prime, its elementary character sum and the distribution of its first coefficient to recover a fixed quadratic field's whole Sylow type. [Kurihara, Theorem 0.1](https://ems.press/content/book-chapter-files/27328)
