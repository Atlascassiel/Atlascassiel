# A finite search for Sylow certificates at small rational primes

For a fixed odd prime $p$ and target group order $p^t$, a search through a power of $\log X$ recovers the whole Sylow type in all but $O_{p,t,\epsilon}(X^\epsilon)$ imaginary quadratic fields of absolute discriminant at most $X$. Its inputs are rational primes and the quadratic character of the discriminant. The result is unconditional. For the test that a nontrivial Sylow group is cyclic, the search bound and exceptional set work for **every order at once**.

This removes the inner prime limit from the character test for the original conjecture. It leaves one arithmetic problem: count how often the explicit tests succeed as the discriminant varies. [Character sum and infinite-prime identity](TameClassDerivatives.md) · [Lemke Oliver and Smith, Theorem 1.9 and Proposition 1.10](https://arxiv.org/html/2405.08383v1)

## A common field for all the tests at order $p^t$

Keep $t\ge1$ fixed and write $A=\mathrm{Cl}(K)_p$ for an imaginary quadratic field with $|A|=p^t$. Write $F_0=\mathbf Q(\mu_{p^{t+1}})$ and $L=KF_0$. The only possible nontrivial intersection $K\cap F_0$ would be the quadratic field of discriminant $p^*$. Its class number is strictly smaller than $p$ by Minkowski, so this case does not occur here.

Let $M$ be the compositum over $L$ of the Hilbert $p$-class field of $K$ and the radical extensions obtained by adjoining a $p^{a_i}$th root of each $\bar\alpha_i$, in the notation of the character-sum proof. The independence there gives
\[
 \operatorname{Gal}(M/L)=A\times A^\vee,\qquad [M:F_0]=2p^{2t}.
\]
The dual $A^\vee$ is the group of finite complex characters of $A$, identified abstractly with the radical Galois group. The extension is Galois over $F_0$. Conjugation on $K$ fixing $F_0$ inverts the Hilbert classes. It also inverts each radical class because $\alpha_i\bar\alpha_i=N(I_i)^{p^{a_i}}$ and it fixes the roots of unity. It therefore acts by inversion on the whole odd-order subgroup $P=A\times A^\vee$. A lift of this involution squares to an invariant of $P$, hence to the identity. Thus $\operatorname{Gal}(M/F_0)=P\rtimes C_2$ with this inversion action.

Every nontrivial Galois subextension of $M/F_0$ contains $L$ as its unique quadratic subextension. Indeed a normal subgroup containing an element outside $P$ contains its commutators with $P$. These are all squares in $P$, which form all of $P$. Every proper normal subgroup is therefore inside $P$. Every quotient by such a subgroup is again of the indicated form, including the quotient $C_2$, and has a unique quadratic subfield. Given $L$ over $F_0$, at most two rational quadratic fields $K$ give $KF_0=L$: their characters can differ only by the unique quadratic character in the fixed cyclotomic field.

For a discriminant bound, the extension $M/K$ is unramified outside $p$. The Hilbert part is unramified. At a prime away from $p$, the valuations of each Kummer radicand are multiples of the degree of the root being taken. Dividing by a local uniformizer power leaves a unit; adjoining its prime-to-residue-characteristic root is unramified. The cyclotomic part ramifies only at $p$. Local extensions at $p$ of bounded degree have bounded discriminant exponent. The tower formula therefore gives, with $a_0=\varphi(p^{t+1})p^{2t}$,
\[
 |\Delta_M|\le C_{p,t}|D|^{a_0}.
\]
One may choose integral ideals representing the selected classes with norms at most $\sqrt{|D|}$ by Minkowski. The number of prime divisors to omit from those representatives is $O_t(\log(2|D|))$. This makes the finite omissions uniform over the varying fields.

## Applying the averaged Chebotarev theorem

Fix $0<\epsilon<1$ and put $\eta=\epsilon/(2a_0)$. Apply Theorem 1.9 of Lemke Oliver and Smith with base $F_0$, degree bound $2p^{2t}$, discriminant bound $C_{p,t}X^{a_0}$ and exceptional parameter $\eta$. Their bad fields are nontrivial Galois extensions of the fixed base. Each bad subfield occurring inside any of these $M$ determines its unique quadratic subfield and hence at most two original fields $K$. The number of exceptional $K$ is $O_{p,t,\epsilon}(X^\epsilon)$, since their bound is $X^{\epsilon/2+o(1)}$. [Definition of a bad extension and Theorem 1.9](https://arxiv.org/html/2405.08383v1)

For every remaining $M$, Proposition 1.10 estimates each Frobenius conjugacy class up to $Y$ with error at most $(Y/\log Y)\exp(-c(\eta)\sqrt{\log Y})$ once $Y\ge(\log|\Delta_M|)^{2+[M:F_0]/(2\eta)}$. Take
\[
 Y=(\log(2X))^B,\qquad B>2+2p^{2t}a_0/\epsilon .
\]
Prime ideals of $F_0$ of residue degree at least two contribute $O_{p,t}(\sqrt Y)$ to a count through $Y$. The remaining ones lie above rational primes congruent to one modulo $p^{t+1}$, each with the same number of choices of prime ideal. Requiring splitting in $K$ retains the index-two subgroup $P$. Ramification and the omitted ideal representatives affect at most $O_{p,t}(\log(2X))$ rational primes. The normalized Ramanujan readings are invariant under choice of orientation and primitive root. Summing a bounded number of conjugacy classes and dividing by the eligible count gives **uniform error tending to zero** for every fixed precision $j\le t$. [Averaged Chebotarev, Proposition 1.10](https://arxiv.org/html/2405.08383v1)

Compute the empirical means of $R_j(\delta_\ell)$ over these primes. Their true means are integer multiples of $1/p^t$. Once the error is below $1/(2p^t)$, rounding recovers each $|A[p^{t-j}]|$ exactly. The order comes from the elementary quadratic character sum for $h(D)$, so fields at other orders can be rejected at once. At $t=0$ the order already determines the group. This proves an $O_{p,t,\epsilon}(X^{-1+\epsilon})$ bound on the difference between the true proportion for any group of order $p^t$ and its finite character-test proportion. The number of sampled fields is asymptotic to $3X/\pi^2$. This estimate concerns the classification error, not the error from the conjectural Cohen–Lenstra proportion.

## All nontrivial cyclic groups at once

A unit derivative is always a correct certificate when $p\mid h(D)$. To bound the number of false negatives, consider only fields with a cyclic Sylow group of order $p^t$ for some $t\ge1$. To test for a unit requires only the Hilbert quotient of order $p$ and a $p$th root of one generator of the principal ideal $I^{p^t}$. Both have degree $p$ over $K(\mu_{p^2})$. Even for unbounded $t$ this radical extension is unramified away from $p$ there. Its local different at $p$ is bounded solely in terms of $p$ because the local degree is bounded. The principal generator can be large without enlarging this discriminant bound. Repeat the preceding argument with $F_0=\mathbf Q(\mu_{p^2})$, $[M:F_0]=2p^2$, and $a_0=\varphi(p^2)p^2$. For every nonexceptional cyclic field, a proportion approaching $(1-1/p)^2$ of the eligible small primes certifies cyclicity. It suffices that one does. The one bound therefore works for all cyclic target orders simultaneously. For this theorem one may restrict to primes congruent to one modulo $p^2$ in every field. The computation below uses the larger permitted set $\ell\equiv1\bmod p^{1+v_p(D)}$.

## A finite census

I computed the complete quadratic character sum for every fundamental $D<-4$ through $|D|=20{,}000$. For fields with class number divisible by $3$, $5$ or $7$, I checked the true group independently with a PARI class group certificate. The following columns count fields where at least one eligible prime through the indicated cutoff certified cyclicity.

| $p$ | Nontrivial Sylow | Actually cyclic and nontrivial | $\ell\le31$ | $\ell\le97$ | $\ell\le313$ | $\ell\le997$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,165 | 2,143 | 1,319 | 1,917 | 2,119 | 2,143 |
| 5 | 1,286 | 1,283 | 640 | 972 | 1,234 | 1,272 |
| 7 | 819 | 819 | 282 | 558 | 767 | 799 |

Of 525 fields of 3-Sylow order nine, 512 had cyclic group. Primes through 31 certified 317 of them, through 97 certified 465, through 313 certified 505, and through 997 certified all 512. There were zero false positive certificates at every prime and cutoff. The last cutoff still missed 11 cyclic groups at five and 20 at seven. The asymptotic theorem gives no numerical guarantee for these particular cutoffs. [Reproduce the census](check-tame-class-derivative.gp)

Syxtek (GitHub **Atlascassiel**), with Codex. The effective theorem for almost all fields is due to Lemke Oliver and Smith. The application here uses the unique quadratic subfield of the combined Hilbert and radical extension to control repetitions of their exceptional fields.
