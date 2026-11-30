# Many prime conditions on a single unramified cubic quotient

Let $0<\theta<1$ and $\epsilon>0$. For every sufficiently large $X$, take **any** squarefree $Q\le X^\theta$. At each prime dividing $Q$ prescribe one of the three unramified cubic splitting types. Then at least
$$
 c_{\theta,\epsilon}X^{\,\min(9/10,\;7/6-\theta/3)-\epsilon}
$$
distinct imaginary quadratic fields have absolute discriminant in $(X/2,X]$ and an unramified cyclic cubic extension giving all the prescribed types in its cubic field over $\mathbf Q$. The constants are independent of $Q$, the number of its prime factors, and their assigned types. The types are totally split $(111)$, partially split $(21)$ and inert $(3)$. The first and third are split in the quadratic field. The second is inert there. [Fixed-prime construction and its collision bound](PrescribedCubicDiscriminants.md)

In particular, consider all primes up to $y=(1-\delta)\log X$ for fixed $0<\delta<1$. There are at least $c_{\delta,\epsilon} X^{\min(9/10,\,5/6+\delta/3)-\epsilon}$ fields in which **every one of these primes splits completely in the same cubic field**. The quadratic prime ideals all lie in the kernel of one surjection to $C_3$. Even after inverting all of them the quadratic class group retains this quotient. The prime number theorem gives $\prod_{q\le y}q=X^{1-\delta+o(1)}$, and the arbitrarily small loss in the exponent absorbs the $o(1)$.

One can instead prescribe every prime below a selected prime $q\le(1-\delta)\log X$ to have type $(21)$, and $q$ to have type $(3)$. Then $q$ is the **first rational prime that splits** in the quadratic field, and its ideal class is a noncube. Taking all primes below $q$ to have type $(111)$ makes $q$ the first nonzero Frobenius reading in the selected cubic quotient. In this latter case the earlier classes can still have nonzero images in other quotients.

## Make the auxiliary coefficient prime

Use the same polynomial $z^3-uz+v$ and discriminant relation $27v^2-4u^3=c t^2 d$. Choose a fixed $0<\tau\le1/10$ and set
$$
 T=H^\tau,\qquad U=H^{1/3}T^{2/3},\qquad V=H^{1/2}T,\qquad H=cX/24 .
$$
Use the same intervals of relative length $1/100$ as in the fixed-prime proof. These put $22H/c<d<24H/c$. Now require **both $u$ and $t$ to be prime**. This ensures a small prime dividing $u$ cannot cause a repeated zero in the squarefree sieve.

Fix a sufficiently large absolute wheel cutoff $W$. Put all local conditions at primes up to $W$ in the fixed modulus $L$, filling unspecified primes with unramified choices. The residue of $u$ can always be taken coprime to $L$. For $(21)$ at an odd prime take $v=0$ and $u$ a nonzero nonsquare modulo that prime. For $(21)$ at 2 take $u\equiv5,v\equiv0\bmod16$ and $c=4$. Then $v_2(27v^2-4u^3)=2$, the quadratic resolvent has discriminant $5\bmod8$, and the even simple root lifts. The remaining quadratic factor has the unramified quadratic splitting field at 2. For the other types at 2 and 3 use the fixed-prime choices. For inertia at $5\le q\le W$ one can use $u=1$ and any of the $(q-(\frac{-3}q))/3$ allowable values of $v$. All wheel choices give $p^2\nmid d$ for $p\mid L$. There are only finitely many possible wheel prescriptions. [Local choices at 2 and 3](PrescribedCubicDiscriminants.md)

Let $Q'$ be the part of $Q$ above $W$. Discard the primes $t$ dividing $Q'$. There are at most $O(\log X)$ of them. For the remaining $t$ ask that $4u^3/27$ be a nonzero square modulo $t$. Of the reduced residues for $u$ modulo $Lt$ in the fixed wheel progression, exactly $(t-1)/2$ qualify. In the interval for $u$, Bombieri–Vinogradov with moduli $Lt$ shows there are
$$
 \gg_L \frac{TU}{\log T\log U}
$$
eligible prime pairs. Indeed the sum of discrepancies is at most $O_{L,A}(TU/(\log U)^A)$ for any fixed $A$, after multiplying the maximum discrepancy per modulus by $O(T)$ residue classes. One applies the prime-counting version at both fixed interval endpoints. The required moduli are below the theorem's range because $T\le U^{1/4}$ here. The main term per eligible $t$ is asymptotic to a positive fixed multiple of $U/\log U$. Discarding the $u$ that divide $Q'$ costs $O(T\log X)$ pairs. [Bombieri, *On the large sieve*](https://doi.org/10.1112/S0025579300005313)

## Keep the growing conditions in the small-square sieve

For each remaining pair $u,t$, there are two residue progressions for $v$ modulo $Lt^2$, each with length $M\asymp_L H^{1/2}/T$. Put $\rho=\prod_{q\mid Q'}\rho_q(u)$ for the product of the local densities of their prescribed types. In addition to the two indicators in the fixed-prime proof, the partially split indicator is
$$
 w_{21}(v)=\frac{1-\chi(4u^3-27v^2)-1_{4u^3=27v^2\bmod q}}2 .
$$
Its nonzero Fourier coefficients have the same $O(\sqrt q)$ bound, and its mean is bounded below by an absolute positive constant for $q>W$. For example, the complete quadratic-character sum is $-\chi(-27)$ and there are at most two ramified values. Consequently $\rho\ge c_0^{\omega(Q')}=H^{-o(1)}$ uniformly. For the last estimate, the product of $n$ different primes is at least $n!$. With a single absolute $C>1$, the finite Fourier completion error on **any** progression whose step is coprime to $Q'$ is at most
$$ E=C^{\omega(Q')}\sqrt{Q'}\log(2Q')=H^{\theta/2+o(1)} $$
as an upper bound. The factor includes the divisor sum $\prod_{q\mid Q'}(1+q^{-1/2})$. The argument uses Weil's bounds for cubic additive sums and Kloosterman sums. [Fourier formulas and interval completion](PrescribedCubicDiscriminants.md) · [Weil’s theorem](https://doi.org/10.1073/pnas.34.5.204)

Choose $\tau$ with $\theta<1-2\tau$. Fix $0<\kappa<\min(\tau, (1-2\tau-\theta)/2)$ and put $B_0=H^\kappa$. For $W<p\le B_0$ with $p\nmid Q'L$, there are at most two forbidden residues modulo $p^2$ because $u$ is a prime larger than $H^{1/3}$ and $p\ne t$. Counting the forbidden terms **with the same $Q'$ prescriptions** costs at most $2M\rho/p^2+O(E+1)$ on each progression. The primes of $Q'$ are already unramified. Choose $W$ so that $2\sum_{p>W}p^{-2}<1/4$. The combined completion errors $O((B_0+1)(E+1))$ are $o(M\rho)$ by the strict exponent inequality. A fixed positive fraction of $M\rho$ remains. This argument makes $W$ independent of the number of prescribed primes.

For $B_0<p\le B=H^{1/3}$ we may drop the extra local conditions in the **upper** bound for losses. Apart from $p=t$, there are again at most two roots modulo $p^2$. The relative main loss against the unrestricted scale $UV/T$ is $O(H^{-\kappa})$. The error $O_L(TUB)$ divided by that scale is $O_L(H^{-1/6+\tau})$. At $p=t$ the roots modulo $t^4$ give a relative loss $O_L(T^{-2}+T^2/V)$. The remaining $p>B$ cost $O_\eta(UH^{1+\eta}/B^2)$ by the quadratic norm argument, whose ratio to $UV/T$ is $O_\eta(H^{-1/6+\eta})$. These power savings dominate the logarithmic loss from prime $u,t$ and the uniform factor $\rho\ge H^{-o(1)}$.

Even when every prescribed prime splits, reducible cubics can be removed. A reducible monic cubic has an integer root $a$. Here $|a|\ll\sqrt U$ since $|v|\ll U^{3/2}$. Each $a,u$ fixes $v$, so the total loss is $O(TU^{3/2})$, a power smaller than $UV/T$. The count $S_1$ of surviving irreducible triples is at least $H^{5/6+2\tau/3-o(1)}$. Their cubic field discriminants are exactly $-d$ by the same index argument as before.

Heath-Brown's upper bound for the ordered collisions $S_2$ applies unchanged to this subset. Cauchy–Schwarz gives the minimum of the four exponents
$$
 5/6+2\tau/3,\quad 1,\quad 7/6-8\tau/3,\quad 13/12-4\tau/3
$$
with an arbitrarily small loss. For $\tau\le1/10$ the first is smallest. Let $\tau$ approach $\min(1/10,(1-\theta)/2)$ from below and absorb the difference in $\epsilon$. This proves the stated bound for **different quadratic discriminants**. [Collision hypotheses, bound and Lean check](PrescribedCubicDiscriminants.md)

## Finite certificates

For $f=z^3-71569z+547266720$ I verified the field discriminant $-3820915385443679$. The primes $2,3,5,7,11,13,17$ all split completely in the cubic. The prime 19 is inert in it. For $z^3-13877z+355314960$ the field discriminant is $-1610919079563523$. Each of the seven earlier primes has type $(21)$ and 19 has type $(3)$. Thus in the second quadratic field, 19 is its first split prime and detects a nonzero class modulo cubes. In both examples the polynomial index is 46. The seven-prime statements use exact prime ideal decompositions in the cubic fields. They do not require a computation of the full quadratic class group.

In a separate prime-$u$ box check, 27,112 representations gave 27,112 distinct quadratic discriminants and 81 patterns at $2,3,5,7,11,13$. The example boxes fix splitting at 2 and 3. I also factored all 10,130 small polynomials in the partially split check. The three local prescriptions at $11,13,17$ selected 84 residues in a complete period of 2,431. [Reproducible PARI certificates and box check](check-growing-cubic-prescriptions.gp) · [Consequences for lists that generate the Sylow subgroup](CommonSplitGenerators.md)

Syxtek (GitHub **Atlascassiel**), working with Codex. This extension uses the Bombieri–Vinogradov theorem for the two prime parameters, Heath-Brown’s collision bound, Weil’s exponential sums, and Hasse’s correspondence. The remaining question is the frequency of each full Sylow group.
