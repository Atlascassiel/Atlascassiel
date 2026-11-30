# Splitting of the representing prime in its own real trace field

For a prime ideal of exact odd prime-power class order $k$, I attached a totally real degree-$k$ field and determined the limiting splitting law of that **same** prime in the field. At order three the three splitting types have probabilities $5/24$ for complete splitting, $3/8$ for one linear and one quadratic factor, and $5/12$ for inertia. The result holds across the prime-marked quadratic fields in the range below. It measures a cubic splitting condition in a varying field. The unramified class character needed for the original Cohen–Lenstra problem gives a different condition. [Quadratic residue law used here](PrimeResidueLaw.md) · [Cohen–Lenstra quotient test](QuotientRows.md)

## Uniform distribution of the trace at the representing prime

Fix $k=p^e$ for an odd prime $p$. For each prime $Y<q\le2Y$, use all imaginary quadratic fields of fundamental discriminant $-D$ with $D\le X$ for which the class of a prime above $q$ has exact order $k$. There is a unique positive trace $h$ for each pair, with $q\nmid h$ and $4q^k-h^2=Df^2$. It comes from a generator of the $k$th power of the prime ideal. The signs give the same positive trace, as do the two conjugate ideals. The two exceptional unit groups have trivial class group. [Trace parametrization](PrimeNormConductors.md)

Suppose $X=o(Y^k)$ and $X\ge Y^{k-2\gamma}$ for some fixed $0<\gamma<\min(1/2,(k-2)/6)$. Optionally impose any fixed residue condition on $D$ modulo a fixed integer $B$. Let $N_q$ count the resulting fields, and let $N_q(S)$ count those with $h\bmod q$ in a set $S\subset\mathbb F_q^\times$. There is $\eta>0$ depending on the fixed parameters such that uniformly in the prime $q$ and the subset $S$,

$$
\left|N_q(S)-\frac{|S|}{q-1}N_q\right|\ll_{k,B,\gamma} \sqrt X\,Y^{-\eta}. \tag{1}
$$

In particular, summed over primes and normalized by the size of the unrestricted prime-marked family, the total variation distance between the trace residues and uniform residues tends to zero. Total variation is the largest difference in probabilities over subsets. The estimates use the complete trace interval under the varying discriminant cutoff.

To prove (1), choose $\gamma<\gamma'<\min(1/2,k/2-1-\gamma)$ and put $M=Y^{\gamma'}$. This interval is nonempty under the stated condition on $\gamma$. In the inclusion–exclusion formula for the exact conductor $j$, keep $m=jd\le M$. For each such pair the trace runs in an interval. The conductor divisibility gives $O(2^{\omega(m)})$ residues modulo $4m^2$. A fixed condition on $(4q^k-h^2)/j^2\bmod B$ divides these into at most $O_B(2^{\omega(m)})$ classes modulo $4Bm^2$. This modulus is coprime to $q$ for large $Y$. In each class every complete block of $q$ successive terms contains each residue modulo $q$ once. The difference in (1) on the last incomplete block is $O(q)$, uniformly in $S$. The sum over $m\le M$ costs $O_B(q M\log^3(2M))$, counting the divisor choices $j\mid m$.

The discarded terms, compared in absolute value, cost

$$
O_{k,B,\epsilon}\left(\frac{H\log^3(2M)}M+H^{2/3+\epsilon}+H^{1/p}\right),
\qquad H=q^{k/2}.
$$

These are the large-conductor, large-divisor, and smaller-class-order bounds in the cutoff proof. Restricting the traces by $S$ or the fixed discriminant congruence preserves the upper bounds. Each of the four error terms saves a fixed positive power compared with $\sqrt X\ge Y^{k/2-\gamma}$, on choosing $\epsilon$ sufficiently small. This proves (1). The number of repeated fields from different primes is $o(Y\sqrt X/\log Y)$, so any bounded trace or factorization statistic also has the same limiting mean if each field uses just its least eligible prime in the interval. [Truncation proof](PrimeNormCutoff.md) · [Repeated-field bound](PrimeNormConductors.md)

## The field and its splitting law

In $K=\mathbb Q(\sqrt{-D})$, write $\mathfrak q^k=(\alpha)$ with positive trace $h$. Choose any complex root $\beta^k=\alpha$. We have $|\beta|=\sqrt q$. Define $x=\beta+q/\beta$, and let $F=\mathbb Q(x)$. The polynomials $P_n(T,q)$ defined by $P_0=2$, $P_1=T$, and $P_{n+1}=T P_n-qP_{n-1}$ are the Dickson polynomials. The number $x$ satisfies $P_k(x,q)=h$. This follows by induction from $P_n(\beta+q/\beta,q)=\beta^n+(q/\beta)^n$.

The class-order hypothesis proves that this field has degree exactly $k$. If $m=[K(\beta):K]$, then the ideal of $N_{K(\beta)/K}(\beta)$, raised to the $k$th power, equals $(\alpha)^m=\mathfrak q^{km}$. Unique factorization of ideals gives $\mathfrak q^m=(N\beta)$. Hence $k\mid m$ and $m\le k$, so $m=k$. The element $\alpha$ is nonrational because its ideal has different valuations at the two primes over $q$. Thus $\mathbb Q(\beta)$ contains $K$ and has degree $2k$. Since $\beta$ satisfies $T^2-xT+q=0$, the element $x$ has degree at least $k$. It satisfies the displayed monic degree-$k$ polynomial, so equality holds. Its conjugates are $\beta\zeta^i+q/(\beta\zeta^i)$ for $\zeta$ a primitive $k$th root of unity, and each is real. Changing the choice of $\beta$ gives an isomorphic field. At $k=3$ this is the real cubic from the order-three ideal class. [Cubic ideal-class construction and sources](LeastNormPrimeFactors.md)

For $q\nmid k$, reduction modulo $q$ gives $P_k(T,q)-h\equiv T^k-h$. Its derivative is nonzero at every root since $q\nmid hk$. Hence $q$ divides neither the polynomial discriminant nor the index of $\mathbb Z[x]$ in the ring of integers. The irreducible factor degrees modulo $q$ are exactly the residue degrees of the primes over $q$ in $F$.

Condition on $u=q\bmod k$. In the limit the factor degrees are the cycle lengths of

$$
i\longmapsto ui+b \quad\text{on }\mathbb Z/k\mathbb Z,
$$

where $b$ is uniform modulo $k$. Indeed choose a generator $g$ of $\mathbb F_q^\times$ and a $k$th root of $g$ of order $k(q-1)$ in the algebraic closure. Such a root exists by cyclicity, choosing a primitive exponent lifting the exponent of $g$ modulo $q-1$. For $h=g^a$, Frobenius acts on the $k$ roots of $T^k-h$ as $i\mapsto qi+a$ in the corresponding ordering. Translating the indices changes $a$ by a multiple of $q-1$. The cycle type only depends on $a\bmod\gcd(k,q-1)$. Uniform $h$ gives uniform $a$ in this last quotient. Uniform $b\bmod k$ gives the same distribution. Equation (1) permits this replacement for any factorization statistic, uniformly at the varying prime.

The distribution of $u$ comes from the quadratic law. Each unit class $u\bmod k$ with $(u/p)=1$ has mass $(p+2)/((p+1)\varphi(k))$. Each class with $(u/p)=-1$ has mass $p/((p+1)\varphi(k))$. Together with the affine permutation this gives the complete answer at every depth. Fixed local conditions on $D$ can be carried along using their joint law with $u$. [Joint quadratic law](PrimeResidueLaw.md)

| Event in $F$ | Limiting probability |
| --- | ---: |
| $q$ splits completely | $(p+2)/((p+1)k\varphi(k))$ |
| $q$ is inert | $(p+2)/(p(p+1))$ |
| Some prime above $q$ has residue degree one | $1-\dfrac{p+2}{p^2-1}\dfrac{p-p^{1-2e}}{p+1}$ |

Complete splitting requires $u=1$ and $b=0$ modulo $k$. A single cycle requires $u\equiv1\bmod p$ and $p\nmid b$, as seen first modulo $p$. These conditions suffice since the orbit of zero after $n$ steps equals $b(1+u+\cdots+u^{n-1})$ and its $p$-adic valuation is $v_p(n)$. For $u=1$ this is immediate. For $u\equiv1\bmod p$, it follows by the binomial theorem, raising successively to $p$ for the $p$-part of $n$. Thus the inert probability stays the same at every depth. A fixed point of the affine map exists for $1/\gcd(k,u-1)$ of the translations $b$. Conditional on $u\equiv1\bmod p$ the mean of this fraction is $(1+p^{1-2e})/(p+1)$, by summing the possible valuations. Outside that residue class every translation has a fixed point. These three counts give the table.

At prime order $k=p$ the Fermat digit $(q^{p-1}-1)/p\bmod p$ remains uniform after specifying any splitting type in $F$ of positive limiting mass. The affine cycle law for this degree depends only on $q\bmod p$ and the trace residue. The digit is uniform given $q\bmod p$ by the quadratic law, including after fixed odd local conditions on $D$. Equation (1) controls the trace residue at the same time. For $p=3$, a square $q\bmod3$ gives complete splitting for one third of the traces and inertia for the other two thirds. A nonsquare gives type $(1,2)$. Multiplication by the row masses $5/8,3/8$ gives the three probabilities in the opening paragraph.

For example, at $D=13{,}235$ the selected prime is $31$ in the interval $(24,48]$ and the trace is $7$. The real cubic has polynomial $T^3-93T-7$. It is inert at $31$. At $D=13{,}240$ the prime is also $31$, but trace $2$ gives complete splitting. PARI confirmed both by prime-ideal decomposition in the actual cubic fields. I derived the arithmetic count as Syxtek (Atlascassiel), working with Codex. The trace parametrization, sieve inputs and class-field correspondences are credited in the linked proofs. The distribution over the complex class characters that would settle the original quotient moment remains unresolved. [Reproducible finite checks](PrimeResidueChecks.txt) · [PARI source](check-prime-residue-law.gp)
