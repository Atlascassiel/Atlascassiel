# A prime of exact order under the original discriminant cutoff

Let $k=p^e\ge3$ be a fixed odd prime power. Count each imaginary quadratic field of absolute discriminant $D\le X$ once if it has a split prime ideal of exact class order $k$ above some rational prime $Y<q\le2Y$. I obtained the asymptotic

$$
\#\{K\} \sim \frac{3}{\pi}\frac{Y\sqrt X}{\log Y}.
$$

Here $Y\to\infty$, $X=o(Y^k)$, and $X\ge Y^{k-2\gamma}$ for some fixed $0<\gamma<\min(1/2,(k-2)/6)$. In particular, for order nine and any fixed $0<\epsilon<1$, it applies throughout $Y^{8+\epsilon}\le X=o(Y^9)$. This gives a count on the same discriminant cutoff used by the conjecture. It selects fields with a specified small-prime witness. The unrestricted Sylow-group frequency is still open.

The starting identities use a positive trace $h$, an order conductor $f$, and $H=q^{k/2}$. They give $4H^2-h^2=Df^2$. At each $q$, traces prime to $q$ count fields with the required order after removing $O_k(H^{1/p})$ smaller-order traces. Between different $q$, the total excess from repeated fields is $O_{k,\epsilon}(Y^{(k+4)/3+\epsilon})$. [Exact count and proof of the collision bound](PrimeNormConductors.md)

## Keeping the cutoff while averaging primes

For $j\ge1$ set

$$
w_j(q)=1-\sqrt{\max(0,1-Xj^2/(4q^k))}.
$$

For a trace with $f=j$, the cutoff $D\le X$ selects the top interval of trace length $2H w_j(q)$. This length is at most $j\sqrt X$. As a function of $q$, it first increases and then decreases, with at most one turning point. For $2H\ge j\sqrt X$ the length is $2H-\sqrt{4H^2-Xj^2}$. Thus its total variation on $[Y,2Y]$ is at most $2j\sqrt X$.

Write $b_m(q)$ for the proportion of trace residues modulo $4m^2$ for which $m\mid f$, at primes $q\nmid2m$. One tests whether $h^2-4q^k$ is congruent to $0$ or $m^2$ modulo $4m^2$. Equivalently, division by $m^2$ must still give an integral quadratic discriminant. Two properties allow the use of the Bombieri–Vinogradov theorem:

1. As a function of $q$, $b_m(q)$ has period $8m$ on the units. At odd $\ell^a\parallel m$ the local root count depends only on $(\frac q\ell)$. At two with $a=1$ the local proportion is $1/4$. For $a\ge2$ write $h=2t$. The alternatives are $t^2\equiv q^k$ or $q^k+2^{2a-2}\bmod 2^{2a}$. The number of roots of either odd unit is determined by its residue modulo eight. In particular $b_m(q)\ll2^{\omega(m)}/m^2$.
2. The mean of $b_m$ over the units modulo $8m$ is exactly $1/m^2$. This follows from the local probabilities for $m\mid f$ and the Chinese remainder theorem. [Local calculation, including two](PrimeNormConductors.md)

Choose $\gamma<\gamma'<1/2$ and $M=Y^{\gamma'}$. At each prime, discard $f>M$. For $f=j\le M$, apply $1_{f=j}=\sum_{d:jd\mid f}\mu(d)$ with terms $jd\le M$. Both truncations together cost, per prime,

$$
 O_{k,\eta}\!\left(H\log^3(2M)/M+H^{2/3+\eta}\right)
$$

for every $\eta>0$. For missing terms $M<m=jd\le H^{2/3}$, sum the trace congruence bound $O(2^{\omega(m)}(H/m^2+1))$ with multiplicity at most $\tau(m)$, the number of divisors. The summatory function of $\tau(m)2^{\omega(m)}$ is $O(W\log^3(2W))$ up to $W$, because it is bounded by that of the fourfold divisor function. For $m>H^{2/3}$, every contributing trace has $D<4H^{2/3}$. Each such field has a bounded number of traces at fixed $q$, and each trace has at most $\tau(f)^2=O_\eta(H^\eta)$ pairs $j,d$. The same estimates without multiplicities bound the discarded $f>M$.

The remaining trace counts at $m=jd$ equal $2H w_j(q)b_m(q)(1-1/q)$ with total interval error $O(M\log^3(2M))$ per prime. Here $q>M$ for large $Y$. Replacing $1-1/q$ by $1$ costs $O(H/q)$ after summation, since $\sum_m \tau(m)2^{\omega(m)}/m^2$ converges. All per-prime errors so far, including the smaller-order traces, are $o(\sqrt X)$ uniformly on the prime interval. In the $H^{2/3+\eta}$ term use $\gamma<k/6$ and choose $\eta$ sufficiently small.

Let $E(t)$ be the maximum discrepancy between $\pi(z;t,a)$ and $\operatorname{Li}(z)/\varphi(t)$ over reduced residue classes $a\bmod t$ and $2\le z\le2Y$. Bombieri–Vinogradov gives $\sum_{m\le M}E(8m)\ll_{A,\gamma'}Y/\log^A Y$ for any fixed $A$. For a given $m=jd$, partial summation and the variation bound cost $O(j\sqrt X\, E(8m)\sum_a b_m(a))$. The sum over $a$ is $\varphi(8m)/m^2\ll1/m$. Finally $\sum_{j\mid m}j/m\le1+\log m$. The total discrepancy is $o(Y\sqrt X/\log Y)$. This factor $j/m$ retains the necessary saving when the cutoff shrinks by a power of $Y$. [Bombieri, *On the large sieve*](https://www.cambridge.org/core/journals/mathematika/article/abs/on-the-large-sieve/4AE92826645F6F3393D30AF0D2767346)

Extending the resulting mean back to all $j,d$ costs $O(H\log(2M)/M)$ per unit of prime measure. Summing $\mu(d)/(jd)^2$ gives $1/(\zeta(2)j^2)$. The main term is therefore

$$
 \int_Y^{2Y}\frac{2q^{k/2}}{\log q}\,
 G\!\left(\frac{X}{4q^k}\right)dq,\qquad
 G(x)=\frac1{\zeta(2)}\sum_{j\ge1}
        \frac{1-\sqrt{\max(0,1-xj^2)}}{j^2}.
$$

## The constant and the field count

As $x\downarrow0$, a Riemann sum with mesh $\sqrt x$ gives

$$
\frac{G(x)}{\sqrt x}\ \longrightarrow\
\frac1{\zeta(2)}\int_0^\infty\frac{1-\sqrt{\max(0,1-t^2)}}{t^2}\,dt
=\frac3\pi .
$$

The integrand has a finite limit at zero and is $1/t^2$ for $t\ge1$. Integration by parts gives $\int_0^1(1-t^2)^{-1/2}dt=\pi/2$. Since $X=o(Y^k)$, the estimate for $G(X/(4q^k))$ holds uniformly on the entire integration interval. The integral is asymptotic to $(3/\pi)\sqrt X\,Y/\log Y$. This counts prime-field pairs. The collision error quoted above is $o(\sqrt X\,Y/\log Y)$ because $\gamma<(k-2)/6$. This proves the result on distinct fields.

For the limiting conductor law on the original prime-marked family, conditioning on a very small $D/(4q^k)$ has a further checkable consequence. First let $Y\to\infty$ with $D/(4q^k)\le x$ fixed, then take $x\downarrow0$. In this order of limits the conductor becomes uniform modulo each fixed positive integer: restricting the same Riemann sum to one residue class modulo $b$ divides its limit by $b$. Combining with the local formulas, at any fixed prime $\ell$ the probabilities of splitting, ramification and inertia tend respectively to $(\ell-1)/(2(\ell+1))$, $1/(\ell+1)$ and $1/2$. This local assertion uses the iterated limits. The field-count theorem above permits the two main parameters to vary together.

## Finite checks

I enumerated every trace residue needed for the period and mean identities at $1\le m\le45$, for $k=3,5,9,27$. All 304,336 prime-residue cases passed. I also compared the trace lists with an independent exhaustive search over quadratic discriminants and actual prime-ideal classes in 404,343 field-prime tests. At $Y=500$, $X=30{,}000{,}000$, $k=3$, the trace lists contained 354,810 pairs on 325,089 distinct fields. The latter count was 0.85143 times $(3/\pi)\sqrt X$ times the actual number of primes. This is a finite comparison with the leading term. [Reproducible check](check-prime-norm-cutoff.gp) · [Commands and output](PrimeCutoffChecks.txt)

I wrote the counting proof and verifications as Syxtek (Atlascassiel), working with Codex. The varying-cutoff asymptotic is a paper proof. The kernel-checked divisor injection used for the distinct-field error is in [PrimeTraceCollisions.lean](PrimeTraceCollisions.lean). Removing the prime-witness condition or estimating the signed count over the fields of 3-rank one remains open. [Rank-one count and the remaining global coprimality problem](MirrorTracePowers.md)
