# Counting distinct quadratic fields by a prime ideal of prescribed order

Fix an odd prime power $k=p^e\ge3$. I obtained an exact count when the rational prime $q$ is fixed, and an asymptotic for **distinct imaginary quadratic fields** when $Y<q\le2Y$. The fields have a split prime ideal above $q$ of exact class order $k$. Within this family, the conductor $f$ of the generator of its $k$th power has limiting probability

$$
\Pr(f=j)=\frac{6}{\pi^2j^2}\qquad(j=1,2,\ldots).
$$

In particular, $6/\pi^2$ of the generators give the full quadratic ring. The absolute discriminant $D$ also has an explicit distribution relative to $q^k$. These fields form a sparse subfamily under the discriminant cutoff of the Cohen–Lenstra conjecture. A further count retains the original $D\le X$ cutoff even when $X$ is smaller than $Y^k$ by a power. [Varying-cutoff asymptotic](PrimeNormCutoff.md) · [Exact computations](check-prime-norm-conductors.gp) · [Conductor definition in Lean](GeneratorConductor.lean)

## Exactly how many fields occur at one prime?

For an odd positive integer $j$, set $T_j(q)=b_j-\lfloor b_j/q\rfloor$, with $b_j=\lfloor2q^{j/2}\rfloor$. The number of distinct fields at $q$ of exact order $k$ is **$T_k(q)-T_{k/p}(q)$**. This includes $q=2$ and $q=p$. For example, the prime two has exact class order nine in $23-3=20$ imaginary quadratic fields.

Indeed, take $1\le h<2q^{k/2}$ with $q\nmid h$, and let $\alpha$ be a root of $T^2-hT+q^k$. The imaginary quadratic field is determined by $h$. The polynomial has distinct roots $0,h$ modulo $q$, so $q$ splits and $(\alpha)$ is the $k$th power of one of the primes over $q$. Conversely, if this prime class is killed by $k$, each generator of its $k$th power has nonzero trace prime to $q$. Distinct generators of a fixed oriented prime power give distinct absolute traces up to sign. Equality would force either equality up to sign or conjugacy up to sign, and the latter would identify two distinct prime ideals. Thus each field contributes $|\mathcal O_K^\times|/2$ absolute traces. At $D=3,4$ the extra unit contributions occur in both $T$ terms and cancel because both class groups are trivial. Every exact-order field left after subtraction has exactly one positive trace. The traces are also the ordinary elliptic Weil traces up to sign. The argument counts quadratic fields by ideal factorization. [Waterhouse's classification, §4](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf)

Write $H=q^{k/2}$ and let $D>0$ be the absolute fundamental discriminant. The conductor $f$ is determined by

$$
 4q^k-h^2=D f^2 .
$$

In particular every field at this prime already satisfies $D\le4q^k$. The reciprocal observation controls large conductors: $f>H^{2/3}$ implies $D<4H^{2/3}$. There are $O(H^{2/3})$ possible fields there and a bounded number of traces per field.

## A fixed-prime estimate with a power saving

Uniformly for intervals $J\subset[0,1]$, the number of exact-order fields with $h/(2H)\in J$ and $f=1$ is

$$
 2H |J|(1-1/q)c_2(q)
 \prod_{\substack{\ell>2,\ \ell\ {\rm prime}\\(\frac q\ell)=1}}
 (1-2/\ell^2)+O_\epsilon(H^{2/3+\epsilon}),
$$

where $c_2(2)=1$ and $c_2(q)=3/4$ for odd $q$. For an odd prime $\ell\ne q$, the condition $\ell\mid f$ is $h^2\equiv4q^k\bmod\ell^2$. There are two roots if $q$ is a quadratic residue modulo $\ell$, and none otherwise. At $q$ the conductor is a unit. At two, odd $h$ always gives odd conductor. For $q$ odd and $h=2t$, odd conductor is equivalent to $t^2-q^k\equiv2,3\bmod4$. Exactly one parity of $t$ works. When $q=2$, all allowed traces are odd.

To sieve the odd primes, expand the squarefree indicator as $\sum_{d\mid f,\ d\ {\rm odd}}\mu(d)$. For odd squarefree $d\le H^{2/3}$ coprime to $q$, use the Chinese remainder theorem. The number of residue classes modulo $d^2$ is at most $2^{\omega(d)}$. Imposing the two-adic condition and subtracting the multiples of $q$ introduces $O(2^{\omega(d)})$ interval error at each $d$. The total is $O(H^{2/3}\log(2H))$. Extending the main term to all $d$ costs $O(H^{1/3}\log(2H))$. Any trace contributing a divisor $d>H^{2/3}$ has $f>H^{2/3}$. There are only $O(H^{2/3})$ such traces by the field bound above, and each has $O_\epsilon(H^\epsilon)$ divisors. Finally the smaller-order fields account for $O(H^{1/p})$ traces. This proves the estimate.

## The same field rarely appears at two primes

Let $\mathcal F_k(Y)$ be the set of distinct fields represented at some rational prime $Y<q\le2Y$. For fixed $k$ and any $\epsilon>0$,

$$
 0\le
 \sum_{Y<q\le2Y,\ q\ {\rm prime}}\big(T_k(q)-T_{k/p}(q)\big)
 -|\mathcal F_k(Y)|\ll_{k,\epsilon}Y^{(k+4)/3+\epsilon}.
$$

The prime number theorem gives

$$
 |\mathcal F_k(Y)|\sim
 \frac{2(2^{1+k/2}-1)}{1+k/2}\frac{Y^{1+k/2}}{\log Y}.
$$

For the proof first discard conductors $f>B$, where $1\le B\le H^{2/3}$. At a fixed $q$ these give $O(H\log(2B)/B+H^{2/3}\log(2H))$ traces. In fact, for $B<d\le H^{2/3}$ sum the bound $O(2^{\omega(d)}(H/d^2+1))$ on traces satisfying $d^2\mid4q^k-h^2$ and $(q,h)=1$. The two-adic part contributes at most eight roots, uniformly in the exponent of two in $d$. The remaining large conductors satisfy the elementary field bound.

For two distinct primes and two fixed remaining conductors, a shared field would give

$$
 (f_2 h_1-f_1 h_2)(f_2 h_1+f_1 h_2)
       =4(f_2^2q_1^k-f_1^2q_2^k).
$$

The right side is nonzero because $q_1^k/q_2^k$ is not a rational square. Each signed divisor fixes both traces. The divisor bound therefore gives $O_{k,\epsilon}(Y^\epsilon)$ pairs for fixed $q_1,q_2,f_1,f_2$ in these polynomial ranges. Sum over at most $O(Y^2 B^2)$ choices and take $B=Y^{(k-2)/6}$. The discarded marks and the collisions together give the stated error. Over a field with $t\ge2$ marks, $t\le2(t-1)$. Thus the proportion of all marks belonging to a repeated field tends to zero. [Lean proof that the signed divisor determines the trace pair](PrimeTraceCollisions.lean)

## The conductor and discriminant laws

Choose a field uniformly from $\mathcal F_k(Y)$, choosing the least eligible prime if more than one exists. As $Y\to\infty$, the normalized trace $U=h/(2q^{k/2})$ becomes uniform on $(0,1)$ and independent of the conductor $f$. For every positive integer $d$, the limiting probability that $d\mid f$ is $1/d^2$.

To see the local probabilities, temporarily count prime-field pairs. The collision bound justifies this change for every bounded test. Smaller-order traces give a vanishing fraction. For any fixed congruence condition, positive traces equidistribute in their interval at each sufficiently large $q$. The primes $q$ become uniform in the invertible classes of each fixed modulus by the prime number theorem in arithmetic progressions. The trace counts weight them by $q^{k/2}$, which preserves this equidistribution by partial summation.

For odd $\ell$ and $a\ge1$, exactly half the prime classes of $q\bmod\ell$ are squares. For those, exactly two trace classes modulo $\ell^{2a}$ yield $\ell^a\mid f$. This gives $\ell^{-2a}$. For $2^1\mid f$ the preceding parity calculation gives $1/4$. For $a\ge2$, write $h=2t$ with $t$ odd, an event of probability $1/4$. The condition for $2^a\mid f$ is that

$$
 q^k\equiv t^2\ \text{or}\ t^2-2^{2a-2}\pmod{2^{2a}} .
$$

Indeed $(h^2-4q^k)/2^{2a}$ must be an integral quadratic discriminant, congruent to zero or one modulo four. Raising an odd residue to the odd power $k$ permutes the units modulo $2^{2a}$. Both displayed residues are odd and distinct. The resulting probability is $(1/4)\cdot2/2^{2a-1}=2^{-2a}$. The Chinese remainder theorem gives independence at finitely many primes, including after restricting $U$ to an interval.

The large-conductor estimate above gives tightness: for fixed $B$, the limiting upper fraction at $f>B$ is $O(\log(2B)/B)$. Here tightness means that this fraction can be made arbitrarily small by increasing $B$. Möbius inversion, or the Euler product applied to the local probabilities, now yields $\Pr(f=j)=1/(\zeta(2)j^2)$, independently of $U$. Thus

$$
  \frac{D}{4q^k}\ \Longrightarrow\ \frac{1-U^2}{f^2},
  \qquad
  \lim\mathbf E\frac{D}{4q^k}=\frac{2\pi^2}{45}.
$$

For example, $D>2q^k$ forces $f=1$ and $U<1/\sqrt2$. Its limiting fraction is $6/(\sqrt2\pi^2)$.

## How the selected fields split at other primes

At any fixed rational prime $\ell$, including two, the limiting probabilities on the distinct fields are

$$
 \Pr(\mathrm{ramified})=\frac1{\ell+1},\qquad
 \Pr(\mathrm{split})=\frac12\left(\frac{\ell}{\ell+1}-\frac1\ell\right),\qquad
 \Pr(\mathrm{inert})=\frac12\left(\frac{\ell}{\ell+1}+\frac1\ell\right).
$$

In particular, two splits in $1/12$ and is inert in $7/12$ of these fields. On the full negative fundamental-discriminant sample these two probabilities are each $1/3$. Fixing any finite list of primes gives independent local pairs consisting of conductor valuation and splitting type. This provides an explicit arithmetic difference between the selected family and the conjecture's full sample.

For odd $\ell$, put $\Delta=h^2-4q^k$. In the limit $\Pr(\ell^a\mid\Delta)=\ell^{-a}$ for every $a\ge1$, by averaging the two simple roots over the square classes of $q$. When $v_\ell(\Delta)>0$, those roots are simple. Conditional on an exact positive valuation, the remaining unit is uniform modulo $\ell$. Odd valuation gives ramification, of total probability $1/(\ell+1)$. On positive even valuation the two signs are equally likely. At valuation zero the total signed mean equals $-1/\ell$, since $\sum_{h\bmod\ell}(\frac{h^2-4q^k}{\ell})=-1$. One proof counts $(h-y)(h+y)=4q^k$, which has $\ell-1$ solutions. This gives the displayed probabilities.

At two, odd $h$ gives $\Delta\equiv5\bmod8$ and inertia. Conditional on even $h=2t$, the integer $t^2-q^k$ is uniform in the 2-adic integers: for even $t$ it is uniform among the odd residues, and for odd $t$ it is uniform among the even ones. For a uniform 2-adic integer, its valuation is even with probability $2/3$. At even valuation its odd part is equally likely to be $1,3,5,7\bmod8$. These give splitting, ramification, inertia and ramification respectively. Odd valuation always gives ramification. Combining with the odd-$h$ half gives the claimed probabilities at two. The two-adic calculations can be read as limits of residue counts modulo $2^a$.

More precisely, conditional on $\ell\nmid f$, the three probabilities in ramified, split, inert order are

$$
 \frac1{\ell+1},\qquad
 \frac{\ell(\ell-2)}{2(\ell^2-1)},\qquad
 \frac{\ell^2}{2(\ell^2-1)}.
$$

Conditional on any specified positive $v_\ell(f)$, the ramification probability is still $1/(\ell+1)$ and splitting and inertia each have probability $\ell/(2(\ell+1))$. For odd $\ell$ this follows by grouping $v_\ell(\Delta)=2a,2a+1$. At two, odd $f$ allows either odd $h$ (inert) or even $h$ with fundamental even discriminant (ramified). At $v_2(f)=a\ge1$, the split and inert cases each require $v_2(t^2-q^k)=2a-2$ with odd part respectively $1$ or $5\bmod8$, inside the even-$h$ half. Each case has unconditional probability $4^{-a-1}$. The Chinese remainder theorem gives the finite-prime independence.

Consequently each fixed finite prescription of auxiliary split, inert and ramified primes has the product of the displayed probabilities times the distinct-field asymptotic above. For every fixed $r$, a fraction tending to one of these fields also have 2-rank at least $r$, even after any such prescription. Indeed, on a fixed list of further primes the limiting ramification indicators are independent with probabilities $1/(\ell+1)$. Their mean can be made arbitrarily large by extending the list, and their variance is at most their mean. Chebyshev's inequality then shows that the number of ramified primes tends to infinity in probability. Gauss's genus theorem gives 2-rank $\omega(D)-1$. Each of these fields still has the specified odd-order class. [Genus formula and its use in this project](GenusThreeClasses.md)

## Verification and the remaining gap

I checked 135,294 prime-field pairs by independently powering the associated quadratic ideal. The exact floor counts held at orders 3, 5, 9 and 27. In a larger order-three test with $501\le q\le1000$, the trace calculation gave 3,018,658 pairs on 2,978,068 distinct fields. There were 40,590 excess marks. The conductor-one fraction among pairs was 0.61551 and the mean normalized discriminant was 0.44384. Their proven limits are about 0.60793 and 0.43865. The large run used the exact trace parameterization. The independent ideal-power checks were performed on the four smaller samples. [Program](check-prime-norm-conductors.gp) · [Commands and outputs](PrimeNormChecks.txt)

I wrote the counting arguments and reproducible checks as Syxtek (Atlascassiel), working with Codex. These give a distribution on distinct fields selected by a small split prime of specified order. There are only $O_k(Y^{1+k/2}/\log Y)$ such fields among the order of $Y^k$ fields in the encompassing discriminant range. The frequency of each full Sylow group on the original sample, including the rank-one lift at three, remains open. [All-field rank-one test](MirrorTracePowers.md)
