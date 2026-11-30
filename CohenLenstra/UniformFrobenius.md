# One set of base primes works for every exponent

Fix an odd prime $p$ and the splitting conditions in the bounded-index theorem. There is **one positive-density set of rational primes $q$** such that each $q$ supplies a field for *every* exponent $e\ge1$. In that field a prime ideal above this same $q$ has exact order $p^e$ and generates a subgroup of uniformly bounded index in the entire $p$-primary group. The absolute discriminant is less than $4q^{p^e}$. At a fixed $q$ the fields for different exponents are necessarily different: the two ideals above $q$ in any one quadratic field have inverse classes, hence the same order.

The same uniformity holds for the **exact** cyclic groups at $p=3,5,7,11,13$ in the previous finite-period certificates, and separately for each of the 2-adic conditions at three. Earlier Chebotarev arguments allowed the prime set and its density to depend on $e$. Here a single finite Galois extension works for all $e$. Its density counts base primes supplying witnesses. The Cohen–Lenstra law concerns all fields ordered by discriminant. [All-prime bounded-index result](BoundedCyclicIndex.md) · [Exact cyclic cases](DiamondCyclicSylows.md) · [Local behavior at two](SplittingAtTwo.md)

## The trace congruence

Let $A,B,Z$ be square matrices over $\mathbb Z_p$, with $Z$ commuting with $A$ and $B$. If $A\equiv B\bmod p^m$ for $m\ge1$, then

$$\operatorname{tr}(ZA^{p^e})\equiv\operatorname{tr}(ZB^{p^e})\pmod {p^{m+e}}\qquad(e\ge0).$$

Write $A=B+p^m E$. The matrix $Z$ also commutes with $E$. Expand $(B+p^mE)^{p^e}$ in ordered words in $B$ and $E$. The sole word containing no $E$ cancels the term on the right. Group the others under cyclic rotation. The trace with $Z$ inserted is constant on each orbit because the ordinary trace is cyclic and $Z$ commutes with both letters.

Take an orbit of size $p^h$. A word in it consists of $p^{e-h}$ repetitions of a block of length $p^h$. If it contains $t>0$ copies of $E$, then $p^{e-h}\mid t$. The orbit contributes a multiple of $p^{mt+h}$. Since $t\ge p^{e-h}\ge1+e-h$ and $m\ge1$, we have $mt+h\ge m+e$. This proves the congruence. The same proof works for every prime including two.

Commutation with $Z$ matters. For $p=3$ take $B=\operatorname{diag}(1,-1)$ and $A$ formed by replacing the upper-right zero with 3. Both matrices are involutions. Their cubes still differ by 3 in that entry, so the analogous **entrywise** statement modulo 9 fails. Multiplying on the left by the elementary matrix with a 1 in the lower-left corner makes that entry its trace and also disproves the twisted formula without the commutation hypothesis. The verifier enumerates all 4,245 nonzero small binary-word orbits indicated in its source and checks 2,520 integer trace cases on 1,260 noncommuting pairs. In 1,848 trace cases the modulus is sharp. [Reproducible exact checks](check-uniform-frobenius.py)

## Application to the quadratic class group

In the all-prime argument choose $\sigma$ acting by $u=1+p^r$ over $\mathbb Q(\zeta_N)$ and let $B=u c_\infty$ on the Tate module. It suffices to impose the Frobenius conjugacy class of $\sigma c_\infty$ on $J[p^{r+1}]$, together with the cyclotomic conditions modulo $N$ and $p^{r+1}$. This extension is fixed before $e$ is chosen. For every prime $q$ in that Chebotarev class, conjugate the lift of its Frobenius to obtain $A\equiv B\bmod p^{r+1}$. The conjugating Galois action commutes with the rational diamond $Z=g^{-1}$. The trace congruence gives, simultaneously for $k=p^e$,

$$\operatorname{tr}(g^{-1}A^k)\equiv \operatorname{tr}(g^{-1}u^kc_\infty)=0
 \pmod {p^{r+e+1}}.$$

For the scalar part, $q\equiv-u^2\bmod p^{r+1}$ gives $q^k\equiv-u^{2k}\bmod p^{r+e+1}$ by the same congruence in dimension one. Thus the modular count has valuation $e+r$ for every exponent at each of these primes, and the entire class-group deduction applies. Prescribing in addition a fixed list of nonsquare residues outside the ramified primes gives a single prime class enforcing that discrimination avoidance at every exponent. [Class-number extraction and Frobenius trace](BoundedCyclicIndex.md#count-marked-points-with-a-known-valuation)

For the exact finite certificates compare the Frobenius at $q$ directly with the base Frobenius at $q_0$. Match on the relevant Jacobians modulo $p^2$, and on the cyclotomic part modulo $p^2$ and the modular levels. At exponent $p^e$ the difference of every twisted fixed-point count is divisible by $p^{e+2}$. The mass denominators in the certificates have valuation one. Their digit after division by $p^e$ is therefore identical at every exponent, for all primes in the single finite Chebotarev class. At three the elementary odd-trace formula already has this property on its two residue classes modulo nine.

## An exact residue law for the weighted class-number sum

There is a larger fixed set of primes on which the normalized count is uniform at *every* $p$-adic precision. In the all-prime construction let $\mathcal P$ be the primes matching complex conjugation at level $N$ and on the $p^r$-torsion and cyclotomic characters. It has positive natural prime density. For $q\in\mathcal P$ denote the twisted point count at $k=p^e$ by $T_e(q)$. The preceding congruence with $m=r$ gives $p^{r+e}\mid T_e(q)$. Put

$$Y_e(q)=T_e(q)/p^{r+e}.$$

For each $e,d\ge1$ and each $a\bmod p^d$, **exactly $1/p^d$** of the primes in $\mathcal P$, in relative natural density, have $Y_e(q)\equiv a\bmod p^d$. The set $\mathcal P$ is independent of both $d$ and $e$. Moreover $Y_e(q)\bmod p$ is independent of $e$ at every individual $q$. Consequently a relative fraction $(p-1)/p$ of this one prime set satisfies $v_p(T_e(q))=r+e$ for *all* $e$ simultaneously. The class-number mass is $T_e(q)/b$ with $v_p(b)=1$, so its valuation has the same law shifted by one.

For the proof, work in the Galois image at precision $p^{r+d}$, retaining the level-$N$ characters. The scalar elements $u=1+p^r z$ with $z\bmod p^d$ form a central subgroup of order $p^d$ fixing $\zeta_N$, by the choice of $r$. They act by $u^2$ on the $p$-cyclotomic component. Multiplication by this subgroup partitions the preimage of the defining conjugacy class into orbits of equal size. The trace congruence makes $Y_e\bmod p^d$ a well-defined class function there.

For an element $F$ of that preimage, write $Q$ for its cyclotomic multiplier and $Z=g^{-1}$. On replacing scalars $v$ by $u$ in this orbit the difference of the unnormalized counts factors as

$$(u^k-v^k)\big[Q^k(u^k+v^k)-\operatorname{tr}(ZF^k)\big].$$

The bracket is $-2\bmod p$, since $Q\equiv-1\bmod p$ and $\operatorname{tr}(ZF^k)\equiv0\bmod p$. It is a unit because $p$ is odd. If $u=1+p^r z$ and $v=1+p^r z'$, the first factor has valuation $e+r+v_p(z-z')$ for $z\ne z'$ modulo $p^d$. After normalization the map on this orbit therefore preserves the valuation of differences, and is a bijection onto the residue ring. Chebotarev weights each conjugacy class by its size. Summing over these orbits gives $1/p^d$.

For the joint first digit, conjugate so $F=c_\infty+p^r E$ and write $Q=-1+p^r\delta$. In the word proof above, every orbit with at least two $E$'s contributes a multiple of $p^{r+e+1}$. Indeed $r(t-1)\ge e-h+1$ when $t\ge2$ and $p$ is odd. The words with one $E$ contribute $k p^r\operatorname{tr}(ZEc_\infty^{k-1})=k p^r\operatorname{tr}(ZE)$. The scalar expansion gives $1+Q^k\equiv k p^r\delta$ to the same precision. Thus $Y_e(q)\equiv\delta-\operatorname{tr}(ZE)\bmod p$ for all $e$. For each fixed $e$, the valuation surplus $v_p(T_e(q))-(r+e)$ consequently has relative densities $(p-1)/p^{j+1}$ at $j=0,1,\ldots$. A vanishing integer count has density zero in that assertion.

At $p=3$ there is an elementary example on the whole progression $q\equiv-1\bmod3$. For the odd-trace family the normalized sum is $(q^{3^e}+1)/3^{e+1}$. Write $q=-1+3z$. Lifting the exponent shows directly that this normalized expression preserves the 3-adic valuation of differences in $z$ and is congruent to $z\bmod3$ for every $e$. The prime number theorem for progressions then gives the uniform law at each precision. The verifier checked 216 complete scalar orbits and 19,674 residue instances in this elementary class-number formula. The uniformity concerns a **weighted sum across the quadratic fields produced by a base prime**. It leaves the mean number of surjections for an individual field population unresolved. [Odd-trace class-number identity](ExactCyclicThree.md#grouping-the-count-by-the-quadratic-field) · [The remaining quotient mean](QuotientRows.md)

## A terminating search for an index bound

The proof also gives a way to compute *some* valid $c(p,S)$ without first knowing the depth of Bogomolov's scalar. Fix the modular curve and its diamond as in the all-prime proof. Enumerate good primes $q\equiv-1\bmod N$ in increasing order. For a given $q$, compute $T_1$ and skip it if it vanishes. Set $r=v_p(T_1)-1$. The marked-order argument gives $p^{e+1}\mid T_e$ at every exponent, independently of any homothety assumption at $q$, so $r\ge1$.

The finite linear recurrence for $T_e$ evaluated at exponent $p^e$ comes from the integral Frobenius characteristic polynomial and the initial twisted traces. These are computable from modular forms, or from the finite point counts of the curve and its twists. Include the scalar eigenvalues $1,q$. Factor the characteristic polynomial modulo $p$ and choose $s,\tau$ with $A^{p^s(p^\tau-1)}=I\bmod p$, as in the previous finite certificates.

For $e\ge s$ the earlier matrix expansion gives, separately in each residue class of $e\bmod\tau$,

$$T_e=p^{e-s}L(V_*H)+O\bigl(p^{2(e-s)+2}\bigr).$$

Here $L$ is the integral trace functional, $H$ is a fixed integral matrix, and $V_*$ depends only on the residue class. The constant term vanishes because $p^{e+1}\mid T_e$ for every $e$. For $e\ge 2s+r-1$ the error is divisible by $p^{e+r+1}$. The residue of $T_e/p^{e+1}$ modulo $p^r$ is consequently periodic from that point. Check that $v_p(T_e)=e+r$ for $1\le e\le \max(1,2s+r-1)+\tau-1$. If any check fails, take the next prime. [Matrix expansion and construction of $s,\tau$](DiamondCyclicSylows.md#why-a-finite-list-controls-infinitely-many-exponents)

The positive-density set proved above contains a prime that passes all these finite checks. The search therefore terminates for each fixed $p,S$ and returns a valid bound $c=r-1$. The trace congruence carries the successful base certificate to a whole Chebotarev class even when the passing base is outside the original scalar construction. The algorithm gives no practical runtime bound. A search restricted to index one has no termination guarantee here. The exact frequency for every finite abelian $p$-group remains open.

## An index-one certificate at seventeen

At $p=17$ I found an index-one certificate using the single level $\ell=103$ and base $q_0=23$. For **every** $e\ge1$, infinitely many imaginary quadratic fields have their entire 17-primary class group isomorphic to $C_{17^e}$. The odd parts of their discriminants can be pairwise coprime. The same positive-density set of base primes works for all exponents. This extends exact cyclic occurrence to every odd prime through 17. The prescribed arbitrary splitting set in the general bounded-index theorem is a separate conclusion.

Here $(103-1)/2=51$, $23^{17}\equiv\pm1\bmod103$, and 23 is a nonsquare modulo 17. Apply the single-level modular selection with an eigenvalue of order 17. The Frobenius characteristic polynomial, including $1$ and $23$, has degree 786. Its period certificate has $s=2$ and $\tau=30$. The normalized mass digits through exponent 33 are

~~~text
16 1 16 | 3 3 6 3 8 2 1 1 2 13 5 4 3 5 9 16 3 2 16 15 6 1 5 6 6 1 4 16 1 16
~~~

The 30 terms following the bar repeat. A separate Python calculation verified the residual polynomial identity and all 63 digits through a second full period. For every one of the 51 nonzero character spaces I also matched the first two Hecke power traces against the independently evaluated coefficients of its modular trace form. The mass digit is always nonzero. Thus an order-$17^e$ marked class exhausts the primary group in at least one field for each exponent and admissible base. The prime 103 splits and 17 is unramified. Applying the finite-avoidance argument to odd primes yields infinitely many distinct fields. At discriminant $-45119$ a separate exact calculation gives the full group $C_{289}$. That example checks a group type independently and need not arise from the chosen base 23. [Underlying selection proof](DiamondCyclicSylows.md#an-elliptic-count-that-detects-the-whole-primary-group) · [Exact data](PrimeSeventeenRecurrence.json) · [Independent verifier](verify-seventeen.py)

The first line below verifies the finite certificate in Python. From the same directory, the PARI commands rebuild its polynomial and starting values modulo $17^{65}$.

~~~text
python verify-seventeen.py

read("check-diamond-traces.gp");
v=cdt_data(23,17,103);
[v[5],v[6],cdt_linear_mod(v,17^65)]
~~~

I derived this application and the finite verification as Syxtek (Atlascassiel), with Codex. The count uses the classical Galois, elliptic-curve and quadratic-order inputs cited in the preceding papers. The uniform trace argument is a paper proof.
