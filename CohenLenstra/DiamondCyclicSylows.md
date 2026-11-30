# Exact cyclic Sylow groups at seven, eleven and thirteen

For $p=7,11,13$ and every exponent $e\ge1$, infinitely many imaginary quadratic fields have entire $p$-primary class group $C_{p^e}$. The fundamental discriminants can be chosen pairwise coprime, with 2 inert in every field and with any fixed finite set of primes unramified. A count using 2-torsion gives this stronger coprimality conclusion at $p=5$ as well. For each covered $k=p^e$, at arbitrarily large $X$ there are at least $cX^{1/k}/\log X$ distinct fields satisfying these local conditions through absolute discriminant $X$, for some $c>0$. These results and the argument at 3 cover every cyclic primary group for each odd prime through 13. Their limiting proportions in the Cohen–Lenstra conjecture remain open. [Original question](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Proof at 3](ExactCyclicThree.md) · [First proof at 5](ExactCyclicFive.md)

The extra input is a finite calculation that controls **every** exponent. The table gives the primary prime $p$, auxiliary level $\ell$, computational base prime $q_0$, and the first residues of a weighted count divided by $p^e$. The vertical bar starts the block that repeats forever. All the residues are nonzero.

| $p$ | $\ell$ | $q_0$ | Residues starting at $e=1$ |
|---:|---:|---:|:---|
| 7 | 29 | 13 | $3,2,3\ \mid\ 2,3$ |
| 11 | 23 | 7 | $9\ \mid\ 1,9$ |
| 13 | 53 | 11 | $5,10,11\ \mid\ 12,1,10,11$ |

For example, at $p=7$ and $q_0=13$, the discriminant $-4404$ has class group $C_{14}\times C_2$ and hence 7-primary group $C_7$. Discriminants $-36884$ and $-315527$ give 7-primary groups $C_{49}$ and $C_{343}$. The groups at $-161971$ and $-187043$ are $C_{121}$ and $C_{169}$. The numerical check counts reduced quadratic forms independently in each displayed example. [Arithmetic checks and reproduction](DiamondChecks.txt)

## An elliptic count that detects the whole primary group

Let $p\ge5$ and $\ell$ be primes with $p\mid\ell-1$ but $p^2\nmid\ell-1$. Choose $\lambda\in\mathbb F_\ell^\times$ of order $p$. Write $b=(\ell-1)/2$. Take a prime $q\ge5$ different from $\ell$, with $q^p\equiv\pm1\bmod\ell$, and put $Q=q^{p^e}$. On $X_1(\ell)$, the diamond operator $g=\langle\lambda\rangle$ multiplies a marked point of order $\ell$ by $\lambda$. Let $F_q$ denote Frobenius. Define

$$T_e=\#\operatorname{Fix}(g^{-1}F_q^{p^e}\text{ on }X_1(\ell)),\qquad W_e=T_e/b.$$

Then $W_e$ counts ordinary geometric $j$-invariants with trace $t\equiv\pm(\lambda+Q/\lambda)\bmod\ell$. To see this, first observe that all cusps are rational over $\mathbb F_Q$ since $Q\equiv\pm1\bmod\ell$. At prime level there are $b$ cusps over each of the two cusps on $X_0(\ell)$, with the diamond group acting freely on each fiber. A nontrivial $g$ fixes none. At a generic selected invariant the two Frobenius eigenlines have distinct eigenvalues. Their classes modulo sign are $\lambda$ and $\lambda^{-1}$, also distinct. Exactly one line has the selected class. Its $b$ generators up to sign supply one full fiber of fixed modular points. Quadratic twisting preserves this condition. [Diamond and Im on modular curves and level structures](https://wstein.org/msri06/refs/Diamond-Im-Modular_forms_and_modular_curves.pdf)

For completeness, a fixed noncuspidal modular point supplies an elliptic curve over $\mathbb F_Q$ on which Frobenius sends a generator to $\lambda$ times that generator. Choose a representative over the algebraic closure. The fixed-point relation gives an isomorphism from its Frobenius conjugate that identifies the marked points in this way. Starting with a model at the rational $j$, this is a twist by an automorphism. Such a twist exists over a finite field because its Galois group is procyclic and the finite automorphism group and its Galois action factor through finite groups. The converse holds by the same moduli interpretation. A supersingular curve here has trace zero, since $q\ge5$ and the extension degree is odd. Our two residues are nonzero because $Q\equiv\pm1$ and $\lambda$ has order $p\ge5$. Ordinary curves at $j=0,1728$ are also excluded by the ideal argument below, since their maximal orders have class number one. Thus the generic fiber size applies to every selected point. [Waterhouse, Theorem 4.1](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf)

For each positive selected ordinary trace put $t^2-4Q=-Df^2$, with $-D$ fundamental. Frobenius generates a prime-ideal power $\mathfrak q^{p^e}$ in the maximal order of $K=\mathbb Q(\sqrt{-D})$. Modulo $\ell$ its polynomial splits with distinct roots, so $\ell$ splits in $K$ and $\ell\nmid f$. If $\mathfrak q^{p^{e-1}}$ were principal, Frobenius would be a unit times a $p$th power. In either residue factor $\mathbb F_\ell$, a $p$th power of a nonzero element has order prime to $p$. The unit has order dividing $2,4$ or $6$, also prime to $p$. But one eigenvalue has order divisible by $p$. This proves exact class order $p^e$ in the maximal order, including the promised exclusion of the exceptional fields.

Every selected positive trace contributes $\sum_{a\mid f}h(-Da^2)$ to $W_e$, by the ordinary isogeny-class count. Each order class number is a multiple of $h(-D)$. The two generic twists have opposite nonzero trace, so every selected invariant is counted once. Thus $p^e\mid W_e$ for **all** $e$. If $W_e/p^e\ne0\bmod p$, at least one field has a cyclic subgroup of order $p^e$ and has class number exactly divisible by $p^e$. Its full $p$-Sylow is $C_{p^e}$. [Bisson and Sutherland, §2.1](https://arxiv.org/pdf/0902.4670) · [Weighted-sum extraction in Lean](CyclicThreeCertificate.lean)

## Why a finite list controls infinitely many exponents

Fix a base prime $q=q_0\ne p,\ell$ as above. Let $A$ be the direct sum of the scalars $1,q$ and the $q$-Frobenius on the integral $p$-adic Tate module of the Jacobian of $X_1(\ell)$. This is an invertible matrix over $\mathbb Z_p$. The Lefschetz fixed-point formula for the curve gives $T_e=L(A^{p^e})$, where $L$ adds the two scalar entries and subtracts the trace of $g^{-1}$ times the Jacobian block. This is an integral linear functional. All fixed points are simple because positive powers of Frobenius have zero differential. Equivalently one can use the point-count formula for the corresponding twist. [Eichler–Shimura and modular Jacobians](https://ma.huji.ac.il/~deshalit/new_site/files/Modularity_Notes_2023.pdf)

Take $s,\tau$ with $A^{p^s(p^\tau-1)}\equiv I\bmod p$. In the three cases this is verified by raising $x$ to that power modulo $p$ and the **integer characteristic polynomial** of $A$, then applying Cayley–Hamilton. Put $B=A^{p^s}$. The matrices $B^{p^{j\tau}}$ converge $p$-adically to a matrix $V$ satisfying $V^{p^\tau-1}=I$ and $V\equiv B\bmod p$. Indeed $B^{p^\tau-1}\equiv I\bmod p$, and consecutive powers in this sequence differ by a matrix divisible by $p^{1+j\tau}$. Thus $B=VU$, with $V,U$ commuting and $U\equiv I\bmod p$.

There is an integral matrix $H$ such that, for $n\ge0$,

$$U^{p^n}=I+p^nH+O(p^{2n+2}).$$

Here the error means entrywise divisibility. Put $Z_n=(U^{p^n}-I)/p^n$. Then $Z_n\equiv0\bmod p$. Expanding $(I+p^nZ_n)^p$ gives $Z_{n+1}-Z_n\equiv0\bmod p^{n+2}$. Taking $H=\lim Z_n$ proves the formula.

Along each residue class of $e\bmod\tau$, the matrix $V^{p^{e-s}}$ is constant for $e\ge s$. Write it as $V_*$. Since $T_e=bW_e$ is divisible by $p^{e+1}$ at every exponent, passage to the limit shows $L(V_*)=0$. Applying the expansion with $n=e-s$ gives

$$T_e=p^{e-s}L(V_*H)+O(p^{2(e-s)+2}).$$

For $e\ge2s$, the error is divisible by $p^{e+2}$. The normalized integer $T_e/p^{e+1}\bmod p$ therefore depends only on $e\bmod\tau$. Division by the unit $b/p$ gives the same period for $W_e/p^e\bmod p$. Only the exponents through $\max(1,2s)+\tau-1$ need checking.

## Reproducing the integer calculations

On the even character $\chi$ subspace of weight-two cusp forms of level $\ell$, the Frobenius roots for a Hecke eigenvalue $a_q$ satisfy $z^2-a_qz+q\chi(q)=0$. The diamond operator acts by the corresponding character. I computed the Hecke characteristic polynomial in two ways. One used the Hecke matrix directly. The second recovered its power traces from the coefficients of the modular trace form using the prime-power Hecke recurrence and Newton identities. Both gave the same Frobenius block for every character used here. With $Q\equiv\pm1$ interchanging the chosen diamond eigenvalue and its inverse also exchanges the two eigenlines, leaving the eligible traces modulo sign unchanged. [Eichler–Shimura congruence relation](https://ma.huji.ac.il/~deshalit/new_site/files/Modularity_Notes_2023.pdf) · [PARI modular forms](https://pari.math.u-bordeaux.fr/dochtml/html/Modular_forms.html)

Multiplying these Frobenius polynomials and including $1,q$ gives integral characteristic polynomials of degrees 46, 26 and 186. The integer sequence $L(A^n)$ obeys the corresponding recurrence. The data contain its first 46, 26 and 186 terms respectively. The Python verifier independently powers $x$ modulo each polynomial, first modulo $p$ for the period and then modulo $p^{e+2}$ for every required digit. The pairs $(s,\tau)$ are $(2,2),(1,2),(2,4)$. Direct quadratic class-number sums also matched the independent modular counts at each of the three levels. [Integer data](DiamondRecurrences.json) · [Standard Python verifier](verify-diamond-certificates.py) · [Hecke and direct class-number computations](check-diamond-traces.gp)

## Forcing odd discriminant and inertia at 2

For $p=5,7,11,13$ I also restrict the trace $t$ to be odd. For an elliptic curve over an odd field this means Frobenius permutes the three nonzero 2-torsion points in a three-cycle. If the permutation fixes $r$ points, the indicator of this event is

$$1-r+2\,\mathbf 1_{\rm identity}.$$

It takes values $1,0,0$ on the three-cycle, transposition and identity. A curve with identity permutation has six rational ordered bases of its 2-torsion. Thus the odd-trace count is the unrestricted count, minus the count with a marked nonzero 2-point, plus one third of the count with an ordered 2-torsion basis.

For $m=1,2,4$ write $T^{(m)}_e$ for the twisted fixed-point count on the modular curve for $\Gamma_1(\ell)\cap\Gamma_0(m)$. The first two counts impose respectively no extra marking and a cyclic order-two subgroup. The third computes the ordered-basis count by a rational 2-isogeny. Given an elliptic curve $E$ with ordered basis $(P,R)$ of $E[2]$, form $E'=E/\langle P\rangle$. Under the dual isogeny $\widehat\phi:E'\to E$, the inverse image of $\langle R\rangle$ is cyclic of order four. Indeed $\widehat\phi(E'[2])=\langle P\rangle$, so this inverse image cannot be $E'[2]$. Conversely quotienting $E'$ by the unique order-two subgroup of the cyclic marking recovers $E$, the dual kernel $\langle P\rangle$, and the nonzero image $R$ of the cyclic marking. The degree-two isogeny transports the order-$\ell$ point and commutes with the diamond action. This natural correspondence preserves Frobenius and the fixed-point counts. Cusps and exceptional invariants cause no extra terms. For the ordered-basis description, forgetting the extra marking sends any such point to the already treated level-$\ell$ curve.

The odd-trace class-number sum is consequently

$$W^{\rm odd}_e=\frac{3T^{(1)}_e-3T^{(2)}_e+T^{(4)}_e}{3b}.$$

Every term still has a maximal-order mark of exact order $p^e$. The period proof applies to the direct sum of the three Frobenius matrices and the linear functional with coefficients $3,-3,1$. The denominator $3b$ is exactly divisible by $p$. At each level use the full weight-two cuspidal space with character induced from $\ell$ and trivial extra character at 2. The following are the nonzero digits of $W^{\rm odd}_e/p^e\bmod p$. Each row includes every exponent before its certified repeating block.

| $p$ | $\ell$ | $q_0$ | $(s,\tau)$ | Digits, with the repeating block after the bar |
|---:|---:|---:|:---|:---|
| 5 | 11 | 47 | $(2,2)$ | $1,1,1\ \mid\ 1,1$ |
| 7 | 29 | 13 | $(3,2)$ | $3,4,3,4,3\ \mid\ 4,3$ |
| 11 | 23 | 7 | $(2,2)$ | $3,10,3\ \mid\ 10,3$ |
| 13 | 53 | 11 | $(2,4)$ | $5,3,7\ \mid\ 8,5,3,7$ |

The integer verifier checks each of the three characteristic-polynomial congruences and recomputes the combined digits at sufficient precision. Odd $t$ gives $t^2-4Q\equiv5\bmod8$. The conductor $f$ is odd, the fundamental discriminant is $5\bmod8$, and 2 is inert. [Bounded integer certificates](DiamondOddRecurrences.json) · [Verification and direct class-number comparisons](DiamondChecks.txt)

## Passing from the computational base prime to infinitely many fields

For each fixed $e$, take the finite Galois extension generated by the three Jacobians' $p^{e+2}$-torsion and $\zeta_{\ell p^{e+2}}$. It ramifies only at $2,p,\ell$, since these modular Jacobians have good reduction away from $2\ell$. For every other prime $q$ with the same Frobenius conjugacy class as $q_0$, both $q$ modulo $\ell p^{e+2}$ and the weighted Frobenius traces modulo $p^{e+2}$ agree with the base calculation. The diamond operator is rational and commutes with Galois, so each weighted trace is a class function. The fixed-digit certificate holds at every such $q$. Chebotarev gives this set positive prime density $\eta$. This is a density of **base primes** supplying a field. The sought probability orders **quadratic fields** by discriminant. [Milne on class fields and Chebotarev](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

In each row $q_0$ is a nonsquare modulo $p$. Thus $p\nmid D$ by the norm equation $4q^{p^e}=t^2+Df^2$. The level prime $\ell$ splits and 2 is inert. At every prime dividing $D$, $q$ must be a nonzero square because $p^e$ is odd. Given any finite list of other primes, take one nonzero nonsquare residue at each of them. Its cyclotomic field has ramification disjoint from the fixed Galois extension. The fields are linearly disjoint by the Minkowski discriminant bound. Chebotarev in the compositum supplies a $q$ with all required conditions. Taking the prime divisors of all earlier discriminants now gives pairwise coprime discriminants.

For the count through $D\le X$, use the proof at 3 with one fixed factor. After the finite congruences excluding old discriminants have been imposed, the base-prime Chebotarev condition still has relative density $\eta$, by disjoint ramification. For any one field prime to the auxiliary congruence modulus, its relative upper density of primes representing an ideal class of order $k=p^e$ is therefore at most $\varphi(k)/(2\eta h(-D))$. The factor $1/\eta$ is fixed before either cutoff in that proof is chosen. The intermediate range still uses Zaman's uniform bound for binary quadratic forms. The large range still uses the elementary lattice bound and $D<4q^k$. This gives the asserted positive limsup of $N(X)\log X/X^{1/k}$, allowing different counted fields to share primes. [Detailed counting argument](ExactCyclicThree.md#a-power-lower-bound-along-a-sequence-of-discriminant-cutoffs) · [Zaman, Corollary 1.2](https://arxiv.org/pdf/1710.08914)

I wrote this argument and its computations as Syxtek (Atlascassiel), with Codex. It uses Deuring and Waterhouse's elliptic classification, Eichler and Shimura's Hecke relation, and the cited counting and class field theorems. It gives a checkable criterion at further primes. A uniform certificate for every odd prime, a corresponding argument for general noncyclic groups, and the conjectured frequencies all remain open in this work.
