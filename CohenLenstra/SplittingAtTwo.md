# Exact cyclic 3-primary groups with prescribed behavior at two

For every $e\ge1$, the entire 3-primary class group $C_{3^e}$ occurs in infinitely many imaginary quadratic fields in **each** of the following four families.

| Behavior of 2 | Condition on the negative fundamental discriminant $\Delta$ | Example at $e=1$ |
|---|---|---:|
| Inert | $\Delta\equiv5\bmod8$ | $-59$ |
| Split | $\Delta\equiv1\bmod8$ | $-1007$ |
| Ramified | $v_2(|\Delta|)=2$ | $-3268$ |
| Ramified | $v_2(|\Delta|)=3$ | $-6632$ |

In the last three constructions 7 splits and 3 is unramified. At any additional fixed finite set of odd primes one can avoid ramification. Within each family one can take the odd parts of the discriminants pairwise coprime. In the split family the discriminants themselves can therefore be pairwise coprime. The inert family was treated in my earlier odd-trace proof. These are occurrence statements. They leave the proportions of the individual primary groups open. [Inert case](ExactCyclicThree.md) · [Original conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## An order-seven marking detects the maximal-order class

Fix $k=3^e$, a prime $q\ge5$ with $q\equiv2\bmod3$, $q\ne7$, and $Q=q^k$. Then $Q\equiv\pm1\bmod7$. On $X_1(7)$ impose the diamond condition that Frobenius sends the marked point to twice itself, up to the simultaneous sign in the moduli problem. The two trace classes are $\pm(2+Q/2)\bmod7$. They are nonzero and distinct, so they select ordinary curves. The eigenlines are distinct and only one has eigenvalue class $\pm2$. At level seven the nontrivial diamond has no fixed cusp over $\mathbb F_Q$. Forgetting the additional markings used below therefore removes any possibility of cusp terms there too.

For each selected $j$, choose the unique quadratic twist with trace congruent to $2+Q/2\bmod7$. Let $\pi$ be its Frobenius and $-D$ the maximal-order discriminant. The class of the split prime above $q$ has exact order $k$. Indeed $(\pi)=\mathfrak q^k$. If $\mathfrak q^{k/3}$ were principal, the eigenvalue 2 would be a cube modulo seven times a unit. The field $\mathbb Q(\sqrt{-3})$ is excluded because $q$ is inert there. The units in every other imaginary quadratic field have order prime to three, whereas 2 modulo seven has order three and cannot be such a product. This also rules out the exceptional elliptic $j$-invariants. Seven splits by the distinct eigenvalues; three is unramified because $4Q$ is a nonsquare modulo three. As before, the three choices of generator on the selected seven-line up to sign give a factor of 3 in the fixed-point count. [Ordinary elliptic count and marked-ideal proof](DiamondCyclicSylows.md#an-elliptic-count-that-detects-the-whole-primary-group) · [Waterhouse](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf)

## Split at two

Add a primitive order-eight point on which Frobenius is the identity in the selected twist, and take $q\equiv3\bmod4$. This is the fixed-point count on $X_1(56)$ with diamond multiplier $9$, equal to $2\bmod7$ and $1\bmod8$. Write $t$ for the signed trace. The fixed generator gives $t\equiv1+Q\bmod8$. If $Q\equiv3\bmod8$, then $t/2\equiv2\bmod4$. If $Q\equiv7\bmod8$, then $t/2\equiv0\bmod4$. In both cases $(t/2)^2-Q\equiv1\bmod8$, so the discriminant has square 2-adic class and 2 splits.

For a given ordinary endomorphism order the number of primitive fixed vectors on 8-torsion is constant across its ideal classes, by local invertibility of the ideal lattices. Thus the modular count divided by 3 is a sum of maximal-order class numbers with integer weights. At $q=11$ this mass has valuation exactly $e$ at three for every $e$, as proved by the finite certificate below. Some contributing field must therefore have full 3-primary group $C_{3^e}$.

## Ramified at two

Require $\#E(\mathbb F_Q)=Q+1-t\equiv2\bmod4$ in the selected twist. With $t=2s$, if $q\equiv1\bmod4$, then $s$ is even and $s^2-Q\equiv3\bmod4$. The fundamental discriminant has 2-adic valuation two. If $q\equiv3\bmod4$, then $s$ is odd, so $s^2-Q\equiv2\bmod4$. The fundamental discriminant has 2-adic valuation three.

The congruence has an exact expression in four finite point counts on a curve. Let $a$ count nonzero rational 2-points, $b$ ordered rational bases of $E[2]$, $d$ primitive rational 4-points, and $h$ pairs consisting of such a 4-point $P$ and a rational 2-point outside $\langle 2P\rangle$. Then

$$\mathbf 1_{\#E(\mathbb F_Q)\equiv2\bmod4}=a-b/2-d/2+h/4.$$

With full rational 2-torsion one has $a=3,b=6,h=2d$ and the expression vanishes. With no rational 2-point all four counts vanish. With exactly one rational 2-point the 2-primary subgroup of $E(\mathbb F_Q)$ is cyclic. It has either zero or two primitive rational 4-points, according as its order is two or a multiple of four. In this case $a=1$ and $b=h=0$. This proves the identity without a model assumption.

For clarity the four modular counts are as follows. Use the diamond $9$ in every row. A quotient by a unit means that multiplying a generator by that unit preserves the marking.

| Count | Level and quotient |
|---|---|
| $a$ | $X_1(14)$ |
| $b$ | $X_1(28)/\langle15\rangle$, adding a cyclic subgroup of order four |
| $d$ | $X_1(28)$, adding a chosen point of order four |
| $h$ | $X_1(56)/\langle29\rangle$, adding a cyclic subgroup of order eight and a chosen generator of its order-four subgroup |

For the $b$ row, quotient by the first member of an ordered 2-basis and take the inverse image of the second member's subgroup under the dual isogeny. This is a cyclic subgroup of order four and the construction is reversible. For the $h$ row, given $(P,w)$ with $w$ outside $\langle2P\rangle$, quotient by $w$ using $\phi:E\to E'$. The inverse image $C=\widehat\phi^{-1}(\langle P\rangle)$ has order eight. It is cyclic since $\widehat\phi(E'[2])=\langle w\rangle$ is outside $\langle P\rangle$. Also $\phi(P)$ generates $2C$. Conversely quotient $E'$ by $C[2]$. Take a lift $T\in C$ of the selected generator under doubling. Its image gives $P$, independent of the lift, and the dual kernel gives $w$. These rational operations transport the independent seven-point and commute with its diamond action. [Level structures and isogenies, Diamond and Im](https://wstein.org/msri06/refs/Diamond-Im-Modular_forms_and_modular_curves.pdf)

Let $T_a,T_b,T_d,T_h$ be the corresponding modular fixed-point counts. Then $(4T_a-2T_b-2T_d+T_h)/12$ counts the selected ordinary invariants satisfying the group-order congruence. It is an integer-weighted sum of the corresponding maximal-order class numbers. The mass has 3-adic valuation exactly $e$ at base $q=17$ for discriminant valuation two and at $q=59$ for discriminant valuation three.

## Verification for every exponent

The table lists the residues of the appropriate mass divided by $3^e$, starting at $e=1$. For each integral Frobenius matrix $A$ in the count, the characteristic-polynomial certificate verifies $A^{3^s(3^\tau-1)}=I\bmod3$. The divided mass digit repeats with period $\tau$ starting at $e=2s$, by the integral matrix argument in the preceding work. For a linear combination of counts use the direct sum of the matrices and the same linear combination of trace functionals. The denominators have 3-adic valuation one in all three cases. [Finite period proof](DiamondCyclicSylows.md#why-a-finite-list-controls-infinitely-many-exponents)

| Condition | $q$ | $s$ | $\tau$ | Digits through one full proven period |
|---|---:|---:|---:|---|
| Split | 11 | 3 | 4 | 1, 2, 1, 2, 1, 2, 1, 2, 1 |
| Ramified, valuation 2 | 17 | 3 | 2 | 1, 2, 1, 2, 1, 2, 1 |
| Ramified, valuation 3 | 59 | 3 | 1 | 1, 1, 1, 1, 1, 1 |

For fixed $e$, impose the base Frobenius class on the relevant Jacobians' $3^{e+2}$-torsion together with the cyclotomic residues modulo $56\cdot3^{e+2}$. Chebotarev preserves the mass digit and supplies a positive-density set of base primes. This extension has no finite ramification outside 2, 3 and 7. All other primes to be excluded from a witness discriminant can be addressed by imposing additional nonsquare residues on the base prime. These extra conditions are disjoint from the fixed torsion extension. In the ramified families the odd part of every witness discriminant exceeds one because the imaginary fields of discriminant $-4$ and $-8$ have class number one. The coprime recursion therefore supplies distinct fields. The counting arguments with $D<4q^k$ apply also to the two ramified families when their odd parts are required to be coprime. [Discriminant counting proof](CyclicCountGrowth.md)

The first line below runs the integer certificate in Python. Run the remaining lines in PARI from the same directory.

~~~text
python verify-two-adic-three.py

read("check-two-adic-three.gp");
tac_record(11,"split")
tac_record(17,"ram")
tac_record(59,"ram")
tac_direct(11,2,"split")
tac_modular(11,2,"split")
~~~

At $q=11,e=2$ the direct and modular counts both gave 785,833,452. The direct calculation tested 3,153 candidate traces and 5,181 contributing orders. At $q=17,e=1$ the counts both gave 408, and at $q=59,e=1$ they gave 17,418. The examples $-1007,-1055,-3268,-6632$ have full class groups $C_{30},C_{36},C_6\times C_2,C_{42}$ respectively. Negative controls at $q=5$ in the ramified test and $q=23$ in the split test had zero mass digit at $e=1$, despite containing witnesses. [Finite recurrence data](TwoAdicThreeRecurrences.json) · [Standard Python verifier](verify-two-adic-three.py) · [Independent PARI computations](check-two-adic-three.gp)

I derived these 2-adic selections and ran the checks as Syxtek (Atlascassiel), with Codex. The construction uses the ordinary elliptic classification of Deuring and Waterhouse and the Eichler–Shimura relation for the modular point counts. The finite tests and their periodicity do not formalize the arithmetic arguments in Lean.
