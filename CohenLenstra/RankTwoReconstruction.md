# Recovering an order-three plane from seven integers

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**An exact test.** Given seven integers, the formulas below decide whether they come from three different lines in a two-dimensional subspace of an imaginary quadratic class group killed by three. A line is a class of order three paired with its inverse. The test uses integer arithmetic alone. It does not require a list of fields, an ideal class group or a calculation of the fourth line.

Each choice of three lines that passes the nonzero conditions has exactly **48** representations. This gives a symmetric counting problem with a real volume and a factor at every prime. [Calculation of the product of the volumes](RankTwoMass.md)

I use Carlo Pagano's parametrization in [Part II, Definition 3.1 and Lemmas 3.2–3.5, pp. 17–22](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The manuscript credits Cogentic and Google DeepMind's Aletheia 2. Lemma 3.4 establishes uniqueness for data known to arise from a plane. Below I give the converse, the arithmetic acceptance test, and the multiplicity with and without the largest-line convention. The [Lean file](RankTwoReconstruction.lean) proves four algebraic identities used in the converse. The ideal theory and the counting argument are proved here in prose.

## The integer test

Write $D$ for the **signed** discriminant, so it equals the paper's $-D$. Fix a real $X\ge16$. Take $v>0$ and six nonzero integers

$$
(q_2,q_3,q_4)=(a,b,c),\qquad(n_2,n_3,n_4)=(x,y,z).
$$

For each $i$, use the other two indices $j,k$ in $\{2,3,4\}$. Define

$$
\begin{aligned}
m&=abc-v^3,\qquad N=xyz,\\
A_i&=q_i n_j n_k-v n_i^2,\\
S&=x^3bc+y^3ac+z^3ab,\qquad T=x^3y^3c+x^3z^3b+y^3z^3a,\\
U&=vS-N(2abc+v^3),\\
F&=S^2-6v^2 NS-4mT+3vN^2(4abc-v^3).
\end{aligned}
$$

1. Require $m\ne0$, and require $Y_i=A_i/m$ to be integers greater than one. Require $D=F/m^4$ to be a negative fundamental discriminant with $X\le |D|<2X$. Here fundamental means either squarefree and $1\bmod4$, or four times a squarefree integer congruent to 2 or 3 modulo 4.
2. Compute $u=U/m^2$ and $w_i=(2Y_i n_i+u q_i)/v$. These are automatically integers. Set $r_i=\gcd(Y_i,|q_i|)$. Require $r_i$ squarefree, $r_i\mid D$, and $\gcd(Y_i/r_i,|D|)=1$.
3. For each $i$, find the unique residue $\ell_i\bmod 2Y_i$ with
$$
\ell_i^2\equiv D\pmod{4Y_i},\qquad q_i\ell_i\equiv w_i\pmod{2Y_i}.
$$
Choose its representative in $[-Y_i,Y_i)$. Accept if all three satisfy
$$
0<|\ell_i|<Y_i<\frac{\ell_i^2-D}{4Y_i}.
$$

For the **symmetric count** $R(X)$ keep all accepted seven-tuples. Optional canonicalization selects positive $a,b,x$ and strictly increasing labels $(Y_i,|\ell_i|)$ in lexicographic order. This divides the count by 48. A further optional test composes and reduces $I_3\overline I_2$ as defined below and requires its label to exceed the other three. This last test picks a single omission, breaking any ties in the least norms.

### Worked example

For $(v,a,b,c,x,y,z)=(6,5,1,7,47,-51,-3)$, the determinant is $m=-181$. The formulas give $D=-45131$, $u=-780$ and the following three rows.

| $i$ | $Y_i$ | $q_i$ | $n_i$ | $w_i$ | $\ell_i$ | $(\ell_i^2-D)/(4Y_i)$ |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 69 | 5 | 47 | 431 | 31 | 167 |
| 3 | 87 | 1 | −51 | −1609 | −43 | 135 |
| 4 | 93 | 7 | −3 | −1003 | −37 | 125 |

For example, $5\cdot31-431=-276=-2(2\cdot69)$. The fourth label is $(111,71)$. This tuple passes all three versions of the test.

## Why it works

### Reconstruct the generators

Write $P=Y_2Y_3Y_4$. The polynomial identity

$$
U^2-4m A_2 A_3 A_4=v^2F
$$

gives $u^2-Dv^2=4P$. A rational number whose square is integral is integral, so $u\in\mathbb Z$. The next identity and its cyclic permutations give

$$
n_iq_i U=v^2 A_i^2-n_i^2 A_i m-q_i^2 A_j A_k,
\qquad
n_iq_i u=v^2Y_i^2-n_i^2Y_i-q_i^2Y_jY_k.
$$

Expanding $(2Y_i n_i+u q_i)^2$ and using this equality gives $w_i^2-Dq_i^2=4Y_i^3$. Thus $w_i$ is integral as well. Reducing these norm equations modulo 4 gives the parity needed for

$$
\beta=(u+v\sqrt D)/2,\qquad \alpha_i=(w_i+q_i\sqrt D)/2
$$

to lie in the full ring of integers $\mathcal O_D$. The relation between all four generators follows from a single factorization in a variable $L$.

$$
\prod_i(q_i m L+A_i n_i)-m^3 v^3 L^3
=(mL+N)(m^3L^2-mUL+A_2A_3A_4).
$$

At $L=\beta$, the last factor is $m^3(\beta^2-u\beta+P)=0$. Since $v\alpha_i=q_i\beta+Y_i n_i$, cancellation gives

$$
\alpha_2\alpha_3\alpha_4=\beta^3.
$$

This forces the required product even when the norms share prime factors. Lean checks the four identities under the names **discriminant**, **norm_numerator**, **generator_norm** and **product_factorization** over any commutative ring.

### Reconstruct the primitive ideals

Fix a row and suppress $i$. We need a primitive integral ideal $I$ of norm $Y$ with $I^3=(\alpha)$. Here primitive means that $I$ is contained in no $p\mathcal O_D$ for a rational prime $p$.

For $p\mid Y$, we have $p\mid q$ exactly when $\alpha\in p\mathcal O_D$. Indeed, the coefficient of $(\delta+\sqrt D)/2$ in $\alpha$ is $q$, where $\delta$ is the parity of $D$. When that coefficient vanishes modulo $p$, the element becomes a scalar of norm zero modulo $p$. Its square vanishes in $\mathbb F_p$, so the scalar vanishes too. This includes $p=2$.

* At an unramified $p\mid Y$ the test requires $p\nmid q$. An inert prime cannot occur. At a split prime, exactly one prime ideal over $p$ occurs in $(\alpha)$, to exponent $3\,\mathrm{ord}_p(Y)$. Conversely a primitive cube root at such a prime forces this pattern.
* At a ramified $p\mid Y$ the sole prime ideal has exponent $3\,\mathrm{ord}_p(Y)$ in $(\alpha)$. This is at least three, so $p\mid q$. The cube root is primitive exactly when $\mathrm{ord}_p(Y)=1$.

These are exactly the three conditions on $r$. Unique factorization of ideals gives the unique cube root $I$. Write it as $I=(Y,(\ell+\sqrt D)/2)$. The norm condition on the second generator gives the first congruence in step 3. Membership $\alpha\in I$ gives the second one.

Here is an explicit solution that also proves uniqueness. Put $h=Y/r$ and $\ell=2t+\delta$. Since $\gcd(q,h)=1$, take

$$
t\equiv ((w-\delta q)/2)\,q^{-1}\pmod h.
$$

Do the division by two in the integers first. For odd $p\mid r$ take $2t+\delta\equiv0\bmod p$. If $2\mid r$, take $t\equiv D/4\bmod2$, since $4t^2\equiv D\bmod8$. These coprime moduli multiply to $Y$. The ideal already proved to exist supplies a solution, and these prescriptions allow only one. Step 3 is exactly strict reduction for this ideal.

### Recover the plane

The product relation gives $(I_2 I_3 I_4)^3=(\beta)^3$. The fractional ideal group is free abelian, hence $I_2 I_3 I_4=(\beta)$. Each strict reduced ideal with $Y_i>1$ represents a nonidentity class. Each class has order three because its cube is principal.

Two inverse classes would make the third class trivial. Two equal classes would make all three equal. In that case uniqueness of reduced representatives would give three identical ideals. Each $\alpha_i$ would be $\pm\beta$ since the units for $D<-4$ are $\pm1$. This contradicts $2Y_i n_i=v w_i-u q_i\ne0$. Thus the three lines are distinct and span a plane $H$. The fourth line is generated by $[I_3][I_2]^{-1}$.

## From a plane back to the integers

Choose any line to omit. Order the other three lines and orient each by choosing one of its two nonzero classes. Require the three classes to multiply to the identity. Take their unique reduced primitive ideals $I_i$, and put $Y_i=N(I_i)$. These ideals satisfy strict reduction because a class on a reduction boundary is its own inverse. Take a generator $\beta$ of $I_2I_3I_4$ with $v>0$, or $u>0$ if $v=0$. Choose generators $\alpha_i$ of $I_i^3$ with product $\beta^3$. The product is attainable by adjusting a sign. These choices agree with the construction in Definition 3.1 when a largest line is omitted. Changing the signs of the three auxiliary generators in that construction induces all even sign changes on the $\alpha_i$.

The element $\beta\overline{\alpha_i}/Y_i$ is integral, since the product of $I_i$ with its conjugate is $(Y_i)$. Its coefficient of $\sqrt D/2$ is $n_i=(v w_i-u q_i)/(2Y_i)$. Each $q_i$ is nonzero, since a rational generator of $I_i^3$ would give $I_i=\overline I_i$. Call an omission **nondegenerate** when $v m n_2 n_3 n_4\ne0$.

Here is a direct check of $A_i=mY_i$ valid for every omitted line. It also works over any characteristic-zero field after adjoining square roots and splitting the quadratic algebra. Write $L(t)=t-t^{-1}$. Choose square roots of $Y_i$ and use their product for $\sqrt P$. In one embedding put $t=\beta/\sqrt P$ and $s_i=\alpha_i/Y_i^{3/2}$. Their conjugates, with the chosen scalars fixed, are their inverses. We have $s_2s_3s_4=t^3$ and

$$
v\sqrt D=\sqrt P L(t),\qquad q_i\sqrt D=Y_i^{3/2} L(s_i),\qquad
n_i\sqrt D=\sqrt{PY_i}\, L(t/s_i).
$$

Expanding gives
$$
\begin{aligned}
L(t/s_j)L(t/s_k)-L(s_j)L(s_k)&=L(t)L(s_i/t^2),\\
L(t/s_i)^2-L(t)^2&=L(s_i)L(s_i/t^2).
\end{aligned}
$$
Multiply the first equality by $L(s_i)$ and the second by $L(t)$ and subtract. The result, scaled by $P^{3/2}Y_i/(\sqrt D)^3$, is $A_i=mY_i$. Taking norms of $v\alpha_i=q_i\beta+Y_i n_i$ gives $n_iq_i u=v^2Y_i^2-n_i^2Y_i-q_i^2Y_jY_k$. The polynomial identities above now recover $u,D,w_i$ whenever the omission is nondegenerate. Thus the integer test recovers exactly the original data. It is finite on a fixed window. In fact $Y_i<\sqrt{|D|/3}<X^{1/2}$, and the norms of $\beta,\alpha_i$ and $\beta\overline{\alpha_i}/Y_i$ give
$$
v,\ |q_i|<2X^{1/4},\qquad |n_i|<2X^{1/2}.
$$

### Why 48

For a fixed omission there are $3!$ orders. For any one order there are two orientations with product one. Indeed the three lines in the plane have a unique linear dependence up to nonzero scalar over $\mathbb F_3$, and every coefficient is nonzero. Once $\beta$ is normalized, four choices of the generator signs have product $\beta^3$. All $6\cdot2\cdot4=48$ choices are distinct in the seven integers by reconstruction.

An even sign change on the $\alpha_i$ changes the corresponding pairs $(q_i,n_i)$ by sign. It preserves $m$ and makes $q_2,q_3>0$ in exactly one way. Simultaneous inversion of the classes can be realized by $\beta\mapsto-\overline\beta$, $\alpha_i\mapsto-\overline{\alpha_i}$ for $v>0$. This fixes $v$ and the $q_i$ and negates all the $n_i$. Thus nondegeneracy is independent of the choices, and $n_2>0$ selects one of the two orientations. Sorting the labels finishes canonicalization.

## Exact count and the exceptional omissions

Let $P(X)$ count pairs $(D,H)$ in the window. Let $E(X)$ count **omissions** in those pairs for which $v=0$, or $v>0$ and $m=0$, or $v>0$, $m\ne0$ and some $n_i=0$. Each plane has four possible omissions, so

$$
\boxed{R(X)=192 P(X)-48 E(X).}
$$

This is an exact identity without estimates. For the version that omits the largest label only, the canonical count equals $P(X)$ minus the number of planes whose designated omission is degenerate.

**Use of the manuscript.** [Pagano, Part II, Propositions 4.1–4.3, pp. 25–37](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf) gives $O(B^{3.999}),O(B^{3.997}),O(B^{7/2})$, respectively, with $B=X^{1/4}$. The statements use a maximal omitted line. To apply the bounds to $E(X)$ we need a small extension of the proofs. Keep the ordering and generator choices, and delete only the maximality condition on $Y_1$.

* For $v=0$, the factoring argument starts with $(u/2)=I_2 I_3 I_4$, $u/2>0$ and $Y_i\mid u/2$. The divisibility follows from primitivity at each split or ramified prime. This gives the same $m_i=u/(2Y_i)$, $Y_i=m_jm_k$, and the same ramified factors and nine-integer system on pp. 25–26. The bounds on pp. 26–29 count that system using just the three retained ideals and their size bounds.
* For $m=0$, the argument on pp. 30–31 uses distinctness of the retained ideals, their primitivity, Lemma 3.3 on primes of $Y_i$, and (3.2)–(3.5). All apply to each of the three retained rows. Thus the reduction to $q_i=g r_i^3$, $v=g r_2r_3r_4$ in the notation of that proof and the subsequent lattice and congruence bounds are unchanged.
* For a zero $n_i$ with $vm\ne0$, reorder so $n_4=0$. The other two coefficients must be nonzero by $A_i=mY_i$. The six parameters on p. 36 recover the same three ideals by Lemma 3.4, whose argument uses no maximality. The two-variable count on pp. 36–37 uses $Y_i<B^2$, $v,|q_i|<2B$ and $|m|<16B^3$ as before.

In every case the recovered three ideals specify the plane and the missing line. Even allowing all four choices per recovered plane costs only a bounded factor. Section 4 does not need the fourth-ideal lattice estimate (3.12). Thus, using those estimates, $E(X)\ll X^{3999/4000}$. The extension concerns the three exceptional bounds only. No extension of the later nondegenerate estimates is used.

Write $T_D=|\mathrm{Cl}(D)[3]|$. The number of ordered independent pairs is $(T_D-1)(T_D-3)$, with 48 ordered bases per plane. It follows that
$$
R(X)=4\sum_{X\le |D|<2X}(T_D-1)(T_D-3)+O(X^{3999/4000}),
$$
where only negative fundamental discriminants enter the sum. Their number is asymptotic to $3X/\pi^2$ by squarefree counting. The [Davenport–Heilbronn first moment, stated in Bhargava and Varma, Theorem 1(a)](https://arxiv.org/pdf/1401.5875) gives mean $T_D\to2$. Consequently mean $T_D^2\to6$ is equivalent to
$$
R(X)\sim\frac{12}{\pi^2}X.
$$
The window and cumulative limits imply each other by differencing and geometric summation. This tests one moment at the prime 3. The [full conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) concerns the frequency of every finite abelian Sylow group at every odd prime. A limiting law alone need not imply convergence of unbounded moments.

## Reproduce the finite checks

Run **python -I -B check-rank-two-reconstruction.py --gp gp** in this directory with PARI/GP available. [Program](check-rank-two-reconstruction.py) · [Exact output](RankTwoReconstructionCheck.json) · [Prior reduced-ideal code](check-small-ideal-classes.py)

The finite test uses the endpoint convention $1024<|D|\le131072$. The earlier marked-form search selected 310 fields with at least two order-three lines. The program adds $D=-3321607,-3640387$, each with thirteen planes. PARI's **bnfinit** and **bnfcertify** check the class groups of all 312 selected fields. The comparisons of ideals, orderings and signs use exact integer arithmetic.

| Quantity | 310 selected fields | Two extra fields | Total |
|---|---:|---:|---:|
| Planes | 310 | 26 | 336 |
| Nondegenerate omissions | 1,075 | 91 | 1,166 |
| Degenerate omissions | 165 | 13 | 178 |
| Raw tuples | 51,600 | 4,368 | 55,968 |
| Planes with all omissions degenerate | 13 | 1 | 14 |
| Canonical tuples omitting the largest label | 250 | 22 | 272 |

As a reverse check the program starts from zero field information and searches $1\le v,a,b,|c|\le4$, $1\le x,|y|,|z|\le15$. Of the 6,912,000 tuples, 49 pass the canonical symmetric test in the finite window. Exactly 27 also pass the largest-label rule. Both complete lists, including the reconstructed labels, agree with the forward calculation restricted to that box. Finite checks do not establish an asymptotic.

[Next calculation and the remaining counting problem](RankTwoMass.md) · [Earlier sparse-set bound](CubicRatioExceptions.md) · [Good-prime Fourier calculation](CubicResidueFourier.md)
