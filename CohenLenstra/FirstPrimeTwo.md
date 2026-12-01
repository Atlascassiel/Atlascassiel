# The first inert prime can be 2 at every cyclic 3-power

Fix positive integers $e,j$. There is an imaginary quadratic field $K$ in which 2 and 31 split, the full 3-primary class group is cyclic of order $3^e$, and either prime ideal above 2 has class of **exact** order $3^e5^j$. Consequently 2 is inert in the unique cubic field of discriminant $\operatorname{disc}(K)$. It is also inert in the degree-$3^e$ field arising from the full unramified cyclic quotient. For fixed $e$, different $j$ give different quadratic fields.

At $e=2$ this gives infinitely many fields on the cyclic side of the open comparison between $C_9$ and $C_3\times C_3$, all with the same first inert prime. The Cohen–Lenstra question still requires the limiting frequencies in discriminant order. [Exact problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [The pair count and its norm equation](FirstInertPrimes.md#counting-the-first-prime-pairs-at-two-with-one-cubic-at-a-time)

| $e$ | $j$ | Fundamental discriminant | Full class group | Order of the prime over 2 |
|---:|---:|---:|:---|---:|
| 1 | 1 | −30,583 | $C_{30}\times C_2$ | 15 |
| 2 | 1 | −14,503 | $C_{45}$ | 45 |
| 2 | 2 | −133,327 | $C_{225}$ | 225 |
| 3 | 1 | −48,599 | $C_{270}$ | 135 |

For example, $x^3-35x-83$ has discriminant −14,503 and reduces modulo 2 to the irreducible cubic $x^3+x+1$. Its prime above 2 has residue degree three. In the quadratic field the class number is 45. To test whether the fifteenth power of a prime above 2 is principal, solve $u^2+14503v^2=4\cdot2^{15}$ with $u,v$ odd. Only $|v|=1,3$ are possible. They give $u^2=116569$ or $545$, each strictly between consecutive squares. This is the cyclic outcome of the earlier test.

## A class-number sum with one prime fixed

Put $n=3^e5^j$, $Q=2^n$. The modular curve $X_1(31)$ parametrizes elliptic curves with a point of order 31. Write $F$ for Frobenius over $\mathbf F_2$ and $g=\langle3\rangle$ for multiplication of the marked point by 3. Let $T(n)$ count the geometric points fixed by $g^{-1}F^n$. Then $W(n)=T(n)/15$ counts ordinary geometric $j$-invariants whose curve has trace $t\equiv\pm7\bmod31$ over $\mathbf F_Q$.

Indeed, $2^5\equiv1\bmod31$, and 3 is a primitive root modulo 31. An eigenvalue equal to 3 up to sign yields trace $\pm(3+3^{-1})=\pm24=\pm7\bmod31$. The two eigenlines are distinct even after identifying opposite signs. Exactly one line supplies the chosen eigenvalue class, with 15 generators modulo sign. The two generic twists have opposite traces, so the positive trace counts each selected invariant once. A fixed marked point descends up to a twist of its underlying curve over $\mathbf F_Q$; the isomorphism with its Frobenius conjugate gives this twist over a finite field. The sole supersingular invariant in characteristic two has possible traces $t=0$ or $t^2=2Q$ in odd extension degree. Both conflict with $t^2\equiv18\bmod31$. All cusps are rational when $Q\equiv1\bmod31$, and the diamond group acts freely on each of the two cusp fibers over $X_0(31)$. Thus the count has no cusp or exceptional-automorphism terms. [Diamond and Im on the level structure](https://wstein.org/msri06/refs/Diamond-Im-Modular_forms_and_modular_curves.pdf) · [Waterhouse, Theorem 4.1](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf)

For each selected positive odd $t<2\sqrt Q$, write $t^2-4Q=Df^2$ with $D$ a negative fundamental discriminant. Then $f$ is odd and $D\equiv1\bmod8$, so 2 splits. Frobenius $\pi=(t+f\sqrt D)/2$ generates $\mathfrak p^n$ for one prime $\mathfrak p$ above 2. This follows from its norm $2^n$ and odd trace, which make $\pi$ and its conjugate relatively prime. The distinct eigenvalues modulo 31 imply $31\nmid Df$ and 31 splits. In one residue factor the image of $\pi$ is 3 or −3.

If $\mathfrak p^{n/r}$ were principal for $r=3$ or 5, then $\pi$ would be an $r$th power times a unit. The only units are $\pm1$ because 2 splits. Neither $3$ nor $-3$ is a cube or fifth power modulo 31. This follows at once from the exponents 1 and 16 in the cyclic group of order 30, or by checking the 31 residues. Hence the order is exactly $n$. The conjugate ideal has inverse class and the same order.

The ordinary isogeny-class count gives the formula below. Here $h(D)$ is the maximal-order class number, $\chi_D$ is the quadratic character, and $\ell$ runs over primes dividing $a$.

$$
W(n)=\sum_t h(D)\sum_{a\mid f}a\prod_{\ell\mid a}(1-\chi_D(\ell)/\ell).
$$

The inner weights are positive integers by the order class number formula. Every $h(D)$ in the sum is divisible by $n$. The computation and period proof below show $W(n)/3^e\equiv5^j\bmod3$. At least one term therefore has $3^{e+1}\nmid h(D)$. Its prime above 2 has a power of order $3^e$, so that power generates the full 3-primary subgroup. In particular the class of the prime is nonzero modulo three times the class group. Under Hasse's correspondence the unique cubic is inert at 2. For the higher quotient, Frobenius acts on the $3^e$ cosets as translation by a generator, again a single cycle. [Bisson and Sutherland, §2.1](https://arxiv.org/pdf/0902.4670) · [Hasse's correspondence in Klagsbrun, Proposition 2.1](https://arxiv.org/pdf/1701.02834) · [Earlier Lean proof of weighted extraction](CyclicThreeCertificate.lean)

The two ideals over 2 are conjugate, so their common order identifies $j$ when $e$ is fixed. Also $|D|<4\cdot2^{3^e5^j}$. For sufficiently large $X$, this supplies at least $\lfloor\log_5(\log_2(X/4)/3^e)\rfloor$ distinct discriminants through $X$. This lower bound grows like $\log\log X$. Its ratio to $X$ tends to zero, leaving the desired positive-density asymptotic open.

## Why a finite certificate proves every exponent

On each even character $\chi$ of level 31 use the weight-two cusp forms. For a Hecke eigenvalue $a_2$, the Frobenius polynomial is $x^2-a_2x+2\chi(2)$. Multiply the blocks and the factors for the scalars 1 and 2. This yields a monic integer polynomial $P$ of degree 54. Subtracting the power traces weighted by $\chi(3)^{-1}$ from $1+2^n$ gives the first 54 entries of $T(n)$ by the fixed-point formula. The two choices of diamond-sign convention exchange the two eigenlines on the extension degrees here and give the same selected traces. For all $n\ge1$ the fixed points are simple, since Frobenius has zero differential. At $n=0$ the stored term is the trace functional used to start the recurrence. [Eichler–Shimura and modular Jacobians](https://ma.huji.ac.il/~deshalit/new_site/files/Modularity_Notes_2023.pdf) · [Exact coefficients and initial terms](FirstPrimeTwoRecurrence.json)

Here are the extrapolation details. Work in $R=\mathbf Z_p[x]/(P)$ and let $L$ be the linear functional determined by those 54 initial terms. Thus $T(n)=L(x^n)$ and all powers of $x$ make sense integrally. The constant coefficient of $P$ is a power of 2, so $x$ is invertible for $p=3,5$.

* For $p=3$, $x^{180}=1\bmod3$ and $x^{540}=1\bmod9$. For $j\ge1$, $5^{j+18}\equiv5^j\bmod540$. Repeated cubing raises the congruence between the corresponding powers of $x$ from modulus 9 to modulus $3^{e+2}$. This gives period 18 in $j$ for the digit $W(n)/3^e\bmod3$.
* Fix $j$ and put $B=x^{5^j}$. Then $B^{3^2(3^2-1)}=1\bmod3$, since $180$ divides $5^j\cdot72$. The normalized digit has period 2 in $e$ from $e=4$, by the argument below. Thus $1\le e\le5$ and $1\le j\le18$ suffice. Integer arithmetic gives 2 for odd $j$ and 1 for even $j$ in all 90 cases.
* For $p=5$, $x^{2600}=1\bmod5$ and $x^{13000}=1\bmod25$. Since $3^{300}=1\bmod13000$, raising to $5^j$ gives period 300 in $e$ for the digit $W(n)/5^j\bmod5$. For fixed $e$, take $B=x^{3^e}$. We have $B^{5^2(5^4-1)}=1\bmod5$, hence period 4 in $j$ from $j=4$.

For the period assertion, let $B^{p^s(p^\tau-1)}=1\bmod p$ and suppose $p^{k+1}$ divides $L(B^{p^k})$ for every $k\ge1$. Here $s=2$, and that divisibility follows from $T(n)=15W(n)$ and $n\mid W(n)$. Write $B^{p^s}=VU$ with $V^{p^\tau-1}=1$ and $U\equiv1\bmod p$. One obtains $V$ as the limit of $(B^{p^s})^{p^{i\tau}}$: successive terms agree modulo $p^{1+i\tau}$. Along a residue class of $k\bmod\tau$ the elements $V^{p^{k-s}}$ are constant for $k\ge s$. Applying $L$ to the limit shows $L(V^{p^{k-s}})=0$ in that class.

For $m\ge0$, $U^{p^m}=1+p^mH+O(p^{2m+2})$ with a fixed $H\in pR$. Indeed $(U^{p^m}-1)/p^m$ is in $pR$, and consecutive values differ by a multiple of $p^{m+2}$ by the binomial expansion for odd $p$. The limit gives $H$ and the stated error. Substituting $m=k-s$, the error vanishes modulo $p^{k+2}$ when $k\ge2s$. The integer $L(B^{p^k})/p^{k+1}\bmod p$ then depends only on $V^{p^{k-s}}$. Dividing by the unit $15/p$ yields the period of the required digit.

The 5-primary calculation gives an additional family. For $j=1,\ldots,7$, the two digits at $e=1,2$ are $(4,0),(3,4),(0,1),(1,2),(4,0),(3,4),(0,1)$. For every fixed $j$, take $e\equiv2\bmod300$ if $j\equiv3\bmod4$ and $e\equiv1\bmod300$ otherwise. At least one field at every such degree has **entire** 5-primary group $C_{5^j}$ and marked order $3^e5^j$. These witnesses too are distinct as $e$ varies. The extractions at 3 and 5 each select a field from the weighted sum. They need not select the same one.

## A route that loses the distinguishing digit

At level 13, use the diamond operator $\langle2\rangle$, $n=2^j3^e$ with $j\ge2$, and $m=n/12$. The analogous ordinary count is $W_{13}(n)=T_{13}(n)/6$. Here the trace residues are $\pm4\bmod13$ with square 3, which excludes the supersingular traces in even extension degree. The two character spaces have degree-two Frobenius polynomials; their diamond weights add to 1. For $F^{12}$ both have trace −7 and determinant 4096. Thus

$$T_{13}(n)=N_{\mathbf Q(\sqrt{-15})/\mathbf Q}(1-\alpha^m),\qquad
\alpha=(-7+33\sqrt{-15})/2.$$

At the unique prime above 3, the valuations of 3 and $\alpha-1$ are 2 and 3. Cubing increases the latter valuation by exactly 2, and raising to a power prime to 3 preserves it. The residue degree is one, so the norm gives $v_3(W_{13}(n))=2e$. This weighted sum always loses the digit at $3^e$ needed for the extraction. Changing the auxiliary level to 31 fixes that defect.

## Reproduce the checks

Run these commands from the CohenLenstra folder with standard Python 3.10+ and PARI/GP with modular-form support. The first command can run independently.

~~~sh
python check-first-prime-two.py
gp -q check-first-prime-two.gp > gp-output.txt
python check-first-prime-two.py --gp-output gp-output.txt
~~~

The GP script builds all Hecke blocks twice, using matrices and an independent calculation from trace forms. Direct sums over quadratic orders agree with the modular counts below. It also checks the four groups in the first table against reduced quadratic forms and verifies inertia at 2 in their cubic fields. The Python script checks the recurrence using integer arithmetic. Four auxiliary lemmas passed the pinned Lean 4.33.1 kernel and its axiom audit. The modular-curve identities and the infinite-family argument are written mathematics. [GP source](check-first-prime-two.gp) · [Pure Python verifier](check-first-prime-two.py) · [Lean source](FirstPrimeTwo.lean)

| Extension degree $n$ | 5 | 10 | 15 | 20 | 25 | 30 |
|---:|---:|---:|---:|---:|---:|---:|
| Direct and modular $W(n)$ | 5 | 70 | 2,220 | 69,110 | 2,235,975 | 71,582,940 |
| Selected quadratic fields | 1 | 2 | 11 | 66 | 373 | 2,114 |

Syxtek (GitHub **Atlascassiel**) with Codex. The proof uses the work of Waterhouse, Deuring, Eichler, Shimura and Hasse, and the class-number and modular-form computations in PARI/GP. The problem's Activity records earlier work by other contributors, including @perturbedmuffin on what the mean 3-torsion leaves open. [Problem Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Project checkpoint and credit receipts](Resume.md)
