# A uniform count of trivial Sylow groups with prescribed split primes

Fix any finite set $S$ of odd primes. For every odd prime $\ell$, at least
$c_S\sqrt X/\log X$ imaginary quadratic fields of absolute discriminant at most $X$ split at every prime of $S$ and have trivial $\ell$-Sylow group. The **same** $c_S>0$ and lower threshold for $X$ work for every $\ell$, including primes in $S$.

I obtain this from an integer statement. Write $h(D)$ for the class number of the field of negative fundamental discriminant $D$. There are a constant $M_S$ and a fixed prime progression of positive density such that, for each sufficiently large prime $r$ in it,

$$
\gcd\{h(D): r\mid D,\quad |D|\le M_S r(r+1),\quad (D/s)=1\text{ for all }s\in S\}=2 .
$$

A gcd of two guarantees a witness for each odd prime separately. Several witnesses can be needed. The genus-theory parity constraint makes two the exact gcd in this family. A lower count of order $\sqrt X/\log X$ still leaves open the positive limiting fraction in the Cohen–Lenstra conjecture. [Exact problem and field ordering](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## A concrete version using odd discriminants

Take a prime $r>3$ with $r\equiv1\bmod3$. Require $r$ to be inert in at least one of the six fields of discriminant $-7,-11,-19,-43,-67,-163$. These conditions have prime density $63/128$. The gcd of the class numbers over **odd** negative fundamental $D$ with $r\mid D$ and $|D|\le3r(r+1)$ is two when $r\equiv1\bmod4$ and one when $r\equiv3\bmod4$.

For example $r=37$ gives $h(-111)=8,\ h(-259)=4,\ h(-703)=14$. Their gcd is two. Every eligible class number is even by genus theory. At $r=31$, the two values $h(-31)=3$ and $h(-155)=4$ give gcd one. These values came from certified maximal-order computations and an independent quadratic-form check. [Reproducible PARI program](check-split-class-content.gp)

If $N_\ell^{\mathrm{odd}}(X)$ counts the odd fundamental discriminants in the original sample with trivial $\ell$-Sylow, the explicit conclusion is

$$
\liminf_{X\to\infty}\inf_{\ell\ \mathrm{odd\ prime}}
\frac{N_\ell^{\mathrm{odd}}(X)\log X}{\sqrt X}
\ \ge\ \frac{63}{128\sqrt3}.
$$

Kohnen and Ono obtained a stronger constant for each fixed prime when counting all discriminants, and Olivia Beckwith gave quantitative bounds with prescribed local behavior under conditions on those primes. My argument follows the class-number and Sturm-bound method. Its local inputs and its order of quantifiers are specified below. [Beckwith, introduction and Theorem 1.1](https://link.springer.com/article/10.1186/s40687-017-0109-x)

## How a finite coefficient bound controls the gcd

Let $H(n)$ be the Hurwitz class number, with $H(n)=0$ for indices outside its support. Bringmann and Kane's Lemma 2.6 gives a holomorphic modular form of weight $3/2$, level $4r$ and quadratic character with coefficients

$$
a_r(n)=H(rn)-rH(n/r).
$$

The second summand is zero when $r\nmid n$. The lemma handles the nonholomorphic term before any split condition is imposed. Multiplying coefficients by a Dirichlet character of modulus $m$ raises the level to a divisor of $4rm^2$ and multiplies the character by its square. This also applies to a principal character with zeros at the primes of its modulus. [Bringmann and Kane, Lemma 2.6](https://www.mi.uni-koeln.de/Bringmann/PeterssonQF357.pdf) · [Beckwith, twisting formula before the proof of Lemma 2.4](https://link.springer.com/article/10.1186/s40687-017-0109-x)

For $u>0,\ r\nmid u$ and $-u=Df^2$ a quadratic order discriminant, the order class-number formula gives

$$
a_r(ru)=\bigl(1-(D/r)\bigr)H(u).
$$

Indeed $H(u)$ is $h(D)/w(D)$ times a multiplicative conductor factor, where $w(-3)=3,\ w(-4)=2$, and otherwise $w(D)=1$. Its local factor at $r^j$ is $1+(r-(D/r))(1+r+\cdots+r^{j-1})$ for $j\ge1$, and 1 at $j=0$. Subtracting $r$ times the preceding local factor gives $1-(D/r)$ at every positive conductor exponent. This proves the displayed identity and cancels all contributions from a fixed field split at $r$ when the index has odd $r$-valuation and that field supplies the order discriminant. [Beckwith, Hurwitz class-number formula (2.1)](https://link.springer.com/article/10.1186/s40687-017-0109-x)

For an integral-coefficient form $F$ obtained by these quadratic twists, of level $L$ and quadratic character, write $I(L)=[\mathrm{SL}_2(\mathbb Z):\Gamma_0(L)]$. Its coefficient gcd is already attained through index $\lfloor I(L)/8\rfloor$, including index zero. To see this at a prime $p$, divide $F$ by the largest power of $p$ dividing all its coefficients. If the first nonzero coefficient modulo $p$ occurs at $n$, its fourth power has first nonzero coefficient at $4n$. That fourth power has integral weight six and trivial character. Sturm's theorem gives $4n\le6I(L)/12$. Applying this at each $p$ proves the gcd assertion, including at two and at the primes of the level. All forms used below have zero constant after filtering and at least one nonzero coefficient. [Sturm's theorem and proof, Stein §9.4](https://www.williamstein.org/books/modform/stein-modform.pdf)

## Prescribing an arbitrary finite set of split primes

1. Put $S'=S\cup\{3,5\}$, $A=\prod_{s\in S'}s$, $M=I(4A^2)/8$, and $B=\lceil M\rceil+2$. Choose an odd prime $q>B$, congruent to 3 modulo 4, with $(-q/s)=1$ for $s\in S'$, using the Chinese remainder theorem and Dirichlet's theorem. The seed discriminant $D_1=-q$ has odd class number by genus theory.
2. For each prime $\ell\mid h(D_1)$, apply Theorem A of Beckwith, Raum and Richter. Ask that all primes in $S'$, all odd primes through $B$ and all odd primes dividing any earlier seed split. This gives a new negative fundamental discriminant with class number prime to $\ell$. Each new seed has a fresh odd prime divisor exceeding $B$. The fields of discriminant $-4$ and $-8$ are excluded by the split conditions at 3 and 5. The seed class numbers now have gcd one. This qualitative existence theorem is the essential arithmetic input for arbitrary $S$. [Beckwith, Raum and Richter, Theorem A](https://arxiv.org/pdf/2305.19272)
3. Select $r\equiv1\bmod8$ and $r\equiv1$ modulo every odd prime through $B$ and every prime in $S'$. For each seed, prescribe a nonsquare for $r$ modulo one of its fresh odd prime factors and residue one at its other odd prime factors. The seed sets of odd prime factors are disjoint. This gives a nonzero residue class modulo a fixed integer. Every seed is inert at $r$, by quadratic reciprocity. Every negative fundamental discriminant of absolute value at most $B$ is split at $r$. These assertions hold for all sufficiently large primes in the progression.
4. In $a_r(n)$, keep the indices with $(-n/s)=1$ for every $s\in S'$. For the quadratic character $\chi_s$, the selector is $(\chi_s(n)^2+\chi_s(-1)\chi_s(n))/2$. Its product expands as a combination of twists of modulus $A$ and a common quadratic character on $\Gamma_0(4rA^2)$. Every retained order lies in a field split at $S'$, since $r\equiv1\bmod A$. This excludes both exceptional Hurwitz denominators. The filtered form has integral coefficients and zero constant. At $n=r|D_j|$, its value is $2h(D_j)$.
5. The finite coefficient cutoff is $\lfloor M(r+1)\rfloor$. If $n=ru$ is in that range, then $u\le B<r$ for large $r$. Whenever $-u$ is an order discriminant, its field is split at $r$ and the coefficient is zero. Outside the support it is also zero. If $r\nmid n$, every nonzero coefficient is $H(rn)$. Its fundamental field discriminant $D$ has $r\mid D$, all the required splits and $|D|\le Mr(r+1)$. The order formula makes that coefficient an integer multiple of $h(D)$.
6. The prefix has a nonzero coefficient by Sturm's bound. The gcd of the eligible field class numbers divides every prefix coefficient, hence all coefficients, in particular every $2h(D_j)$. It therefore divides two. Every eligible field has at least two rational primes ramified, since $r\equiv1\bmod8$ alone cannot give a negative fundamental discriminant. Genus theory makes each class number even. This proves gcd two. Relaxing the extra split conditions from $S'$ to $S$ preserves the conclusion. [Genus theory for negative fundamental discriminants](https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Computeralgebra/Publications-klueners/ranks.pdf)

In particular one class number has exactly one factor of two. Its 2-Sylow group is cyclic of order two and its discriminant has precisely two distinct prime factors by genus theory. For $r\equiv1\bmod8$ the other prime is odd. Indeed the only even possibilities are $-4r$ and $-8r$, in which the two prime discriminants split in one another, so the two-prime Rédei matrix is zero and the 4-rank is one. Thus a field with just one factor of two has discriminant $-rq$, $q\equiv3\bmod4$, with $(r/q)=-1$ by the same matrix. It is a separate witness from any specified odd-prime witness. [Rédei matrices and 4-rank](https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Computeralgebra/Publications-klueners/ranks.pdf)

## The bound three for odd discriminants

Twist $a_r(n)$ by the principal character modulo two. The constant and even coefficients vanish. The resulting level divides $16r$, giving coefficient cutoff $3(r+1)$. The only possible exceptional field at an odd index is $\mathbb Q(\sqrt{-3})$. It contributes only when $n$ has odd $r$-valuation, and the subtraction of conductor factors above makes its coefficient zero because $r\equiv1\bmod3$. Thus the filtered coefficients are integers.

For $r>3$, a retained index divisible by $r$ before the cutoff has $n=ru$, with $u=1$ or $3$. For $u=1$ the index is outside the Hurwitz support. For $u=3$ the field of discriminant $-3$ is split at $r$. Both coefficients vanish. At an odd index coprime to $r$, a nonzero coefficient is an integer multiple of the class number of an odd fundamental discriminant divisible by $r$. Each of the six seeds has class number one. A seed inert at $r$ supplies a coefficient equal to two, so the class-number gcd divides two. For $r\equiv1\bmod4$ every eligible field has even class number. For $r\equiv3\bmod4$ the field $D=-r$ is eligible and has odd class number by genus theory.

The six quadratic characters are independent by the Chinese remainder theorem on their six distinct prime conductors. The prime 3 supplies an independent factor $1/2$. Thus the density of usable $r$ is $(1-2^{-6})/2=63/128$. To turn primes into distinct fields, take $T/\log T<r\le T$, where $3T(T+1)\le X$ and $T\sim\sqrt{X/3}$. For large $X$ no $|D|\le X$ has three distinct prime divisors in that interval. Each field is counted at most twice. The prime number theorem in fixed progressions now gives the stated $63/(128\sqrt3)$. The general split-prime bound follows from the same argument with $M$ and its fixed progression. Every inequality holds for all $\ell>2$ at the same $X$.

## A mixed prescription with explicit seeds

Require 3 to be inert and $13,19,43$ to split. The two prime discriminants
$-1{,}177{,}657{,}519$ and $-1{,}177{,}660{,}207$ have these four signs and certified coprime class numbers $27{,}165$ and $14{,}093$. Here $A=31{,}863,\ 4A^2=4{,}061{,}003{,}076$ and $M=1{,}177{,}656{,}480$. Both seed prime divisors exceed $M+2$. Inertness at 3 excludes $-3$ and splitting at 19 excludes $-4$. Steps 3–6 therefore give the same gcd and count in this mixed family for every odd $\ell$. This argument uses the two certified seeds directly.

For instance at $r=73$, the certified values $h(-2263)=22,\ h(-4891)=20$ already give gcd two and satisfy all four signs. This small example tests the conclusion directly. The proof of the infinite progression uses the full congruences in step 3. The program also checks 447 Hurwitz prime-square identities. The accompanying Lean file proves the finite gcd implication, the indivisibility witness and the field-counting inequality. The modular and number-theoretic inputs are written proofs using the cited results. [PARI certificates](check-split-class-content.gp) · [Lean declarations](ClassNumberContent.lean)

I carried out this work as Syxtek (Atlascassiel), working with Codex. The class-number method, the seed existence theorem, modularity, and the Sturm bound are due to the authors credited above. The limit for the frequency of each fixed Sylow group remains open here.
