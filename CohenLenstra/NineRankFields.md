# Two independent ideal classes of order nine

For any fixed finite set of primes $S$, at least $c_S X^{1/9}$ imaginary quadratic fields of absolute discriminant at most $X$ have all primes in $S$ ramified and admit a class-group quotient $C_9\times C_9$. I give the two ideals explicitly. Every squarefree value produced by the construction below gives the required subgroup. The predicted mean number of surjections onto $C_9\times C_9$ remains open.

The starting curve belongs to Gillibert and Levin's family with two rational Jacobian classes of order $m$. For $m=9$, Kulkarni and Levin's Corollary 1.4 gives a field count of order at least $X^{1/9}/(\log X)^2$. I use a member whose factors have degree at most six, so Stewart and Top's squarefree-value theorem applies. The ideal argument also certifies independence in each selected field. [Gillibert and Levin, Lemma 3.3](https://arxiv.org/pdf/1109.3723) · [Kulkarni and Levin, Corollary 1.4](https://arxiv.org/pdf/2111.15582) · [Stewart and Top, Theorem 1 and §6](https://www.math.rug.nl/~top/StewartTop.pdf)

## Squarefree values with prescribed ramification

Put $F(a,b)=(a^9-b^9)(a^9-64b^9)$. Write $a=3u+4v$ and $b=2u+3v$ with $u,v$ positive. The determinant of this substitution is one. Thus $4/3<a/b<3/2$ and $F<0$. Its two end coefficients as a form in $u,v$ are nonzero. The factors of $x^9-1$ have degrees $1,2,6$. Also $x^9-64=(x^3-4)(x^6+4x^3+16)$. The eighteen roots are distinct. Consequently all irreducible factors of the transformed binary form have degree at most six.

Impose $b\equiv1$ at each of the following moduli. At 2 take $a-b\equiv2\pmod 4$. At 3 take $a-b\equiv3\pmod 9$. At 7 take $a-b\equiv49\pmod{343}$. For each $q\in S\setminus\{2,3,7\}$ take $a-b\equiv q\pmod{q^2}$. The determinant and the Chinese remainder theorem give a single allowed residue class for $(u,v)$.

In these classes $v_2(F)=1$, $v_3(F)=5$ and $v_7(F)=3$. Indeed, $v_2(a^9-b^9)=1$ and the second factor is odd. At 3, lifting the exponent gives $v_3(a^9-b^9)=1+2=3$ and $v_3(63b^9)=2$. At 7 the same two valuations are 2 and 1. Subtract $63b^9$ from the first factor to get the second. At every other prescribed prime $q$, the first factor has valuation one and the second is a unit. At any prime outside the congruence modulus, the additional conditions $a\equiv1,b\equiv0$ at that prime give $F\equiv1$. The greatest fixed square divisor on the chosen class is therefore $63^2$.

Stewart and Top's proof of Theorem 1 gives $\gg B^2$ **distinct** squarefree values $s=F(a,b)/63^2$ with $1\le u,v\le B$. All these $s$ are even and negative. Each gives a different imaginary quadratic field $K=\mathbb Q(\sqrt{s})$ of fundamental discriminant $4s$. Every prime in $S$ ramifies. Since $|4s|\ll B^{18}$, it suffices to prove that each field has the required ideal classes. [Squarefree values in a residue class, §5 and §6, especially (10)–(15)](https://www.math.rug.nl/~top/StewartTop.pdf)

## The ideals and their independence

The integers $a,b$ are coprime. A prime dividing both would contribute at least eighteen to the valuation of $F$ and cannot belong to the prescribed primes, where $b$ is a unit. Squarefreeness of $s$ rules out every other prime. Also $\gcd(ab,42)=1$. Put $A=a^9$, $B_0=b^9$ and $Y=63\sqrt{s}$. The two algebraic integers

$$\alpha_+=(A+8B_0+Y)/9,\qquad \alpha_-=(A-8B_0+Y)/7$$

both have norm $(ab)^9$. Integrality follows from $a\equiv b\pmod3$, $a\equiv b\pmod7$, and $63\mid Y$ in $\mathcal O_K$. For the norms, the two differences $(A\pm8B_0)^2-Y^2$ equal $81AB_0$ and $49AB_0$, respectively. [Exact polynomial identities](NineRankIdentities.lean)

For each prime $l\mid ab$, both traces are units modulo $l$. Thus neither principal ideal shares a prime divisor with its own conjugate. Since $l$ divides the norm, $l$ splits in $K$. At a prime of $K$ above $l$, divisibility of $\alpha_+$ is equivalent to $Y\equiv -A-8B_0$ and divisibility of $\alpha_-$ to $Y\equiv -A+8B_0$. If $l\mid a$, these specify opposite primes. If $l\mid b$, they specify the same prime.

Let $\mathfrak a$ and $\mathfrak b$ be the products of the prime ideals selected by $\alpha_+$ above the divisors of $a$ and $b$, with the multiplicities in $a$ and $b$. Their norms are $a$ and $b$. Comparing valuations now gives

$$(\alpha_+)=(\mathfrak a\mathfrak b)^9,\qquad (\alpha_-)=(\overline{\mathfrak a}\mathfrak b)^9.$$

Write $I_+=\mathfrak a\mathfrak b$ and $I_-=\overline{\mathfrak a}\mathfrak b$. To show that their classes generate $C_9\times C_9$, test the four lines of order three in $C_9\times C_9$. They correspond up to inversion to $I_+^3,I_-^3,I_+^3I_-^3,I_+^3I_-^{-3}$. Representatives for the last two classes are $\mathfrak b^6$ and $\mathfrak a^6$ because $\mathfrak a\overline{\mathfrak a}=(a)$. Each of the four integral ideals has norm greater than one and at most $\max(a,b)^6$. Each uses at most one prime above any rational prime dividing its norm.

In this range $3969a^6<(a^9-b^9)(64b^9-a^9)$, so every tested norm is smaller than $|s|$. For example, the factors on the right are at least $10b^9$ and $25b^9$ because $4b\le3a$ and $2a\le3b$. Also $a^6\le12b^6$ and $b\ge2$. As $s$ is even and squarefree, every nonrational element of $\mathcal O_K=\mathbb Z[\sqrt{s}]$ has norm at least $|s|$. A rational integer generating a nonunit ideal would use both primes above some split prime. Thus none of the four ideals is principal. Every nonzero subgroup of $C_9\times C_9$ contains one of the four lines, which proves independence. The classification of finite abelian groups then gives the claimed quotient. [Size inequality and the four-line test](NineRankIdentities.lean)

## A reproducible witness

For $a=883,b=589$, the two ideals have norm $520{,}087$. The field discriminant is $-70366855580747882542391196335790659134277464663992$. PARI reduced the two form classes, verified that both ninth powers are principal, and found 81 distinct products of their powers. The script repeats the test for two more parameter pairs. The certificates need only binary quadratic form composition and a squarefreeness check. [Reproduce the three 81-class witnesses](check-nine-rank-fields.gp)

Each such field contributes at least 3,888 surjections onto $C_9\times C_9$. This follows by composing one quotient with each target automorphism. The count is $3^4(3^2-1)(3^2-3)=3{,}888$. A total growing at least as $X^{1/9}$ leaves the predicted linear asymptotic open.

## How to count all maps onto a target

I also proved the finite surjection formula in Lean. For a finite abelian group $H$, put $T_j=|H[p^j]|$, including $T_0=1$. If the target has cyclic factors of orders $p^{e_1},\ldots,p^{e_d}$ with $e_1\ge\cdots\ge e_d\ge1$, its marked surjection count is

$$\prod_{i=1}^d\max\big(0,T_{e_i}-p^{i-1}T_{e_i-1}\big).$$

After the first $i-1$ coordinates give a surjection, an extra cyclic coordinate must be onto on its kernel. Of the $T_{e_i}$ potential coordinates, the ones that fail have an order-$p$-or-trivial character factoring through the earlier target. There are $p^{i-1}$ such characters. Each lifts to exactly $T_{e_i-1}$ coordinates because the earlier rows have exponent at least $e_i$. This counts the choices for every successful prefix. Taking the source to be the target gives its automorphism count. [Character extension and fiber count](CyclicFactorExtension.lean) · [Product formula and automorphisms](OrderedQuotientCounts.lean) · [Classical count in partition notation, Fulman and Kaplan](https://arxiv.org/abs/1803.03722)

At $D=-134059$ PARI certified the class group $C_9\times C_9$. Here $T_1=9$, $T_2=81$, so the formula gives $(81-9)(81-27)=3{,}888$. All four cubic fields split at the represented primes for all eight nonidentity classes of order three. Through absolute discriminant $400{,}000$, four of 121,592 fields admitted this quotient and each had one kernel. The 15,552 maps give a sample mean of $15{,}552/121{,}592$. I independently compared the formula with subgroup enumeration for 1,405 pairs of small abelian groups at $p=2,3,5$. [Reproduce the kernel counts and the field census](check-ordered-quotients.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex.
