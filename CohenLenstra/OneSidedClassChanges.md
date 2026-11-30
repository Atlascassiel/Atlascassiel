# Positive proportions with minimal class-number growth at fixed primes

Fix two distinct rational primes $q,r\equiv1\bmod9$. Among imaginary quadratic fields in which both primes split, **at least $1/18$ in lower limiting proportion** have minimal 3-class-number growth in both associated cyclotomic towers. For one fixed prime the lower proportion is **$1/2$**, and the first correction to that lower bound is positive. For each successful field, the full 3-Sylow group at every available tower layer is cyclic. Its order at degree $2\cdot3^s$ is $3^{v_3(h(K))+s}$.

For $q=19,r=37$, there were 2,821 such split fields through discriminant 40,000. Both towers had minimal growth in 1,047 of them. The finite witness bound alone guaranteed at least 515. The original quadratic Sylow distribution is still open. [Tower theorem and certified examples](TameClassTowers.md) · [Independent ray, factorial and cubic calculations](check-one-sided-ray.gp)

## A ray at one prime and splitting at the other

Write $q\mathcal O_K=P\bar P$ and let $B_q$ be the ray class group of modulus $P$ divided by the ray class of $\bar P$. Its characters allow ramification at $P$ and require trivial local character at $\bar P$. Conjugating both choices gives an isomorphic group. This construction uses one rational prime. Let $p$ be any odd prime dividing $q-1$, $e=v_p(q-1)$, $t=v_p(h(K))$, and $n$ the ordinary order of $[\bar P]$. For a generator $(\alpha)=\bar P^n$, put $u=\alpha\bmod P$. The ray group has $p$-part of order $p^{t+e}$. This follows from the ordinary ray exact sequence and the units $\{\pm1\}$ for $D<-4$. The ray order of $[\bar P]$ is $n$ times the order of $u$ in $\mathbf F_q^\times/\{\pm1\}$. Hence
\[
 v_p(|B_q|)=t-v_p(n)+\min\{e,v_p(\operatorname{ind}_g u)\}.
\]
For $1\le j\le e-v_p(D)$ this proves $p^j\mid|B_q|$ if and only if $p^j\mid\delta_q$. Here $\delta_q$ is the finite quadratic character derivative. The formula $\delta_q=-2(h/n)\operatorname{ind}_g u$ from the Jacobi sum proof holds to these precisions even when $p\nmid h$. In particular at $p=3$, $q\equiv1\bmod9$, the tower has minimal growth if and only if $B_q[3]$ is trivial. The same zero test can be computed from the factorial product without finding $h$. [Ideal and factorial formula](TameClassDerivatives.md) · [Prime distribution of the cubic factorial test](CubicTameSpin.md)

## Which cubic fields are witnesses

Write $T_q=|B_q[3]|$. For a fixed fundamental $D<-4$ with $q$ split, $(T_q-1)/2$ equals the sum of the following two counts of nonisomorphic cubic fields.

1. Fields of discriminant $D$ in which $q$ splits completely.
2. Fields of discriminant $Dq^2$ whose completion at $q$ is the cubic subfield of $\mathbf Q_q(\mu_q)$.

To see this, include a character of $B_q$ of order three in the characters of ray modulus $P\bar P$. Since two is invertible modulo three, write it as the product of a conjugation-invariant character and an anti-invariant character. The invariant part comes from a cubic character over $\mathbf Q$: its compositum over $\mathbf Q$ has group $C_3\times C_2$ when nontrivial. It cannot ramify anywhere except $q$, because quadratic base change cannot kill cubic ramification. The only nontrivial possibilities are the two inverse characters of the cyclic cubic subfield of $\mathbf Q(\mu_q)$.

If the original character is unramified at $P$, its invariant part is trivial, and splitting at $\bar P$ gives the first count by the Hasse correspondence. Otherwise the invariant and anti-invariant characters have nontrivial inertia at both places above $q$. For their product to be trivial at $\bar P$, their local characters there must be inverses on the **whole** local multiplicative group. Given an anti-invariant character, precisely one of the two invariant choices does this if the two local cyclic cubic fields are equal, and neither does it otherwise. At $P$ the product still has nontrivial inertia because the anti-invariant character is inverted by conjugation. Pairs of inverse anti-invariant characters give the cubic fields in the second count. Away from $q$ the extensions over $K$ are unramified. At $q\ne3$ the conductor exponent is one. This gives discriminant $Dq^2$. [Bhargava and Varma on quadratic orders and cubic fields](https://arxiv.org/pdf/1401.5875) · [Varma's ray class correspondence](https://arxiv.org/pdf/1609.02292) · [Klagsbrun on classes after inverting primes](https://arxiv.org/pdf/1701.02834)

## A signed correction for one fixed prime

Among $q$-split fields, $T_q$ has mean tending to two. Let $N_q(X)$ count these fields through $X$, and let $B_{\rm split}<0$ be the secondary coefficient of the **ordinary** nontrivial 3-torsion sum in that same family. Put $z=q^{-1/3}$. The secondary coefficient of $\sum(T_q-1)$ is
\[
 B_{\rm split}\,J(q),\qquad J(q)=\frac{1+4z+z^2}{3(1+z^2)}.
\]
In particular $0<J(q)<1$. The difference between the changed and ordinary torsion totals is eventually positive, with main terms canceling. Writing $N_{\min,q}(X)$ for the number with minimal tower growth, it follows that
\[
 N_{\min,q}(X)\ge \frac{N_q(X)}2
       -\frac{B_{\rm split}J(q)}2 X^{5/6}
       +O_{q,\epsilon}(X^{2/3+\epsilon}).
\]

For the calculation, ordinary split cubic types $(111),(3)$ have leading masses $1/6,1/3$ after removing a common normalization. The first witness type keeps $1/6$. The specified ramified local cubic algebra has leading mass $1/(3q^2)$, with cutoff $Xq^2$, so it contributes $1/3$. Thus the original leading mass is preserved. For secondary terms the corresponding ordinary masses are $A=(1+z)^3/6$ and $C=(1+z^3)/3$. One of the three totally ramified local fields gives exactly one third of the total secondary mass, by the paragraph after Table 1 of Bhargava, Taniguchi and Thorne. After rescaling the cutoff it contributes $z(1+z)/3$. The ratio $(A+z(1+z)/3)/(A+C)$ is $J(q)$. The strict upper bound follows from $2(1-z)^2>0$. Each unsuccessful field has at least one cubic witness. Subtracting the number of witnesses from $N_q$ gives the lower bound. [Bhargava, Taniguchi and Thorne, Theorem 1.3, Table 1 and single local completions](https://arxiv.org/pdf/2107.12819) · [Lean calculation of the multiplier](CubicTameFrequencies.lean)

There is a uniform version. If $q\equiv1\bmod9$ tends to infinity with $q\le X^{1/24-\delta}$ for fixed $0<\delta<1/24$, the changed total minus the ordinary total is asymptotic to $-B_0X^{5/6}/3$, where $B_0<0$ is the unrestricted imaginary-field secondary coefficient. Indeed $B_{\rm split}/B_0\to1/2$ and $J(q)\to1/3$. For one specified ramified algebra, equation (7) of the cited theorem gives error $O_\epsilon((Xq^2)^{2/3+\epsilon}q^{8/3})$, which is $o(X^{5/6})$ in the given range. The unramified terms have smaller local errors. This range does not supply a numerical cutoff for the sign.

## Why two towers have positive simultaneous density

Restrict to fields split at both $q$ and $r$. The mean witness count for either prime alone is $1/2$ by the same leading local masses, since specifying splitting in the other quadratic place preserves the leading torsion mean. The two witness lists have a measurable overlap. A cubic field can occur on both lists only at discriminant $D$, where it must split completely at both primes. Conversely every such field occurs in both lists. Under the two local split conditions the mean size of this overlap is $(1/2)(1/3)^2=1/18$ by the cubic-field product formula.

The number of fields that fail at least one test is at most the total number of **distinct** witnesses. By subtracting the shared cubic fields once, this is at most $(1/2+1/2-1/18+o(1))$ times the number of fields. Taking the complement proves the $1/18$ lower proportion. The conclusion uses a first moment of distinct cubic witnesses and makes no assumption about independence of the two tests. [Finite union inequality in Lean](CubicTameFrequencies.lean)

## Field-by-field checks

| $q$ | Discriminant cutoff | Split fields | Ordinary 3-torsion total | One-sided total | One-sided order prime to 3 |
|---:|---:|---:|---:|---:|---:|
| 7 | 40,000 | 5,319 | 9,419 | 9,595 | 3,286 |
| 19 | 40,000 | 5,778 | 10,252 | 10,496 | 3,560 |
| 37 | 20,000 | 2,961 | 5,197 | 5,349 | 1,821 |

The group and cubic counts agreed at all 371 individually checked discriminants across the three rows. For 341 eligible prime valuations I also checked the factorial test against the order of the ray quotient. The ray and cubic identities apply at 7 for every split field in its row. The derivative proof used here for $q=7$ covers the subfamily $3\nmid D$. To distinguish the local cubic completions, I used $\mathbf Q_q(\mu_q)$'s unique cubic subfield $\mathbf Q_q(\sqrt[3]{q})$ at these primes. In a totally ramified cubic completion with uniformizer $\pi$, $q$ is a cube precisely when the residue of $q/\pi^3$ is a cube. This follows by Hensel's lemma.

For the pair $(19,37)$ the two sums of cubic witnesses were 1,171 and 1,196, with 61 shared. Subtracting their union from 2,821 gave 515. The 1,047 observed simultaneous successes exceeded that bound. A separate enumeration checked the common cubic field count at all 103 tested discriminants. [Reproduce the counts](check-one-sided-ray.gp)

Syxtek (GitHub **Atlascassiel**), with Codex. The local cubic densities and their errors are due to Bhargava, Taniguchi and Thorne. I combined the one-sided ray condition, the specified ramified local algebra and the shared witnesses to get the fixed-prime tower bounds.
