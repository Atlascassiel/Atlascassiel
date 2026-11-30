# A necessary deviation across odd primes for the trivial Sylow group

I prove a restriction on the **trivial group in the exact conjecture**. Write $F_p(X)$ for the fraction of imaginary quadratic fields through absolute fundamental discriminant $X$ whose $p$-Sylow subgroup is trivial. Its predicted limit is $w_p=\prod_{j\ge1}(1-p^{-j})$. For all sufficiently large $X$,

$$
\sum_{3\le p\le\sqrt X}(\log p)\big(F_p(X)-w_p\big)
\ \ge\ (\log 2)\log\log X-O(1).
$$

Every sum over $p$ here is over primes, and all logarithms are natural. In particular, at least $c(\log X)^{\log 2}/\log\log X$ odd primes have a **positive** deviation at that cutoff. At $X=1{,}600{,}000$, all 204 odd primes through $\sqrt X$ had a positive deviation. The proof guarantees the stated lower bound on their number. The count of 204 is a finite observation.

The reason is that the prime divisors of a class number share a fixed integer. Gauss's genus theory allocates a growing part of its logarithm to the prime 2. The Cohen–Lenstra trivial-group predictions summed over the odd primes through $\sqrt X$ already use $\tfrac12\log X+O(1)$. This proves a limit on how uniform the convergence can be as the prime varies. The original theorem holds the prime fixed before taking the limit. [Exact statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Cohen and Lenstra](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984e/art.pdf) · [Gauss's genus formula, §9](https://www.numdam.org/item/PMB_1989___1_A1_0.pdf)

## The bound at one discriminant

Let $D<0$ be fundamental, $h(D)$ its class number and $\omega(D)$ the number of distinct prime divisors of $|D|$. The 2-rank of the class group is $\omega(D)-1$, so $2^{\omega(D)-1}\mid h(D)$. For any finite set $S$ of odd primes the integer

$$2^{\omega(D)-1}\prod_{\substack{p\in S\\p\mid h(D)}}p$$

divides $h(D)$. Taking logs bounds the sum for the odd prime divisors by $\log h(D)-(\omega(D)-1)\log2$. A finite abelian group has a trivial $p$-Sylow subgroup precisely when $p$ does not divide its order. Substitution and averaging over $D$ therefore give the finite inequality

$$
\sum_{p\in S}\log p\,\big(F_p(X)-w_p\big)
\ \ge\ \sum_{p\in S}\log p\,(1-w_p)
  -\mathbb E_X[\log h(D)]+(\mathbb E_X[\omega(D)]-1)\log2 .
$$

Here $\mathbb E_X$ gives equal weight to every field in the original sample. Lean checks the finite log inequality and its specialization to the exact predicate $\texttt{HasQuadPSylowIso}$. Gauss's divisibility is the input to that specialization. [Finite inequality](PrimeSurplus.lean) · [Exact group predicate](PrimeSurplusExact.lean)

## Estimating the three terms

The elementary product bounds give $1/p\le1-w_p\le\sum_{j\ge1}p^{-j}=1/(p-1)$. The difference from $1/p$ contributes a bounded sum after weighting by $\log p$. Mertens' estimate $\sum_{p\le y}(\log p)/p=\log y+O(1)$ then gives $\sum_{3\le p\le\sqrt X}\log p(1-w_p)=\tfrac12\log X+O(1)$. [Mertens estimates](https://arxiv.org/abs/2007.10313)

The number of fields is $N(X)\sim 3X/\pi^2$. All their class numbers together count primitive reduced positive binary quadratic forms. For a reduced form $(a,b,c)$ one has $|b|\le a\le c$ and $4ac-b^2\le X$. Hence $a\le\sqrt{X/3}$, there are at most $2a+1$ choices for $b$, and $c\le X/(3a)$. Summing these upper bounds gives $\sum_{|D|\le X}h(D)\ll X^{3/2}$. Concavity of the logarithm gives $\mathbb E_X\log h(D)\le\log(\mathbb E_X h(D))\le\tfrac12\log X+O(1)$. [Reduced forms and class numbers](https://arxiv.org/pdf/1502.07953) · [Fundamental discriminant count](https://arxiv.org/pdf/2107.12819)

For completeness, fix an odd prime $q$. Among the fundamental discriminants counted here the number divisible by $q$ is $3X/(\pi^2(q+1))+O(\sqrt X)$, with an absolute error constant. To see the uniformity, first count odd squarefree positive integers $m\le Y$ in either odd residue class modulo 4. Inserting $\mu^2(m)=\sum_{j^2\mid m}\mu(j)$ gives $c_0Y+O(\sqrt Y)$, $c_0=2/\pi^2$, in each class. With the additional condition $q\nmid m$, the sum uses only odd $j$ coprime to $q$. Counting multiples of $q$ in the remaining progression costs at most a constant per $j$ in the rounding error. The main coefficient is multiplied by $(1-1/q)/(1-1/q^2)=q/(q+1)$. Requiring $q\mid m$ instead means writing $m=q n$, with $q\nmid n$. This multiplies the original coefficient by $1/(q+1)$, with the same uniform error bound. Multiplication by $q$ merely permutes the two odd residue classes.

The negative fundamental discriminants are $-m$ for squarefree $m\equiv3\bmod4$, $-4m$ for squarefree $m\equiv1\bmod4$, and $-8m$ for odd squarefree $m$. This gives the stated discriminant count. Sum the divisibility counts for $q\le X^{1/4}$ and divide by $N(X)=3X/\pi^2+O(\sqrt X)$. The total rounding error divided by $N(X)$ tends to zero. The prime reciprocal sum now gives $\mathbb E_X\omega(D)\ge\log\log X-O(1)$. These three estimates prove the displayed surplus.

## How many primes must contribute

Write $S_+(X)$ for the odd primes through $\sqrt X$ for which $F_p(X)>w_p$. At one prime its positive deviation is at most $1-w_p$. The preceding theorem therefore implies

$$\sum_{p\in S_+(X)}\frac{\log p}{p}\ \ge\ (\log2)\log\log X-O(1).$$

The weights $(\log p)/p$ decrease for $p\ge3$. If there are $m$ such primes, the sum is at most the sum for the first $m$ odd primes, which is $\log p_{m+1}+O(1)$ when $p_1=2$. Thus $p_{m+1}\gg(\log X)^{\log2}$. The prime number theorem gives the claimed lower bound on $m$. A uniform absolute error $O(X^{-1/2})$ for the trivial target and all odd $p\le\sqrt X$ would instead make the weighted surplus $O(1)$.

There is also a moving interval version. For fixed $\beta,\gamma\ge0$ with $\beta+\gamma<\log2$, restrict to $(\log X)^\gamma<p\le\sqrt X/(\log X)^\beta$ and $p\ge3$. Omitting primes below and above this interval can remove at most $(\beta+\gamma)\log\log X+O(1)$ of positive contribution, by the same prime sum. The restricted surplus still grows by at least $(\log2-\beta-\gamma)\log\log X-O(1)$. No fixed finite set of primes can account for this result.

## Finite checks

The first program independently enumerates reduced quadratic forms and tests the genus divisor at every fundamental discriminant through 100,000. The second uses PARI's quadratic class numbers through 1,600,000. Both bound the Euler product above and below by rational numbers before classifying an individual sign. For a product truncated after $k$ terms the lower bound multiplies the truncation by $1-1/(p^k(p-1))$. The decimals in the table summarize the weighted sums. [Reduced forms and rational signs](check-prime-surplus.py) · [Independent PARI census](check-prime-surplus.gp)

| $X$ | Fields | Positive signs / odd primes tested | Largest tested prime | Weighted surplus | Finite genus lower bound |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10,000 | 3,043 | 24 / 24 | 97 | 1.633681 | 1.021510 |
| 40,000 | 12,160 | 45 / 45 | 199 | 1.901659 | 1.147720 |
| 100,000 | 30,392 | 64 / 64 | 313 | 1.985058 | 1.153778 |
| 400,000 | 121,592 | 114 / 114 | 631 | 2.138466 | 1.204680 |
| 1,600,000 | 486,328 | 204 / 204 | 1,259 | 2.267764 | 1.254151 |

To disprove the actual statement by this route would require a fixed prime and a fixed group with the wrong limiting frequency or no limit. The estimates above allow every fixed-prime deviation to tend to zero.

Syxtek (GitHub **Atlascassiel**), working with Codex.
