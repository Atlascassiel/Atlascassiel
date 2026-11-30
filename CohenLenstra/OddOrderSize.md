# How large are all the odd Sylow groups together?

I obtain a normal limit for the logarithm of the product of the orders of **all** odd Sylow subgroups in the conjecture's field sample. I also find an event whose probability tends to one in the fields and to zero in the independent Cohen–Lenstra model through $p\le\sqrt X$. Thus the total variation distance between these two joint distributions tends to its maximum, one. The separate limiting frequency for each fixed prime and group remains open. [Exact Left to Solve statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## The size law

Choose a negative fundamental discriminant $D$ uniformly from $-X\le D<0$. Let $h(D)$ be the order of its ideal class group $A_D$, and let $U(D)$ be the largest odd divisor of $h(D)$. Equivalently, $U(D)=\prod_{p\text{ odd}}|A_D[p^\infty]|$. Write $L=\log\log X$, $c=\log2$, and use natural logarithms. Then

$$
\frac{\log U(D)-\tfrac12\log X+cL}{c\sqrt L}
  \ \Longrightarrow\ \mathcal N(0,1).
$$

Here convergence means that the fraction below any fixed real threshold tends to the standard normal probability below it. The same limit holds after specifying whether each of a fixed finite list of rational primes splits, ramifies, or stays inert in the quadratic field, provided the specification has positive density. It also holds for $\log|A_D^2|$, where $A_D^2$ is the subgroup of squares.

For example, $D=-327=-3\cdot109$ has class number 12. Genus theory forces one factor of 2. A second factor of 2 comes from an element of order four. The odd order is 3 and the square subgroup has order 6. This difference is controlled across the whole sample.

**The class number.** Write $N(X)\sim3X/\pi^2$ for the number of fields. Counting reduced forms gives $\sum h(D)\ll X^{3/2}$. Markov's inequality bounds the probability that $h(D)>\sqrt X e^t$ by $O(e^{-t})$. Soundararajan's Theorem 1 bounds the number of imaginary quadratic fields of class number at most $H$ by $O(H^2)$ for $H\ge1$. Thus the probability that $h(D)\le\sqrt X e^{-t}$ is $O(e^{-2t})$ for $t\ge0$, and is zero when the threshold is below one. In particular, $\log h(D)-\tfrac12\log X$ is tight. Tightness means that one finite interval contains this quantity with probability arbitrarily close to one for all sufficiently large $X$. [Reduced-form estimate](ManyPrimeDiscrepancy.md) · [Soundararajan, Theorem 1 and earlier bounded-odd-part result in Corollary 3](https://arxiv.org/pdf/0707.0237)

**The factors of 2.** Let $\omega(D)$ count the distinct primes dividing $|D|$. Gauss's genus formula gives $\dim_{\mathbb F_2}A_D[2]=g=\omega(D)-1$. The additional exponent

$$
E(D)=v_2(h(D))-g=\log_2|2(A_D[2^\infty])|
$$

is tight. Here $2B$ denotes the image of doubling on an abelian group $B$. To verify tightness, let $r_j$ count the cyclic factors of the 2-primary subgroup of order at least $2^j$. Then $E=\sum_{j\ge2}r_j$. Fouvry and Klüners give tightness of $r_2$. Smith's Theorem 1.4 gives the limiting transitions, starting at $r_2$, as the nullity of a uniform square binary matrix of the preceding size. From any size at most $M$, the chance of immediately hitting zero is at least $\prod_{i=1}^M(1-2^{-i})>0$. For each fixed number of levels the histories with $r_2\le M$ form a finite set. Their limiting survival probability after $k$ more levels is at most $(1-\prod_{i=1}^M(1-2^{-i}))^k$. On absorption by that point, $E\le kM$. First choose $M$ to bound the initial tail, then $k$. Smith orders squarefree radicands $d$ through a bound. The bijection with fields has $d\le |D|\le4d$, and both samples have size comparable to their bound. This transfers tightness of $r_2$ to radicands, then tightness of $E$ back to discriminants. [Fouvry and Klüners](https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Computeralgebra/Publications-klueners/ranks.pdf) · [Alexander Smith, Definition and Theorem 1.4](https://arxiv.org/pdf/1702.02325)

**The normal fluctuation.** The standardized variable $(\omega(D)-L)/\sqrt L$ tends to the standard normal distribution. Here is a check for the exact negative-discriminant sample and the local restrictions above. Take any fixed moment degree $k\ge1$ and set $z=X^{1/(8k)}$. For a squarefree product $m$ of at most $2k$ odd primes through $z$, omitting any primes in the fixed restrictions, the probability that $m\mid D$ is

$$
\prod_{q\mid m}\frac{1}{q+1}+O_{k,C}(X^{-1/2}).
$$

The letter $C$ denotes the fixed local conditions. In each squarefree-radicand progression, write the variable as $mn$ with $(n,m)=1$. Expand the squarefree indicator on $n$ with the Möbius function and use inclusion-exclusion on the at most $2k$ primes of $m$. Each summand in the square-divisor sum has rounding error $O_{k,C}(1)$. Its main density gains the factor $(1-1/q)/(q(1-1/q^2))=1/(q+1)$ for each $q\mid m$. Fixed residue classes at the other primes only change the constant density. Primes prescribed to divide the radicand can be factored out first. This gives an absolute counting error $O_{k,C}(\sqrt X)$. [Squarefree counts without the fixed conditions](ManyPrimeDiscrepancy.md) · [Lemke Oliver and Thorne's ramified-prime moment method](https://arxiv.org/pdf/1408.1018)

It follows by expanding moments through degree $2k$ that the sum of the small-prime indicators has the same normalized moments in the limit as independent Bernoulli variables with means $1/(q+1)$. The combined counting error is $O_{k,C}(z^{2k}X^{-1/2}(1+L)^{2k})=o(1)$. The independent sum has mean and variance $L+O_{k,C}(1)$. Its centered moment expansion gives the Gaussian pairings, since singleton indices vanish and each repeated index contributes at most a constant times its variance. At most $8k$ distinct prime divisors of $|D|$ exceed $z$. The omitted fixed primes also contribute a bounded number. The bounded $2k$-th normalized moment therefore permits the same $k$-th moment after restoring them. The normal distribution is determined by its moments.

Combining these three inputs gives

$$
\log U-\tfrac12\log X+cL=-c(\omega(D)-L)+O_{\mathbb P}(1).
$$

The error stays tight even after conditioning on a fixed positive-density event, because dividing its tail probability by the event's probability preserves tightness. Reflection about zero preserves the standard normal. The square subgroup has order $h/2^g$, so its logarithm differs from $\log U$ by $cE$. This proves both asserted limits without an independence hypothesis on $h,\omega,E$.

## A joint distribution that can be ruled out

Now retain the complete Sylow groups at the odd primes through $y=\sqrt X$. Their orders determine the integer $M=\prod_{3\le p\le y}|A_D[p^\infty]|$. With probability tending to one,

$$
 \frac{\sqrt X}{(\log X)^{2c}}\le U(D)\le
 \frac{\sqrt X}{(\log X)^{c/2}}.
$$

This follows from the size law, because the two endpoints are progressively farther than one standard deviation from the center on the logarithmic scale. The upper endpoint is below $y$, so on this event $M=U(D)$. It follows in particular that all odd primes above $\sqrt X/(\log X)^{c-\epsilon}$ have trivial Sylow group simultaneously with probability tending to one, for every fixed $0<\epsilon<c$.

Give each odd prime through $y$ an independent random group with its predicted Cohen–Lenstra law. The model probability for $M$ to be in the same interval is $O(\log\log X/\log X)$. To see this, put $w_p=\prod_{j\ge1}(1-p^{-j})$. Hall's fixed-order identity gives probability $w_p p^{-k}/\prod_{j=1}^k(1-p^{-j})$ for order $p^k$. Thus an odd integer $n$ with all prime factors through $y$ has probability at most

$$
\frac{C}{\log y}\,\frac{1}{n}\prod_{p\mid n}(1-1/p)^{-1}
 =\frac{C}{\varphi(n)\log y}.
$$

Indeed $\prod_{3\le p\le y} w_p\ll1/\log y$ by Mertens, and the product of all inverse Euler factors with $j\ge2$ is bounded. Expanding $n/\varphi(n)=\sum_{d\mid n}\mu^2(d)/\varphi(d)$ gives $\sum_{n\le t}n/\varphi(n)\ll t$, since $\prod_p(1+1/(p(p-1)))$ converges. Partial summation then gives $\sum_{A\le n\le B}1/\varphi(n)\ll1+\log(B/A)$ for $1\le A\le B$. This proves the window estimate. A single event has probabilities tending to one and zero, so the total variation distance tends to one. Total variation is the largest difference between the two probabilities assigned to the same event. [Hall's mass formula, Lemma 4.1](https://people.kth.se/~kurlberg/eprints/mssngclssgrpsn.pdf)

### What happens at a smaller power of $X$

For any fixed $0<a<1/2$, put $y=X^a$ and $u=1/(2a)$. The actual visible product $M$ equals $U$, or satisfies $yM<U$, since any omitted prime exceeds $y$. In particular $\log M/\log y$ is either within $o_{\mathbb P}(1)$ of $u$, or at most $u-1+o_{\mathbb P}(1)$. The finite factorization dichotomy has a separate Lean proof. [Visible-order lemma](VisibleOrder.lean)

In the independent model, $\log M/\log y$ converges to a variable $W$ with the continuous Dickman density $e^{-\gamma}\rho$, where $\gamma$ is Euler's constant. To check the comparison, expand Hall's generating function for the order exponent as $\prod_{j\ge1}(1-p^{-j})/(1-tp^{-j})$. This identity follows by expanding $\prod_{j\ge1}(1-tp^{-j})^{-1}$ in powers of $t$. The functional equation $F(t)(1-t/p)=F(t/p)$ gives coefficients $p^{-k}/\prod_{j=1}^k(1-p^{-j})$. Thus the exponent has the law of a sum of independent geometric counts with respective means $1/(p^j-1)$. The terms for $j\ge2$ add bounded expected logarithmic size even when summed over all primes. Omitting 2 has the same property. The $j=1$ terms give Pinsky's independent-geometric prime model. His theorem uses the prime index $N$, and the prime number theorem gives $\log N/\log y\to1$. [Ross Pinsky's Dickman limit](https://arxiv.org/pdf/1606.02965)

For each $\delta>0$, consider the event $\log M/\log y>u-1+\delta$ and $|\log M/\log y-u|>\delta$. Its field probability tends to zero. Letting $\delta$ decrease to zero in the model gives

$$
\liminf_{X\to\infty} d_{\mathrm{TV}}\ \ge\ \Pr(W>u-1)>0.
$$

For $a=1/4$ the lower bound is $1-e^{-\gamma}$, about 0.43854, since $\rho=1$ on $[0,1]$. Thus a joint independent approximation with vanishing total variation requires $\log y=o(\log X)$. If this condition fails on a subsequence, projecting onto any smaller fixed-power cutoff available along that subsequence gives the same obstruction. Sufficiency for growing $y$, and the original fixed-prime predictions, remain open here.

## Exact checks in finite samples

At $X=1{,}600{,}000$, the window above contains integers 32 through 503. Of 486,328 fields, 289,883 have their visible product in the window. The independent-model probability is about 0.216961. PARI checked every class number in the sample and independently checked the full cyclic-factor decomposition of the class groups for all 12,160 discriminants through 40,000. An enumeration of primitive reduced forms reproduced all field counts and window counts at three cutoffs through 100,000. It also enclosed the model probabilities between rational numbers. This tests the finite formulas. The normal and total variation limits use the arguments above. [PARI census](check-odd-order-size.gp) · [Reduced forms and rational probability bounds](check-odd-order-size.py)

Syxtek (GitHub **Atlascassiel**), working with Codex. The proofs use Gauss's genus theorem, work by Fouvry and Klüners, Smith, Soundararajan, Lemke Oliver and Thorne, Hall's mass formula, and Pinsky's limit model.
