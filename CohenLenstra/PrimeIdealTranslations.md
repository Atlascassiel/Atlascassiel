# Detecting independent ideal classes after multiplication by small prime ideals

For the field-frequency question at three, the earlier height-16 test could miss at most 0.99472 percentage points of fields with two independent classes. I obtain **0.03475 percentage points** by also testing prime ideals over $2,3,5,7,11,13$. Both numbers are upper bounds on the limiting absolute error. In the finite interval $250000<|D|\le500000$, the height-three test missed 25 of the 830 fields with two independent classes. Adding prime ideals over 2 and 3 recovered 23 of the 25. The frequency of success inside this search, as the bound tends to infinity, is still open. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier height bound](CubicHessianDistribution.md#an-error-bound-for-the-field-frequency)

There is also a result for **every** group in the conjecture. For fixed $A>1$ and $Y=(\log X)^A$, outside $O_{A,\epsilon}(X^{1/A+\epsilon})$ fields, every ideal class of height above $Y$ can be moved to height between one and two using a **single split prime** from a list of $O(\log X)$ primes chosen for that field. A second version uses only primes at most $Y$ in squarefree products. The same exceptional-set bound works for every prime and group in the conjecture. At three the search preserves the first unknown two-generator average with a power-saving error.

## Which classes does a bounded search recover?

Let $D=-d<-4$ be fundamental. Write $a$ for the least norm of an integral ideal representing a class $C$. Choose its primitive reduced ideal $I$. Its height is $h=\sqrt d/(2a)$. A reduced form is a triple $[a,b,c]$ with $b^2-4ac=-d$ and $|b|\le a\le c$, with the usual sign convention on the boundary. The height bound $h\le T$ excludes small least norms.

Take a fixed finite set $S$ of primes with $p\le T$ and $T\ge1$. Allow up to $e_p\ge1$ copies of a prime ideal over a split prime $p$ and one copy at a ramified prime. For a split prime, allow either of its two prime ideals. Write $M$ for such a product, also allowing the unit ideal. In the search take each reduced $J$ with height at most $T$ and recover $[J\overline M]$. Multiplication by $\overline M$ reverses multiplication by $M$ in the class group because $M\overline M$ is principal. Remove duplicate recovered classes. To test $m$-torsion check that $(J\overline M)^m$ is principal. For the original Sylow group one can count the kernels at the necessary prime powers. [Prime-power criterion](RamifiedThreeMarks.md#every-odd-prime-power)

The criterion for recovering $C$ is exact. Put

$$L(D,a)=\prod_{p\in S,\;p\ {\rm split}}p^{e_p}
           \prod_{p\in S,\;p\mid D,\;p\nmid a}p.$$

Then the search recovers $C$ **if and only if** $h\le T L(D,a)$. This holds for every ideal class.

For necessity, multiply $I$ by a proposed $M$ and divide out its rational ideal factors. At a split prime the new norm grows by at most $p^{e_p}$. At a ramified prime already dividing $a$, the primitive $I$ has exactly one ramified factor. Introducing another produces $(p)$ and decreases the primitive norm by a factor $p$. At any other ramified prime of $S$ the norm can grow by $p$. The primitive norm is therefore at most $aL$. Reduction can only decrease the least norm. If $h>TL$, every proposed translated class has height greater than $T$.

For sufficiency, $h\le T$ allows $M=(1)$. Otherwise list the prime factors in $L$ with repetition. At a split prime dividing $a$, extend the prime ideal already in $I$ and avoid its conjugate. At other split primes choose either orientation and retain it for repeats. Include each permitted ramified factor once. Every prefix is primitive and increases the norm by its integer product $n$. If $T<h\le TL$, stop at the first prefix with $h/n\le T$. Its last prime is at most $T$, so $h/n>1$. Center the middle coefficient of this primitive ideal's form modulo $2an$. Because $d>4(an)^2$, the resulting form is reduced and its leading coefficient really is $an$. This prefix recovers $C$. [Reduced-form inequalities, MIT 18.785](https://math.mit.edu/classes/18.785/2021fa/ProblemSet9.pdf#page=8) · [Lean proof of the prefix inequality](PrimeIdealTranslations.lean)

For example $D=-31271$ has two independent order-three classes represented by $[20,13,393]$ and $[24,11,327]$. Both exceed height three. The prime 2 splits. Multiplying the first form by the class $[2,1,3909]$ gives $[40,-27,200]$. Multiplying the second by its inverse gives $[48,-37,170]$. Both new heights are below three. Reversing the two multiplications recovers the original distinct subgroups. The choice of prime ideal above two matters. [Exact class-group verifier](check-prime-ideal-translations.gp) · [Earlier independent pair](CubicPairDivisorCount.md#example-and-independent-checks)

## A limiting error for the field count at three

Count one mark for each inverse pair of nonidentity order-three classes. The mean number of marks per field tends to $1/2$. Over marks, $\Pr(h>t)=3/(\pi t)$ for $t\ge1$. Height is independent of fixed local congruence conditions. For a given prime $p$, the splitting probability is $p/[2(p+1)]$, the ramification probability is $1/(p+1)$ and the probability that $p$ divides both $D$ and $a$ is $1/(p+1)^2$. These probabilities include two, and the local outcomes at distinct primes are independent under the marked count. They follow from the cubic-form count with fixed local conditions and the common-ramified-prime calculation. [Bhargava and Varma](https://arxiv.org/abs/1401.5875) · [Height and common-prime law](CubicHessianDistribution.md) · [Full discriminant distribution under the character count](ThreeClassNumberMoments.md)

For $e_p=1$ the probability that a mark is missed therefore tends to

$$\frac{3}{\pi T}\prod_{p\in S}\left(\frac12+\frac{2}{(p+1)^2}\right).$$

Indeed the usable ramified probability is $p/(p+1)^2$. The local factor in $\mathbb E[1/L]$ is one minus $(1-1/p)$ times the sum of the split and usable ramified probabilities. For general $e_p$, subtract $(1-p^{-e_p})p/[2(p+1)]+(p-1)/(p+1)^2$ from one. The exact height criterion gives the formula even when the product of the allowed primes exceeds $T$.

A field of 3-rank at least $j\ge1$ has at least $(3^j-1)/2$ lines. If the search sees at most $(3^{j-1}-1)/2$, at least $3^{j-1}$ lines are missing. Dividing the mean missed lines per field by that number bounds the upper limiting fraction of missed fields. With $S$ all primes at most $T$ and one copy each this gives

$$\frac{3}{2\pi T\,3^{j-1}}\prod_{p\le T}\left(\frac12+\frac{2}{(p+1)^2}\right).$$

The product is at most a constant times $2^{-\pi(T)}$ because $\prod_p(1+4/(p+1)^2)$ converges. Each fixed $T$ uses finitely many tests independent of $d$. The number of tests increases with $T$. The same bounds hold for the cumulative discriminant ordering by summing dyadic windows. [Exact local-factor calculation](PrimeIdealTranslations.lean)

| Height $T$ | Previous rank-two upper error, percentage points | Upper error using prime ideals |
|---:|---:|---:|
| 3 | 5.305165 | 2.394693 |
| 5 | 3.183099 | 0.798231 |
| 16 | 0.994719 | 0.034745 |
| 31 | 0.513404 | 0.000582 |

## A squarefree correction for the complete group

Take natural logarithms. Fix $A>1$ and $0<\eta<1/2$. Let $Y=(\log X)^A$, and let $N$ count the odd primes in $(Y/2,Y]$. Outside $O_{A,\eta,\epsilon}(X^{1/A+\epsilon})$ negative fundamental discriminants in $X<d\le2X$, the fraction of these primes that split lies in $[1/2-\eta,1/2+\eta]$. In particular their product exceeds $\sqrt{2X}$ for all sufficiently large $X$ outside this exceptional set.

Here is a proof of the exceptional-set bound. Use $k=\lfloor\log X/\log Y\rfloor$ and all $H=\binom Nk$ squarefree products of $k$ different primes in this interval. They are at most $X$. The prime number theorem and the elementary binomial bounds give $N\asymp Y/\log Y$, $k=o(N)$ and $H=X^{1-1/A+o(1)}$. For a given $D$, put $s_p=(D/p)$. At most $\log(2X)/\log(Y/2)=O(k)$ of these signs vanish. A splitting proportion outside the asserted interval gives $|s|=|\sum_p s_p|\ge\eta N$ for large $X$. Reverse all signs if necessary to make $s>0$.

Write $n$ for the number of nonzero signs and $E_j$ for their $j$th elementary symmetric sum. Its generating polynomial is $(1+t)^{(n+s)/2}(1-t)^{(n-s)/2}$. Logarithmic differentiation gives

$$(j+1)E_{j+1}=sE_j-(n-j+1)E_{j-1},\qquad E_0=1,\quad E_1=s.$$

For large $X$, $4nk\le s^2$. Induction gives $E_j/E_{j-1}\ge s/(2j)$ for $1\le j\le k$. In fact the recurrence subtracts at most $2njE_j/s\le sE_j/2$. Thus the absolute sum of $(D/q)$ over the $H$ products is at least $(\eta/2)^kH=X^{-o(1)}H$. The reversed signs only multiply the sum by $(-1)^k$. [Induction inequality checked in Lean](PrimeIdealTranslations.lean)

Heath-Brown's quadratic large sieve bounds the sum of the squares of these character sums over the discriminants by $O_\epsilon(X^{1+\epsilon}H)$. To apply its odd-squarefree form, write $D=-c m$ with $c=1,4,8$ and $m$ odd squarefree. Split $m$ by its residue modulo four. Quadratic reciprocity transfers the fixed factor and sign to a coefficient of absolute value one at each product $q$. The remaining character is $(q/m)$. Sum the finitely many bounds from Theorem 1 with both variables at most $2X$. Dividing by the lower bound per exceptional field proves the claim. The product statement follows since a positive proportion of the $N$ primes split and $N\log(Y/2)\gg Y\gg\log X$. [Heath-Brown, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=2)

Now set $T=Y$. For a good field fix **one ordering** of the splitting primes in that interval. Each ideal class with height greater than $T$ has $h\le\sqrt d/2$ and admits a crossing prefix by the argument above. It suffices to enumerate the prefix norms at most $\sqrt{2X}/2$ and their prime-ideal orientations. The number of primes in such a prefix is $O_A(\log X/\log\log X)$, so there are $X^{o(1)}$ correction ideals per field. For a nonidentity class killed by a fixed odd $m\ge3$ the correction norm is even $O_m(X^{1/2-1/m})$. Indeed a generator of $I^m$ cannot be rational, since otherwise $I=\overline I$ and the odd-order class is trivial. Its norm $a^m$ is at least $d/4$, giving the sharper bound on $h$.

This proves that the corrected search agrees with **every exact Sylow-group indicator simultaneously** outside the stated exceptional fields. For $A=4$, its error in any one such frequency is $O_\epsilon(X^{-3/4+\epsilon})$. The forms examined satisfy $\sqrt d/(2Y)\le a\le\sqrt{d/3}$. The calculation must still track the correction ideals, their orientations and equality of the resulting classes.

The same conclusion applies to an unbounded count at three. Set the output to zero on the exceptional fields, for example by excluding all fields with fewer than $N/4$ split primes. For the moment counting ordered independent pairs, the error summed over the dyadic interval is $O_\epsilon(X^{1/4+2/3+\epsilon})$ with $A=4$. This uses the pointwise bound $|\mathrm{Cl}(D)[3]|\ll_\epsilon d^{1/3+\epsilon}$. More precisely one can include *all* fields with at least $N/4$ split primes, since these also have enough product. The remaining moment estimate is to count the independent pairs on the retained fields. Its predicted normalized limit is one. For ordered independent triples the same argument with $A=40$ gives error $O_\epsilon(X^{1/40+0.96+\epsilon})$, using the pointwise exponent below $0.32$ of Chan and Koymans. [Two-generator criterion](CubicPairDivisorCount.md) · [Classical pointwise bound, equation 1.2](https://arxiv.org/pdf/1409.3177#page=1) · [Chan and Koymans, Theorem 1.1](https://arxiv.org/abs/2505.00611)

## One prime in a narrow height interval

Fix any $\xi>0$. In the one-prime version, the new height can be taken in $[1,1+\xi]$. The list of $O_\xi(\log X)$ primes is chosen for the field before examining any of its ideal classes. The primes can be larger than $Y$. The number of exceptional fields is $O_{A,\xi,\epsilon}(X^{1/A+\epsilon})$.

Put $\lambda=\sqrt{1+\xi}$ and take the grid $z=Y,\lambda Y,\lambda^2Y,\ldots$ up to $\sqrt{2X}/2$. For each grid value, look for a split prime in $(z/\lambda,z]$. The prime number theorem gives $N_z\asymp_\xi z/\log z$ primes in each interval, uniformly for $z\ge Y$ as $X$ grows. Use the preceding character-sum argument with $k_z=\lceil\log X/\log z\rceil$, $Q_z=z^{k_z}$ and $H_z=\binom{N_z}{k_z}$. Here $X\le Q_z\le Xz$ and $k_z=o(N_z)$ uniformly. A field missing a split prime in the interval has all its nonzero signs equal. It has only $O_\xi(k_z)$ zero signs there since their primes divide its discriminant. Consequently at least $2^{-k_z}H_z$ of the products are coprime to $D$, for all sufficiently large $X$. All their characters have the same sign. The large sieve bounds the number of such fields by $O_\epsilon(X^\epsilon Q_z/H_z)$, absorbing $4^{k_z}=X^{o(1)}$ into the arbitrarily small exponent. Using $\binom Nk\ge(N/k)^k$ gives

$$Q_z/H_z \le (C_\xi k_z\log z)^{k_z}
 \le (C'_\xi\log X)^{\,\log X/\log Y+1}=X^{1/A+o(1)}.$$

The union over the $O_\xi(\log X)$ grid values preserves the exceptional bound. For every remaining field choose the first split prime in each interval. Given a class with $h\ge Y$, take the last grid value $z\le h$. Its chosen prime $p$ satisfies $p\le h$ and $h/p<\lambda^2$. Choose the prime ideal over $p$ that keeps the product with $I$ primitive. Its norm is $pa$. After centering the middle form coefficient, the height $h/p\ge1$ ensures reduction. Multiplication by the conjugate recovers the original class. Classes with $h<Y$ use the identity correction. Thus all classes are covered. For $m$-torsion the actual prime used satisfies $p\le h=O_m(X^{1/2-1/m})$ as above. [Lean check of the interval inequality](PrimeIdealTranslations.lean)

The power-saving error statements for the exact group indicators and the two- and three-generator counts carry over by discarding fields with a missing grid interval. A single chosen prime can serve several classes. Its two orientations are both available when identifying corrected classes. In $262144<d\le524288$, with $Y=\lfloor(\log262144)^2\rfloor=155$ and $\lambda=7/5$, 700 of 79,704 fields lacked a split prime in at least one of the three grid intervals. This is a sufficient coverage test. [Complete finite grid check](check-prime-ideal-amplifier.py)

## Finite checks and limits

Through $d=4096$ the verifier compared 41,436 cutoff decisions on inverse pairs, covering all 24,471 ideal classes in 1,244 certified class groups. It separately recovered 3,417 omitted representatives by powers of a split prime over two. With the one-prime grid starting at 12 and ratio $7/5$, 878 of 1,433 representatives of height at least 12 had a split prime in the selected interval. In all 878 cases its first split prime gave height between one and $49/25$, including 83 representatives of order greater than two. In $250000<d\le500000$ the Hessian count gave 32,928 order-three lines in 76,005 fields. Of 830 fields with two independent classes, the respective ordinary and corrected searches missed 163 and 66 at $T=2$, 25 and two at $T=3$, and zero and zero at $T=5$. Even at $T=5$ the corrected search still missed 193 fields with a single or larger positive rank. The stated limits concern the error and the recovery procedure. The arithmetic distribution of the recovered configurations, required to prove or disprove the conjecture, remains open. [Exact PARI/GP comparisons](check-prime-ideal-translations.gp)

The second verifier checked the character recurrence on 40,424 integer coefficients, the induction bound in 2,984 cases and actual Legendre signs including zero. In $262144<d\le524288$, only three of 79,704 fields had no split prime in $(77.5,155]$, and 38 had split-prime product below $\sqrt{524288}$. These are finite counts. [Integer verifier and local constants](check-prime-ideal-amplifier.py)

Syxtek, with Codex, on GitHub account Atlascassiel. The proofs use Gauss reduction, Bhargava and Varma's parametrization, the Davenport–Heilbronn mean, Heath-Brown's quadratic large sieve, and the cited pointwise torsion bounds. Lean verifies the four named supporting statements. The frequency and character-sum arguments are written proofs.
