# The distribution of small split primes among classes modulo cubes

I proved a mean-square equidistribution result inside the class groups of the actual imaginary quadratic fields. In a field of discriminant $D$, reduce the class of a prime ideal modulo cubes. As the prime cutoff grows, the empirical distribution of small split prime ideals approaches the uniform law on **all** these classes, in mean squared total variation over fields. I also computed a signed secondary term for every fixed product of distinct split prime ideals to represent a cube. This gives information at the fixed prime 3. The distribution of the number of classes modulo cubes remains open.

## A test at finitely many specified primes

Write $A=\mathrm{Cl}(\mathbf Q(\sqrt D))$, $B=A/A^3$, and $T=|B|=|A[3]|$. Let $D$ be uniform among the negative fundamental discriminants through $X$. Fix a nonempty set $S$ of distinct rational primes. Let $C_S$ mean that all of them split in the quadratic field. For each split prime choose one of its two prime ideals independently and uniformly. Let $P_D(S)$ be the probability that the product of those ideals has class in $A^3$. Set the test to zero when $C_S$ fails.

For every such fixed $S$ I obtain

$$
\mathbb E_X\!\left[\mathbf 1_{C_S}\big(T P_D(S)-1\big)\right]
=-\beta X^{-1/6}\prod_{q\in S} b_q+O_{S,\epsilon}(X^{-1/3+\epsilon}),
$$

where $\beta>0$ is the absolute value of the secondary coefficient in $\mathbb E_X(T-1)=1-\beta X^{-1/6}+O_\epsilon(X^{-1/3+\epsilon})$. For $t=q^{-1/3}$ the local factors are

$$
b_q=\frac{t(1+t)}{2\{(1+t)(1+t^2)+t^3(1+t)^2\}}>0.
$$

Thus the conditional mean of $T P_D(S)$ tends to one from below. The factor $\Pr_X(C_S)$ tends to the positive product $\prod_{q\in S}q/(2(q+1))$. The formula allows 2 and 3 in $S$. For two specified primes it also tests whether their independently chosen ideal classes agree modulo cubes, since reversing one choice replaces a class by its inverse. [Cubic counting theorem and local table](https://arxiv.org/pdf/2107.12819) · [Earlier split-prime power tests](SplitPrimeReadings.md)

For the proof, a character $\chi\colon B\to\mu_3$ takes values in the complex cube roots of unity. Fourier orthogonality expresses the weighted indicator $T\mathbf 1_{x=0}$ as $\sum_\chi\chi(x)$, using additive notation for $B$. The trivial character gives $\Pr_X(C_S)$. To each nontrivial pair $\chi,\bar\chi$, Hasse's correspondence attaches one cubic field $F$ of discriminant $D$. Define $z_q(F)$ to be $1$ at a totally split prime, $-1/2$ at an inert prime, and zero at every other prime. For a split quadratic prime, averaging $\chi$ over the two ideal choices gives precisely $z_q$. A nonsplit quadratic prime contributes zero. Independence of the ideal choices within a field then makes the remaining term exactly

$$
\frac{2}{N(X)}\sum_{\substack{F\text{ cubic}\\-X\le\mathrm{disc}(F)<0\\
                              \mathrm{disc}(F)\text{ fundamental}}}
\prod_{q\in S} z_q(F).
$$

Up to the common normalization, Bhargava, Taniguchi and Thorne give primary masses $q/(6(q+1))$ and $q/(3(q+1))$ in the totally split and inert rows. Their signed mean is zero. In the secondary table the corresponding numerators are $(1+t)^3/6$ and $(1+t^3)/3$. Taking the first minus half the second gives $t(1+t)/2$. Dividing by the sum of all nontotally ramified rows gives $b_q$. The local factors multiply. The secondary coefficient for the unrestricted negative fundamental cubic count is negative. The field denominator is $N(X)=3X/\pi^2+O(\sqrt X)$. These facts prove the stated expansion. [Hasse correspondence and cubic counting](https://arxiv.org/pdf/2107.12819)

## All classes in one field

Let $n=\pi(Y)$ and $s_D$ count the rational primes up to $Y$ that split in the quadratic field. Define a measure $\nu_D$ on $B$ by giving mass $1/(2n)$ to the class of each of the two prime ideals over every such prime. Its total mass is $m_D=s_D/n$. Write $u_B$ for the uniform probability on $B$ and define the nonnegative quantity

$$
V_D=T\sum_{x\in B}\big(\nu_D(x)-m_D/T\big)^2 .
$$

For $Y\ge2$ the cubic count yields

$$
\mathbb E_X V_D
=\frac{1}{4n^2}\sum_{q\le Y}\frac{q}{q+1}
 +O_\epsilon\!\left(X^{-1/6}+X^{-1/3+\epsilon}Y^{4/3}\right).
$$

In particular, for each fixed $0<\eta<1/7$ and every $Y=Y(X)\to\infty$ with $Y\le X^{1/7-\eta}$, the mean is asymptotic to $1/(4\pi(Y))$. The equality concerns the whole quotient $B$ at every discriminant, including fields where its rank is greater than one.

To verify it, expand $V_D$ by finite Fourier orthogonality. It equals $\sum_{\chi\ne1}|\widehat\nu_D(\chi)|^2$, where $\widehat\nu_D(\chi)=n^{-1}\sum_{q\le Y}z_q(F_\chi)$. For $q\ne r$ the primary mean of $z_qz_r$ vanishes by the local product formula. For $q=r$ the primary mean is $q/(6(q+1))+(1/4)q/(3(q+1))=q/(4(q+1))$. The total primary mass of nontrivial characters divided by $N(X)$ tends to one. The secondary coefficient for each pair is uniformly bounded because its normalized local factors are averages of numbers of absolute value at most one. Fixing two splitting types costs at most $(qr)^{2/3}$ in the uniform error of Theorem 1.3. Averaging the at most $n^2$ pairs with coefficient $n^{-2}$ gives the displayed error. When $Y\le X^{1/7-\eta}$, choose $\epsilon$ small enough that multiplying the error by $n$ still gives $o(1)$. [Finite character identity](PrimeClassCollision.lean) · [Bhargava, Taniguchi and Thorne, Theorem 1.3](https://arxiv.org/pdf/2107.12819)

For $s_D>0$ let $\mu_D=\nu_D/m_D$ be the probability law for a uniformly chosen oriented split prime ideal. If $s_D=0$, use the point mass at zero. In the same growing range,

$$
\mathbb E_X\,d_{\mathrm{TV}}(\mu_D,u_B)^2\ll_\eta \frac1{\pi(Y)}.
$$

Indeed on $s_D\ge n/5$, Cauchy–Schwarz gives $4m_D^2 d_{\mathrm{TV}}^2\le V_D$. The remaining fields have proportion $O(1/n+Y^2/X)$. To see this last bound, work first with all negative integers of absolute value at most $X$. For odd $q$ the split indicator has mean $(q-1)/(2q)\ge1/3$ in a complete residue system. Indicators at distinct primes are independent over complete residues by the Chinese remainder theorem. The count of a bounded function of residues modulo $qr$ differs from its complete-period mean by $O(qr/X)$ after normalization. The centered second moment of the average over the odd primes is therefore $O(1/n+Y^2/X)$. Chebyshev's inequality gives the claimed count and restricting to fundamental discriminants increases the upper bound by only a constant factor. The prime 2 changes the average by $O(1/n)$. Since total variation is at most one, this proves the estimate.

Consequently, on a set of fields of density tending to one, the same arithmetic sample approximates the uniform masses of **every subset** of $A/A^3$ simultaneously. For example, the true mass of the zero class is $1/T$. A threshold of $2/3$ for the observed fraction of cubes separates the trivial 3-Sylow group from every nontrivial 3-Sylow group, with misclassification probability $O_\eta(1/\pi(Y))$. The separation holds because $T=1$ or $T\ge3$. Determining the limiting frequency of positive classifications still requires new arithmetic. [Connection to the original group test](SplitPrimeReadings.md)

## Two computations of the same integers

I enumerated the complex cubic fields of negative fundamental discriminant and computed the traces $2z_q$. Independently, I computed the quadratic class groups and the coordinates of each split prime ideal modulo cubes. For every field, each of four cutoffs and four named pairs of primes, I checked the corresponding integer identities. At $X=40{,}000$ there were 12,160 fields, and 4,427 had class number divisible by three. Each of those 4,427 class groups passed a PARI certificate check. [Reproducible field-by-field comparison](check-three-prime-distribution.gp)

At $Y=97$, the integer sum $4n^2\sum_D V_D$ was 147,232. The mean total variation distance was 0.03418. For the two-prime tests $(2,3),(2,5),(3,7),(5,11)$ the integers $4\sum_{D\in C_S}(T P_D(S)-1)$ were $-278,-350,-396,-526$. The arithmetic proof gives the eventual signs. These integers check the signs and the two constructions in this finite sample.

Syxtek (GitHub **Atlascassiel**), working with Codex. The arithmetic input is the Hasse correspondence and the cubic-field counting theorem of Bhargava, Taniguchi and Thorne. Klagsbrun obtained the related mean sizes of quotients by specified prime ideals. [Klagsbrun's results](https://arxiv.org/abs/1701.02834)
