# Testing the class number and the group shape separately

I proved that a group of order $p^n$ is determined by its order and the numbers of its elements killed by $p^j$ for $1\le j\le\lfloor n/2\rfloor$. This depth is optimal among tests that use the same initial levels for every group of that order. I also gave an arithmetic test for the order. It uses the quadratic character of the field discriminant and additive characters of a fixed modulus. The missing estimate is the joint limiting frequency of these tests over the actual fields. [Finite group proof](HalfOrderProfile.lean) · [Equivalence with the exact conjecture](HalfOrderExact.lean) · [Exact R1.H1 equivalence](OrderCharacters.lean)

## Recovering the group shape

A group of order $p^n$ has cyclic factors of orders $p^{\lambda_i}$ with $\sum_i\lambda_i=n$. Write $b_j=\log_p|G[p^j]|=\sum_i\min(j,\lambda_i)$ and set $b_0=0$. Its successive differences count the factors of length at least $j$. Given $b_1,\ldots,b_J$ for $J\ge1$, the truncated lengths $\min(J,\lambda_i)$ are known. Exactly $b_J-b_{J-1}$ of them reach $J$. To recover the group, distribute the remaining $n-b_J$ units among these lengths, in decreasing order. There is a unique completion exactly when

$$n-b_J\le1\quad\text{or}\quad b_J-b_{J-1}\le1.$$

If both quantities are at least two, one can give all the remaining units to the first factor, or give one to the second. At $J=\lfloor n/2\rfloor$ at most one factor can extend beyond $J$. In fact for $j\ge J$ the continuation is $b_j=\min(n,b_J+j-J)$. The classification theorem for finite abelian groups then identifies the group. For $n=0,1$ the order alone determines it. For $n=2t$ the partitions $(t,t)$ and $(t+1,t-1)$ agree through level $t-1$. For $n=2t+1$ use $(t+1,t)$ and $(t+2,t-1)$, omitting a zero part. This proves sharpness for $t\ge1$. The target-specific test and the uniform bound held for all 4,508 partitions through $n=22$. [Partition checks](check-order-characters.py)

For a cyclic target of order $p^n$ with $n\ge2$, the class number and the **first** level suffice, regardless of $n$. Rank one means that exactly one cyclic factor is present. For example, among 30,392 negative fundamental discriminants through 100,000, the counts for cyclic 3-Sylow groups of orders $1,3,9,27,81,243$ were $18\,892,\ 7\,747,\ 2\,615,\ 780,\ 135,\ 9$. The remaining 214 groups were noncyclic. I checked these counts in two ways. One used PARI's quadratic groups. The other used the class number and the multiplicity of the discriminant in the independent cubic-field census. A nontrivial cyclic 3-Sylow has exactly one such cubic field by Hasse's correspondence. [Census](check-cyclic-order-readings.gp) · [Cubic correspondence and credits](CubicClassDescent.md)

## Computing the order test from the discriminant

For a negative fundamental discriminant $D$, let $\chi_D(a)=(D/a)$ be its quadratic Dirichlet character. Let $u_D$ be half the number of units of the field, equal to one except at $D=-3,-4$. Write

$$S(D)=u_D\sum_{1\le a<|D|/2}\chi_D(a),\qquad c_D=2-\chi_D(2).$$

Dirichlet's class number formula gives $S(D)=c_D h(D)$, with $h(D)$ the ordinary class number. Fix an odd prime $p$ and let $k\ge1$. Average all additive characters of exact order $p^k$ at the integer $h$. Their normalized Ramanujan sum is the real number

$$U_{p,k}(h)=\frac1{\varphi(p^k)}
  \sum_{\substack{a\bmod p^k\\p\nmid a}}\exp(2\pi i ah/p^k)
  =\frac{p\,\mathbf1_{p^k\mid h}-\mathbf1_{p^{k-1}\mid h}}{p-1}.$$

Subtract the sum over the multiples of $p$ from the full geometric sum to obtain the identity. It gives

$$U_{p,k}(h(D))=U_{p,k+v_p(c_D)}(S(D)).$$

The only shift is by one, when $p=3$ and $\chi_D(2)=-1$. For example $D=-59$ has $\chi_D(2)=-1$, $h=3$ and $S=9$. The test at modulus 9 on the class number gives $-1/2$. The test at modulus 27 on the quadratic sum gives the same answer. Direct half-character sums agreed with independent counts of reduced binary quadratic forms at all 12,160 negative fundamental discriminants through 40,000. [Dirichlet's formula, Theorem 16.1 and the half-interval sum](https://people.reed.edu/~jerry/361/lectures/iqclassno.pdf) · [Exact arithmetic and independent counts](check-order-characters.py)

## What a proof of the order law must explain

Put $q=1/p$, $\eta_n=\prod_{j=1}^n(1-q^j)$ and $\eta_\infty=\prod_{j\ge1}(1-q^j)$. The predicted probability of valuation $n$ is $m_n=\eta_\infty q^n/\eta_n$. Write $A_k=\sum_{n\ge k}m_n$. The predicted mean at modulus $p^k$ is $B_k=(pA_k-A_{k-1})/(p-1)$ for $k\ge1$. Set $B_0=1$. Then

$$ B_k=\frac{\eta_\infty}{1-q}\sum_{n\ge k}\frac{q^{2n}}{\eta_n}>0,\qquad
 B_k\sim \frac{q^{2k}}{(1-q)(1-q^2)}\quad(k\longrightarrow\infty).$$

Indeed $B_0-B_1=m_0/(1-q)$. For $k\ge1$ the difference $B_k-B_{k+1}=(p m_k-m_{k-1})/(p-1)$ equals $m_k q^k/(1-q)$. Summing to infinity proves the formula, since $A_k\to0$. The terms $m_nq^n/(1-q)$ are also the fixed-order masses of the **real** quadratic Cohen–Lenstra model. This is an identity between the two predicted measures. It needs no assertion about real class groups. [Hall's mass at fixed order, Lemma 4.1](https://people.kth.se/~kurlberg/eprints/mssngclssgrpsn.pdf) · [Cohen and Lenstra](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984e/art.pdf)

For each fixed $p$, convergence of these quadratic-character averages to $B_k$ for **all** $k\ge1$ is equivalent to the order law R1.H1 at $p$. Recover the valuation tails recursively from $A_0=1$ and $A_k=((p-1)B_k+A_{k-1})/p$. Subtract successive tails to obtain each point mass. The same identities hold for the empirical distribution at every nonempty cutoff. Lean checks both implications against the exact R1 hypothesis. [Lean proof](OrderCharacters.lean)

At $p=3$ the first four predicted averages are approximately $0.159810883,\ 0.019779364,\ 0.002275424,\ 0.000255738$. Through 40,000 the observed values were $59/1280,\ -97/12160,\ -469/24320,\ -179/24320$. In particular, the sign at the second modulus differs from the prediction at this cutoff. Proving a limiting bias even at the first modulus would determine the limiting proportion of class numbers divisible by three. The sign of a finite sample cannot settle that limit. [Model bounds and measured averages](check-order-characters.py)

For the entire conjecture, use the class-number valuation and the initial torsion readings in each **same** field. The group theorem proves equality of the resulting count with the original numerator at every cutoff. For example at order $p^6$ separate marginal measurements can conceal two different distributions, as the earlier example shows. The open problem is the joint arithmetic count. [Earlier obstruction](BoundedProfiles.md) · [Exact finite equality and limit equivalence](HalfOrderExact.lean)

Syxtek (GitHub **Atlascassiel**), working with Codex.
