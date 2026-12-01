# Smaller quotients determine every shape at a fixed order

To distinguish all abelian groups of order $p^k$ in a population, it suffices to know the average number of surjections onto groups of order at most $p^{k-1}$. This bound is sharp. If one stops at $p^{k-2}$, exactly one independent piece of information is missing. Applied to imaginary quadratic fields of fixed Sylow order, the result replaces the entire conditional group-shape prediction by a formula for the mean of each smaller quotient count. Those arithmetic limits remain open. [Exact parent statement](https://github.com/lefttosolve2/open-math-agents/blob/ed61455b42fa93a252f8b0c619238dcd4c17e0de/reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1.lean)

## What to count

Fix an odd prime $p$ and $k\ge2$. Take the imaginary quadratic fields up to the original discriminant cutoff whose class number is divisible by $p^k$ and indivisible by $p^{k+1}$. For each finite abelian group $B$ of order $p^b$ with $0\le b<k$, count surjective homomorphisms from the class group to $B$. Each unramified abelian extension with Galois group isomorphic to $B$ contributes $|\operatorname{Aut}B|$ maps. Average over the fields in the specified order. Write

$$m_j=\sum_{|A|=p^j}\frac1{|\operatorname{Aut}A|}
=\frac{p^{-j}}{\prod_{i=1}^j(1-p^{-i})},\qquad m_0=1,$$

where the sum takes one representative per abelian group type. The exact conditional prediction in the registry is equivalent to requiring these averages to tend to $m_{k-b}/m_k$ for all such $B$. This number depends only on the two orders. The tests are bounded at each fixed $k$. The trivial target handles an empty order slice under the registry's convention that a zero-denominator ratio is zero. [Hall's mass in Holmin, Jones, Kurlberg, McLeman and Petersen](https://arxiv.org/pdf/1510.04387) · [One-file Lean reduction](ProperQuotientReduction.lean)

For example, at order 27 it is enough to use the trivial target, $C_3$, and $C_9$. Write the three possible groups as $C_{27},C_9\times C_3,C_3^3$. Their numbers of maps onto $C_3$ are $2,8,26$. Their numbers onto $C_9$ are $6,18,0$. The population size and these two totals determine all three frequencies. Through discriminant 100,000 the population is 828, and the two totals are 1,944 and 5,544. Solving the three equations gives 780 cyclic groups, 48 groups $C_9\times C_3$, and zero elementary groups. The predicted means for the two nontrivial tests are $26/9$ and $208/27$. The observed means are $1944/828$ and $5544/828$. The finite counts alone do not give the limits.

## Exactly how much the smaller tests distinguish

Let $P(k)$ be the number of integer partitions of $k$. For $0\le t<k$, form one vector per target of order at most $p^t$. Its coordinates are its surjection counts from each of the $P(k)$ source types of order $p^k$. The exact rank over the rationals of these vectors is

$$\#\{\lambda\text{ a partition of }k:\ \lambda_1\ge k-t\},$$

where $\lambda_1$ is the largest part. In particular the rank is $P(k)$ at $t=k-1$ and $P(k)-1$ at $t=k-2$. For $t=k-2$, the constant vector is among the measurements. The one-dimensional space of undetected signed changes therefore has total mass zero. A sufficiently small rational perturbation of the uniform law in this direction gives two distinct positive distributions with all those measurements equal. At order $p^3$ the point mass at $C_{p^2}\times C_p$ and the mixture putting $p/(p+1)$ on $C_{p^3}$ and $1/(p+1)$ on $C_p^3$ already agree on both the trivial target and $C_p$.

Here is a proof. In degree $j$ take the rational vector space of all functions on abelian groups of order $p^j$ up to isomorphism. Multiply a degree-$a$ function $f$ and a degree-$b$ function $g$ by summing $f(H)g(A/H)$ over subgroups $H$ of each $A$ of order $p^{a+b}$ with $|H|=p^a$. This is Hall's multiplication. Associativity counts chains of subgroups. Duality exchanges subgroups and quotients and gives commutativity. Write $U_j$ for the constant-one function in degree $j$, $E_j$ for the indicator of $C_p^j$, and $[B]$ for the indicator of type $B$. Both $U_0$ and $E_0$ are the multiplicative unit. [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter II, §2](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=194)

The algebra is freely generated over the rationals by the $U_j$, one in each positive degree. To see this directly, the elementary products $E_{a_1}\cdots E_{a_l}$ for partitions $(a_1,\dots,a_l)$ form a basis. Count the elementary quotients from the top of a flag with these successive dimensions. If $A_j$ is the subgroup after $j$ quotients, then $p^jA\subseteq A_j$. Thus $\sum_{i\le j}a_i\le\log_p|A/p^j A|$. Equality for all $j$ forces $A_j=p^jA$, a unique flag. Ordering source types by dominance of their conjugate partitions gives a triangular matrix with diagonal one. Next, for any $j>0$,

$$\sum_{b=0}^j(-1)^b p^{\binom b2} U_{j-b}E_b=0.$$

On a group of rank $r$, the $b$-th product counts codimension-$b$ subspaces of $A/pA$. The sum is the Gaussian binomial product $\prod_{i=0}^{r-1}(1-p^i)=0$. The last coefficient is nonzero, so induction expresses every $E_j$ in the $U_i$. The $U_i$ therefore generate. In degree $k$ they have exactly $P(k)$ monomials, which equals the dimension. These monomials form a basis.

For $|B|=p^b$ the vector of surjection counts is $|\operatorname{Aut} B|\,U_{k-b}[B]$. As $B$ varies through that degree, the span is the entire degree-$b$ space multiplied by $U_{k-b}$. Taking all $0\le b\le t$ therefore gives precisely the monomials containing a factor $U_j$ with $j\ge k-t$. Counting these distinct basis vectors proves the rank formula.

## The model averages and the arithmetic gap

For a fixed kernel type $H$ and quotient $B$, consider abelian extensions with an identification of each endpoint. Their equivalence classes form $\operatorname{Ext}^1(B,H)$ and each has $|\operatorname{Hom}(B,H)|$ automorphisms fixing both endpoints. These two groups have the same order. For cyclic $B$ of order $n$ the quantities are $|H/nH|$ and $|H[n]|$, equal by counting the fibers of multiplication by $n$. Products cover arbitrary finite abelian $B$. Counting the extensions by their middle group $A$, and removing the $|\operatorname{Aut}H|$ choices of identification of the kernel, now gives

$$\sum_{|A|=p^k}\frac{\#\{A\twoheadrightarrow B:\ \ker\simeq H\}}{|\operatorname{Aut}A|}
=\frac1{|\operatorname{Aut}H|} \quad (|H|=p^{k-b}).$$

Summing over $H$ and dividing by $m_k$ gives the required $m_{k-b}/m_k$. Proper-quotient vectors span the full degree-$k$ space, so each precise group indicator is a finite rational linear combination of these counts. Averaging recovers the indicator's limiting weight $1/(m_k|\operatorname{Aut}G|)$. Conversely the conditional group law gives the displayed quotient means by a finite sum. Maps from a class group to a $p$-group factor through its $p$-part. This explains why the registered reduction can use the full class group in every measurement. [Finite abelian extension calculations](ExtensionCount.lean)

The official local checker accepted the Lean implication from two hypotheses to the **exact** registered R1.H2. One hypothesis asks for the arithmetic means, the other for finite interpolation with the correct model mass. The Hall argument above proves the second on paper. Lean checks the passage from those two inputs to the stated conditional frequencies. [Lean file](ProperQuotientReduction.lean) · [Exact finite tests](check-proper-quotients.py)

The tests independently use the surjection formula and Birkhoff's subgroup formula. For $p=2,3,5,7$ and $1\le k\le10$ they verified 220 matrix ranks and 1,136 fixed-order moments by rational arithmetic. At three they recovered the observed counts in each of the five nonempty positive order slices up to discriminant 100,000 after retaining only the proper quotient totals and the order. A separate PARI run certified every quadratic class group and reproduced all 30,392 input rows. Run the Python script in this directory. For the field check, pass a file of rows formatted as `D|h|exponents` to `--field-rows`. Here $h$ is the class number and the list contains the positive 3-valuations of the cyclic factors, in descending order. This PARI function reproduces those rows.

```gp
census(X) = {
  for(d=3,X,if(isfundamental(-d),
    my(K=bnfinit(quadpoly(-d),1), parts=vecsort(select(x->x>0,apply(x->valuation(x,3),Vec(K.cyc))),,4));
    if(!bnfcertify(K) || K.no!=qfbclassno(-d),error("quadratic certification at ",-d));
    print(-d,"|",K.no,"|",parts)
  ))
};
census(100000)
```

Syxtek (GitHub **Atlascassiel**), working with Codex. The group calculation uses the classical work of Hall, the extension-count principle of Cohen and Lenstra, and Birkhoff's subgroup counts. Proving the arithmetic means on the growing family is the remaining step on this route.
