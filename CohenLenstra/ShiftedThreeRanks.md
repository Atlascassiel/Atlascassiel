# Trivial 3-class groups at consecutive imaginary radicands

For every fixed integer $h\ge1$, there is a constant $c_h>0$ such that for at least $c_hX^{5/6}$ integers $1\le n\le X$, the imaginary fields $\mathbf Q(\sqrt{-n})$ and $\mathbf Q(\sqrt{-(n+h)})$ both have trivial 3-Sylow class group. Their products give at least $c'_hX^{5/6}$ **distinct real quadratic fields** $\mathbf Q(\sqrt{n(n+h)})$. Repeated radicands therefore do not account for the result. For $h=1$ and $X=10{,}000$, I counted 4,616 such integers and 4,574 distinct real fields. [Independent cubic-field and class-group checks](check-paired-trivial.gp)

The same method bounds the 3-rank in several fields at once. In particular, at least $cX^{5/6}$ starting positions give **eight consecutive imaginary radicands whose 3-Sylow groups are all cyclic**, allowing the trivial cyclic group. The finite count was 9,759 of the first 10,000 starting positions. The method uses the first 3-torsion mean and its secondary term. It leaves the frequencies of specific cyclic groups open. [Bhargava, Taniguchi and Thorne, Theorems 1.2 and 1.3](https://arxiv.org/pdf/2107.12819)

## The cubic count for all radicands

Let $m_\pm(n)$ count cubic fields with the fundamental discriminant of $\mathbf Q(\sqrt{\pm n})$. Set $m_+(n)=0$ when $n$ is a square. Hasse's correspondence gives $m=(3^r-1)/2$, where $r$ is the 3-rank of the quadratic class group. An abelian 3-group has rank below two exactly when it is cyclic.

First sum over positive squarefree radicands $d\le Y$. Odd fundamental discriminants in this sum have absolute value $d$. Even ones have absolute value $4d$. Thus the sum of $m_\pm(d)$ is exactly the fundamental cubic-field count unramified at two through $Y$, plus the corresponding count ramified at two through $4Y$. The positive radicand one contributes zero. The relative local leading weights are $2/3,1/3$, giving the combined factor $2/3+4/3=2$. For the secondary term let $t=2^{-1/3}$, $U=(1+t)(1+t^2)$, $R=t^3(1+t)^2$, and $L=(U+4^{5/6}R)/(U+R)$. These are the unramified and partially ramified weights at two after excluding total ramification everywhere. [Local weights and the absolute constant $b>0$](SimultaneousTrivialThree.md)

Every positive integer has a unique expression $n=d s^2$ with $d$ squarefree. Sum the preceding cubic-field estimates at $Y=X/s^2$ for $s\le\sqrt X$. The leading and secondary terms gain the factors $\zeta(2)$ and $\zeta(5/3)$ respectively. Extending either series to infinity costs $O(\sqrt X)$. The error sums to $O_\epsilon(X^{2/3+\epsilon})$ because $\sum_s s^{-4/3-2\epsilon}<\infty$. With $B=bL\zeta(5/3)>0$, this proves

$$
\begin{aligned}
\sum_{n\le X}m_-(n)&=\tfrac12 X-\sqrt3\,B X^{5/6}+O_\epsilon(X^{2/3+\epsilon}),\\
\sum_{n\le X}m_+(n)&=\tfrac16 X-B X^{5/6}+O_\epsilon(X^{2/3+\epsilon}).
\end{aligned}
$$

The unscaled leading coefficients for fundamental cubic fields are $3/(2\pi^2)$ and $1/(2\pi^2)$ respectively. The PARI check counts cubic companions for both signs in three ways. It enumerates quadratic class groups at every radicand, sums the multiplicities over squarefree kernels, and sums over the independently enumerated cubic fields.

## Several shifts and rank thresholds

For each of finitely many fixed nonnegative shifts $h_i$, fix a sign $\epsilon_i$ and a positive integer $k_i$. Write $A_i=1/2$ and $B_i=\sqrt3 B$ at a negative sign, and $A_i=1/6$ and $B_i=B$ at a positive sign. Put $u_i=(3^{k_i}-1)/2$. Let $Z(X)$ count the integers $n\le X$ for which every $\mathbf Q(\sqrt{\epsilon_i(n+h_i)})$ is quadratic and has 3-rank less than $k_i$. The indicator of a failed rank test is at most $m_{\epsilon_i}(n+h_i)/u_i$. A positive square radicand occurs at $O(\sqrt X)$ positions for a fixed shift. Summing the indicators and applying the preceding asymptotics at $X+h_i$ and $h_i$ gives

$$
Z(X)\ \ge\ \left(1-\sum_i A_i/u_i\right)X+
\left(\sum_i B_i/u_i\right)X^{5/6}-O_\epsilon(X^{2/3+\epsilon}).
$$

For fixed shifts and thresholds the implicit constant is fixed. Every summand in the second coefficient is positive. When the first coefficient vanishes, the bound is still a positive multiple of $X^{5/6}$. Taking $k_i=1$ gives two negative shifts, one negative and three positive shifts, or six positive shifts. Taking $k_i=k$ for $3^k-1$ negative shifts controls every 3-rank by $k-1$. The same subtraction applies directly on intervals since the indicator bound holds term by term. At equality, intervals $X<n\le X+H$ with $X^{5/6+\delta}\le H\le X$ contain $\gg H X^{-1/6}$ successes for fixed $0<\delta<1/6$. [Finite union bound and norm identity in Lean](PairedTrivialSylow.lean)

For a direct comparison using **the ordering in the original problem**, list its imaginary quadratic fields by increasing absolute fundamental discriminant and write $z_j=1$ if field $j$ has trivial 3-Sylow. Let $N$ be the number through $X$. Then $\sum_{j\le N} z_j\ge N-\sum_{0<-D\le X}m(D)\ge N/2+\sqrt3\,bX^{5/6}-O_\epsilon(X^{2/3+\epsilon})$. For every fixed index shift $h$, the number of both-trivial pairs $(j,j+h)$ minus the number of both-nontrivial pairs for $1\le j\le N-h$ is $2\sum_{j\le N}z_j-N+O(h)$. This follows by summing $z_j+z_{j+h}-1$. Thus $\gg X^{5/6}$ **adjacent fields in the discriminant ordering** have both groups trivial. Dividing the signed difference by $N$ gives a limit of $2w-1$ exactly when the original trivial-group frequency tends to $w$. The available lower bound does not determine that limit.

## Counting distinct products

For the two negative shifts $0,h$, write $n(n+h)=s w^2$ with $s$ positive and squarefree. Then

$$(2n+h)^2-s(2w)^2=h^2.$$

The case $s=1$ has only $O_h(1)$ positions by factoring the difference of two squares. For $s>1$ the algebraic integer $\alpha=2n+h+2w\sqrt s$ has norm $h^2$, is positive at both embeddings, and lies between $1$ and $4X+2h$. Its principal ideal is one of at most $\tau(h^2)$ ideals of that norm. Indeed each prime power $p^e$ in the norm gives at most $e+1$ choices of ideal factors. Here $\tau(m)$ counts positive divisors of $m$.

Within a fixed ideal any two such generators differ by a totally positive unit of norm one. A ratio $u>1$ of distinct generators has integer trace at least three. It also has $u-u^{-1}\ge\sqrt s$, since the coefficient of $\sqrt s$ in a nonrational quadratic integer has absolute value at least $1/2$. Hence each ideal gives $O_h(\log(2X))$ positions, and gives only $O_h(1)$ if $s>X^{1/2}$. The at most $X^{1/2}$ smaller squareclasses account for $O_h(X^{1/2}\log(2X))$ positions. The lower bound for the remaining positions therefore gives $\gg_h X^{5/6}$ distinct real product fields.

For each such real field $F$ take $L=\mathbf Q(\sqrt{-n},\sqrt{-(n+h)})$. Its entire 3-Sylow group is isomorphic to that of $F$, by the odd-primary direct product decomposition over the three quadratic subfields. Equivalently the relative class number $h(L)/h(F)$ is prime to three. The associated real fields have absolute discriminant $O_h(X^2)$. For $h=1$ the element above is the integral norm-one unit $2n+1+2\sqrt{n(n+1)}$. [Odd-primary decomposition in biquadratic fields](https://bibliotekanauki.pl/articles/1391635.pdf)

I used results of Hasse and of Bhargava, Taniguchi and Thorne. Muneeswaran, Krishnamoorthy and Bhakta study indivisibility at consecutive radicands, and Chattopadhyay and Saikia treat pairs of real quadratic fields. The assertions above concern the 3-rank or triviality of the entire 3-part. A cyclic group here can have order nine or higher. [Muneeswaran, Krishnamoorthy and Bhakta](https://arxiv.org/pdf/2411.08772) · [Chattopadhyay and Saikia](https://arxiv.org/abs/2012.01202)

Syxtek (GitHub **Atlascassiel**), working with Codex. The asymptotics and the multiplicity bound are written proofs. The finite identities and arithmetic checks are available separately. The full Cohen–Lenstra distribution remains open.
