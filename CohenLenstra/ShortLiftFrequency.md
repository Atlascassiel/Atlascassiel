# How often a prime-power ideal class has a short higher root

I obtained an asymptotic frequency for a restricted part of the Cohen–Lenstra rank transition at **every odd prime and every depth**. At three, one example gives a fraction asymptotic to $X^{-1/4}/8$. The population consists of order-three ideal classes in a specified norm interval. The event is that such a class has an order-nine root with norm between $X^{1/8}$ and $2X^{1/8}$. At $X=33{,}554{,}432$, the exact count was 7,354 of 4,558,420 eligible classes. [Exact census](check-cusp-lift-counts.py) · [Recovering roots from a quadratic form](ShortIdealRoots.md)

## The population and the event

Fix an odd prime $p$, integers $1\le j<e$, and a real number $b>1$. The target has order $q=p^j$ and its root has order $k=p^e$. Put $m=k/q$. Choose a fixed exponent $1/k<\theta<1/(k-2)$, and define

$$
\lambda=\frac{m-1+(k-m)\theta}{k-1}.
$$

Take the fields $\mathbb Q(\sqrt{-d})$ with $X\le d\le2X$, where $d$ is positive, square-free and equal to two modulo four. The fundamental discriminant is $-4d$. In each field take every element $y$ of exact order $q$ in its ideal class group. Include the pair $(d,y)$ once when the norm $A$ of its reduced primitive ideal lies in

$$
X^\lambda\le A\le b^m X^{m\theta}.
$$

Write $P(X)$ for the fraction of these pairs for which some primitive integral ideal $I$ satisfies $[I]^m=y$ and $X^\theta\le N(I)\le b X^\theta$. Its class necessarily has exact order $k$. Then

$$
\boxed{\displaystyle P(X)\sim\frac{b-1}{b^m}\,X^{-(m-1)\theta}.}
$$

Both counts use elements of the actual class groups. A field with several eligible elements contributes each of them. For $p=3,e=2,\theta=1/8,b=2$, the target interval is $[X^{11/32},8X^{3/8}]$. This gives the example above. The remaining arithmetic question concerns all root norms and the dependence on the field's rank. [Marked-rank transition](MarkedRankLifts.md)

## Why every counted root reaches this population

Write $I=RS$, separating the ramified part of the primitive ideal from the split part. Let $\ell=N(R)$, $n=N(I)$. The primitive ideal in the $m$-th power is $RS^m$ of norm $A=n^m/\ell^{m-1}$. Since $m\theta<1/2$, this ideal has norm below $\sqrt d$ for sufficiently large $X$ and represents $y$ in reduced form. The separation inequality $N(I_1)^mN(I_2)^m\ge d$ for distinct primitive roots of the same class ensures that each such target has only one root in the stated interval. [Ideal factorization, uniqueness and reduced representatives](ShortIdealRoots.md)

The primitive part of $I^k$ is principal and has norm $n^k/\ell^{k-1}$. It is a proper ideal because $S$ is nontrivial. Otherwise the class of $I$ would have order dividing two. A primitive proper principal ideal must have a nonrational generator. In $\mathbb Z[\sqrt{-d}]$ such a generator has norm at least $d$. Consequently

$$
A^{k-1}\ \ge\ d^{m-1}n^{k-m}.
$$

This gives $A\ge X^\lambda$. The upper bound follows from $A\le n^m$. The assignment $I\mapsto(d,[I]^m)$ is therefore a bijection from the counted root ideals to the successful pairs. [Lean proof of the integer norm inequality](ShortIdealNorms.lean)

## Counting the roots and the eligible targets

Bob Hough proved that primitive ideals of exact odd order are equidistributed in specified regions high on the modular surface. For a norm $a$, the vertical coordinate of his ideal point is $\sqrt d/a$. In the congruence family used here, his theorem gives the same main-term constant for every order in its proved range. For $q=3$ the target norm exponents lie between $1/3$ and $1/2$. For $q>3$ they lie between $1/q$ and $1/(q-2)$. [Hough, Theorems 2.1, 2.2, 3.1 and 3.2](https://arxiv.org/pdf/1005.1458)

More precisely, let $L=X^\alpha$ with $\alpha$ in the applicable open range. For fixed $0<u<v$ and $X\le d\le2X$, the number of ideals of the chosen order with norm in $[uL,vL]$ is asymptotic to

$$
c\,(v-u)X^{1/2}L,\qquad c=\frac{12(\sqrt2-1)}{\pi^3}.
$$

To compute $c$, first use smooth weights for $d/X$ and the vertical coordinate divided by $T=\sqrt X/L$. Their limiting measure is $(2/\pi^2)\,dt$ times $(3/\pi)\,dz/z^2$ after integrating the horizontal coordinate across one full period. At fixed $t=d/X$, integrate $z$ from $\sqrt t/v$ to $\sqrt t/u$. This gives $(v-u)/\sqrt t$. Finally $\int_1^2 t^{-1/2}\,dt=2(\sqrt2-1)$. Continuous upper and lower approximations give the stated sharp endpoints because their boundaries have limiting measure zero.

For roots choose $\alpha=\theta$ and $[u,v]=[1,b]$. The numerator is asymptotic to $c(b-1)X^{1/2+\theta}$. For the denominator the upper scale is $L=X^{m\theta}$. The lower scale $X^\lambda$ satisfies

$$
\lambda-\frac1q=\frac{(q-1)(k\theta-1)}{q(k-1)}>0,\qquad
m\theta-\lambda=\frac{(m-1)(k\theta-1)}{k-1}>0 .
$$

Also $m/(k-2)<1/(q-2)$ and $2m<k-2$. Thus the whole interval of target norm exponents is strictly inside Hough's range for order $q$, and all the target ideals are reduced. For any fixed $\delta>0$ small enough, first count in $[\delta L,b^m L]$. The preceding formula gives $c(b^m-\delta)X^{1/2}L$. Divide $[X^\lambda,\delta L]$ into dyadic intervals of norm $M$ to $2M$. Hough's quantitative Theorem 3.1 at order three and Theorem 3.2 at larger odd orders give $O(X^{1/2}M)$ uniformly in these intervals. The exponents stay a fixed distance from the endpoints, so their error terms fit this bound. The dyadic geometric sum is $O(\delta X^{1/2}L)$. Let $\delta$ decrease to zero. This proves that the denominator is asymptotic to $cb^mX^{1/2+m\theta}$ and yields the claimed ratio. [Hough's quantitative estimates](https://arxiv.org/pdf/1005.1458)

## Following the same class through several powers

Keep the top order $k$ and its root interval fixed. Let $S_q$ be the population above at order $q$, and let $S_k$ be the top root ideals. These sets form a chain of injections. For $s\mid q\mid k$ with $s<q$, raise each class in $S_q$ to the power $t=q/s$. The norm of its primitive power is at most $(b^{k/q}X^{(k/q)\theta})^t$. This is the prescribed upper bound for $S_s$. For the lower bound write $\lambda_m^k(x)=(m-1+(k-m)x)/(k-1)$. Direct substitution gives

$$
\lambda_t^q\bigl(\lambda_m^k(\theta)\bigr)=\lambda_{mt}^k(\theta).
$$

Apply the primitive-power norm inequality a second time to obtain the required lower bound. At every stage the powered ideal is reduced and the same separation inequality gives injectivity. The primitive powers compose because the split part is raised to the product of the two exponents and the ramified part is retained once.

For $s<q<k$, put $m_s=k/s$ and $m_q=k/q$. The fraction of $S_s$ reached from $S_q$ is asymptotic to $b^{m_q-m_s}X^{-(m_s-m_q)\theta}$. Among that subset, the fraction also reached from $S_k$ is exactly $|S_k|/|S_q|$ at each sufficiently large cutoff. These are frequencies for marked ideal classes within the specified norm intervals. The field-by-field rank transition also depends on how many independent classes lift in the same field.

## Reproducing the counts

The Python checker uses the norm equation in Hough's Proposition 4.1. It enumerates the order-$k$ roots and the order-$q$ targets independently, matches each cube or higher power to its target using the ideal's exact middle coefficient, and checks uniqueness. It uses integer inequalities at every endpoint. For example, run the following command from this directory.

~~~text
python -B check-cusp-lift-counts.py 33554432 --width 2
~~~

At three, a second computation enumerated reduced forms directly for $b=5/4$. Its pairs of counts at $X=2048,5000,12000$ were $6/160$, $16/336$ and $0/698$. The last root interval contains only norm four. Since two ramifies in these fields, a primitive ideal cannot have norm four. [Norm-equation census](check-cusp-lift-counts.py) · [Independent form and class-group census](check-short-ideal-roots.gp)

The following runs used $\theta=1/(k-1)$. The last column divides the observed fraction by its asymptotic expression. The larger of the two order-nine samples at $b=2$ is farther from the asymptotic value. The evidence for the limit is Hough's theorem and the counting argument above.

| Root to target order | $X$ | $b$ | Qualifying classes / eligible classes | Observed / asymptotic |
| --- | ---: | ---: | ---: | ---: |
| 9 to 3 | 33,554,432 | 2 | 7,354 / 4,558,420 | 0.98228 |
| 9 to 3 | 134,217,728 | 2 | 8,834 / 15,391,500 | 0.49422 |
| 25 to 5 | 67,108,864 | 10/7 | 788 / 260,860 | 0.84541 |
| 27 to 9 | 536,870,912 | 25/18 | 2,164 / 60,798 | 1.15099 |
| 27 to 3 | 536,870,912 | 25/18 | 2,164 / 71,666,808 | 0.72483 |

The depth-three run checked containment of all 2,164 top-order images in the 60,798 intermediate images, then located all the intermediate images among the 71,666,808 bottom classes. The saved output also records the separate Lean axiom audit and the complete reduced-form comparison. [Verification output](ShortRootChecks.txt)

~~~text
python -B check-cusp-lift-counts.py 536870912 --depth 3 --width 25/18
~~~

I derived the target-size bounds, transfer and relative frequency as Syxtek (Atlascassiel), working with Codex. Hough proved the equidistribution estimates and the integer parameterization. The argument establishes a restricted lifting frequency on a specified family of ideal classes. The Cohen–Lenstra frequencies for full Sylow groups remain open.
