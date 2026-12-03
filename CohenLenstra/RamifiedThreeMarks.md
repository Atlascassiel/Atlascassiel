# Recovering odd-order ideal classes from a bounded norm equation

For each negative fundamental discriminant $D<-3$ divisible by three, a bounded search recovers **every subgroup of order three** of the ideal class group of $\mathbf Q(\sqrt D)$. The search allows a coefficient $y$ in the earlier equation. It checks a factorization of an ideal to decide which integer solutions give classes. In all 4,982 eligible fields through $|D|=65,536$, the search recovered the 1,922 subgroups predicted by independently certified class groups. The original conjecture asks for a limiting frequency as the discriminant grows. [Original statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier coefficient-one count](SexticSectorClasses.md#how-often-this-search-finds-a-second-independent-class)

## The finite search at three

Put $d=|D|$. Write $\mathfrak t$ for the unique prime ideal above 3. It has norm 3 and $\mathfrak t^2=(3)$. Enumerate positive integers $A,y$ and nonnegative $B$ satisfying

$$9B^2+dy^2=12A^3,\qquad 3A^2\le d,\qquad 3y^4\le16d.$$

Keep $\beta=(3B+y\sqrt D)/2$ when it is an algebraic integer and $(\beta)/\mathfrak t$ is the cube of an integral ideal $J$. One can check the latter condition by factoring $(\beta)$, subtracting one at $\mathfrak t$, and checking that every exponent is nonnegative and divisible by three. Retain the nonidentity class of $I=\mathfrak tJ$ and count it together with its inverse. The result contains each subgroup of order three exactly once after removing duplicates.

To prove this, choose a nonidentity class $C$ with $C^3=1$. Represent $[\mathfrak t]C$ by a reduced primitive integral ideal $J$ of norm $A$. Its reduced quadratic form $[A,b,c]$ satisfies $|b|\le A\le c$, so $d=4Ac-b^2\ge3A^2$. The ideal $\mathfrak tJ^3$ is principal. Write it as $(\beta)$. Its norm is $3A^3$. Since $\beta$ lies in $\mathfrak t$, so does its trace, which is therefore divisible by three. Write $\beta=(3B+y\sqrt D)/2$. If $y=0$, conjugation fixes $(\beta)$, hence fixes $J^3$ and $J$. Then $[J]^2=1$, forcing $C^2=C^3=1$, a contradiction. Changing the sign of $\beta$ and conjugating as necessary gives $B\ge0$ and $y>0$ for the pair $C,C^{-1}$. The norm gives the displayed equation. Its inequalities imply $dy^2\le12A^3$ and $y^2\le4A$, hence $3y^4\le16d$. For the converse, $I^3=(3\beta)$, so each nonidentity class retained has order three. This argument also includes even fundamental discriminants. [Reduced forms and ideal classes, MIT 18.785](https://math.mit.edu/classes/18.785/2021fa/ProblemSet9.pdf#page=8) · [Lean checks of the power identity and the height inequality](LocalMomentLimits.lean)

## Exact checks and an example

| Bound on $d$ | Eligible fields | Fields with positive 3-rank | Fields with 3-rank at least two | Order-three subgroups | Largest minimum $y$ |
|---:|---:|---:|---:|---:|---:|
| 4,096 | 310 | 95 | 0 | 95 | 9 |
| 65,536 | 4,982 | 1,799 | 41 | 1,922 | 22 |

For each discriminant, the program certifies the full class group with PARI/GP. For each candidate it verifies $I^3=(3\beta)$ as equality of ideals and identifies the subgroup in class-group coordinates. It compares the distinct subgroup count with $(3^r-1)/2$, where $r$ is the certified 3-rank. In the search with $3A^2\le d$, setting $y=1$ detects 497 of the 1,799 positive-rank fields and two independent classes in 17 of the 41 higher-rank fields. Allowing the full range of $y$ recovers them all. [Runnable verifier and six pairs of witnesses](check-ramified-three-marks.gp) · [PARI/GP number field routines](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html)

The earlier search used the larger common bound $A\le\lfloor65536^{2/3}\rfloor$ and fixed $y=1$. It found a second independent class in 18 of the 24 higher-rank fields among its 555 represented fields. The six missing fields now have explicit pairs of witnesses. For example, at $D=-40299$ the triples $(A,B,y)=(59,519,1)$ and $(41,272,2)$ give $4A^3-3B^2=13433y^2$. Their order-three subgroups are distinct. One choice of reduced forms is $[85,-29,121]$ and $[85,-39,123]$. The verifier also checks the other five discriminants $-22395,-31983,-42591,-46587,-49128$. [Earlier census with its coefficient bound](SexticSectorClasses.md#how-often-this-search-finds-a-second-independent-class)

## Every odd prime power

The same argument works for any odd $m\ge3$, including $m=p^k$, and any negative fundamental $D<-3$. Choose a positive squarefree divisor $n$ of $|D|$ and let $\mathfrak t$ be the product of the ramified prime ideals above its prime factors. The choice $n=1$ gives the unit ideal. Then $\mathfrak t^2=(n)$ and its norm is $n$. For a nonidentity $C$ with $C^m=1$, choose a reduced integral $J$ in $[\mathfrak t]C$. The generator of $\mathfrak tJ^m$ has norm $nA^m$ and trace divisible by $n$. Each prime factor of $n$ is ramified, so conjugation fixes its prime ideal and the trace belongs to it. The intersection with the rational integers gives divisibility by the rational prime. The argument with conjugation above again gives $y\ne0$, because the order of $C$ is odd. Thus

$$n^2 B^2+|D|y^2=4nA^m,\qquad A\le\sqrt{|D|/3},\qquad |y|\le 2\sqrt{n}\,3^{-m/4}|D|^{(m-2)/4}.$$

Conversely, keep the integral $\beta=(nB+y\sqrt D)/2$ for which $(\beta)/\mathfrak t=J^m$ with $J$ integral. The recovered ideal satisfies $(\mathfrak tJ)^m=(n^{(m-1)/2}\beta)$. With bounded $A,y$ this gives every inverse pair of nonidentity classes killed by $m$. Counting each class separately recovers $|\mathrm{Cl}[p^k]|$. For a given field, the difference $\log_p|\mathrm{Cl}[p^k]|-\log_p|\mathrm{Cl}[p^{k-1}]|$ counts the cyclic factors whose order is at least $p^k$. This follows by writing the finite abelian $p$-group as a product of cyclic groups. The finite checks in the table cover $n=m=3$.

The open counting problem is to control the number of discriminants supporting each configuration of independent classes as $|D|$ tends to infinity. Multiple solutions of the norm equation can yield the same class. Even the number of distinct classes summed over all fields is only a first moment. The conjecture requires the frequency of each group. [Previously verified limit of first-moment information](LocalMomentLimits.md)

Syxtek, with Codex, on GitHub account Atlascassiel. The proof uses classical reduction of positive definite binary quadratic forms and ideal factorization. The computation uses PARI/GP.
