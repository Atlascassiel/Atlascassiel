# Lifting a second cubic root to recover more 3-classes

I next [combined widths and bounded the errors simultaneously](RankWidths.md). The two samples include a field that loses its detection at an intermediate width and regains it later.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**The new test recovers a field missed by the earlier one and allows a smaller asymptotic search width.** I get an interval count with $O(X(\log\log X)^6)$ candidate lattices and error $O(X/\log\log X)$ in counting fields with trivial 3-Sylow group. The [previous width](RankWindow.md) gives a smaller error of $O(X/\log X)$ using $O(X(\log X)^6)$ candidates. These are counts of tests. They omit the cost of finding roots and reducing lattices.

The key is to allow a common divisor of the three vector coordinates. Dividing it out loses precision. A second cubic root supplies a linear congruence that restores exactly the needed lattice index. At $D=-19427$ and width 2 the previous count was zero. The new test finds 24 successes. It still misses eight rank-two fields in the four sample intervals. The [limit for the trivial group at 3](#what-remains) remains open.

[Test](#the-expanded-test) · [Why the lift works](#why-the-second-row-has-full-precision) · [Smaller width](#why-the-width-can-shrink) · [Number of tests](#counting-the-expanded-search) · [Examples](#examples-and-checks) · [Lean](RankLift.lean) · [Program](check-rank-lift.py) · [Report](RankLiftCheck.json)

This written argument awaits independent review. It uses the coordinates of Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17). It also uses [ideal reconstruction](UnitLines.md#why-the-ideal-tests-follow), [the missing ideal class](PairRank.md#a-stronger-bound-from-the-missing-class) and the [earlier counting estimates](RankWindow.md).

## The expanded test

Take negative fundamental discriminants $D=-d$, $X\le d<2X$. For an integer width $R\ge1$, start with the [same quadruples](RankWindow.md#the-integer-count)
$$
 Q=(v,a,b,c),\quad v>0,\quad abc\ne0,\quad \gcd(v,abc)=1,\quad
 \|Q\|_\infty\le V=3R^{3/2}X^{1/4}.
$$
Write $m=abc-v^3$, $M=|m|\ge2$ and $(q_1,q_2,q_3)=(a,b,c)$. Omit the smaller moduli. All four coordinates are units modulo $M$.

1. Choose any $g\ge1$ with $g^2\mid M$ and $\gcd(g,6)=1$. Put $H=M/g^2$. Take $h$ to be the largest divisor of $H$ supported on the primes of $g$ and $G=g^2h$. A residue modulo one has a single choice.
2. Choose a root $a l^3=b\bmod H$ and set $k=v/(al)\bmod H$. Choose a second root $b w^3=a\bmod g$. Lift it uniquely to $L\bmod G$ solving $bL^3=a$. Put $K=a/(vL)\bmod G$. Use least nonnegative representatives. The lift exists because every prime of $g$ is at least five and the derivative is a unit. For $g=1$ all the extra conditions are empty.
3. Skip unless $h\mid 1+Ll+Kk$. Use the lattice
$$
 \Lambda=\{(x,y,z)\in g\mathbb Z^3:
 y=lx,\ z=kx\bmod gH,\quad x+Ly+Kz=0\bmod G\}.
 \tag{1}
$$
Take the first vector $n=(x,y,z)$ of a basis reduced by the Lenstra–Lenstra–Lovász algorithm (LLL) with parameter $3/4$. Use a single basis per label $(Q,g,l,w)$. Retain only nonzero coordinates and require
$$
 \gcd(x,y,z)=g,\quad \|n\|_\infty\le3R^2\sqrt X,\qquad
 \|n\|_2^2>7MR.
$$
4. Apply the [integer formulas for $Y_i,D$](RankWindow.md#the-integer-count), including integrality, fundamentality, the window and $R\sqrt d/2\le Y_i<R\sqrt d$. Also require
$$
 \gcd(g,Y_1Y_2Y_3)=1,\qquad
 w=\frac{Y_1c}{vY_3}\pmod g.
 \tag{2}
$$
Add one to $N_D$ for this label. The two vector signs contribute once together. At $g=1$ this recovers the earlier search with the same basis choice.

For an explicit basis set
$$
 W=\frac{1+Ll+Kk}{h}\left(\frac Hh\right)^{-1}\bmod g,\quad
 A=-W/L\bmod g,\quad B=-K/L\bmod g .
$$
The rows are
$$
 (g,g(l+HA),gk),\qquad (0,M,0),\qquad (0,gHB,gH).
 \tag{3}
$$
Indeed after writing $(x,y,z)=g(t,lt+Hs,kt+Hr)$ the extra congruence becomes $Wt+Ls+Kr=0\bmod g$. This gives $s=At+Br\bmod g$. The determinant is $g^2MH=M^2$, independent of the content $g$.

## Why the second row has full precision

Start with a triple of primitive ideals $I_i$ of norms $Y_i$ in the interval, in nonidentity classes $C_i$ killed by three with product one. Use [the compatible generators](OneVector.md#how-the-count-records-ideal-classes)
$$
 I_i^3=(\alpha_i),\quad I_1 I_2 I_3=(\beta),\quad
 \alpha_1\alpha_2\alpha_3=\beta^3,\qquad
 v\alpha_i=q_i\beta+Y_i n_i .
$$
Here $q_i,v$ are respectively the coefficients of $\sqrt D/2$ in $\alpha_i,\beta$. Write $P=Y_1Y_2Y_3$. Assume the nonzero conditions on $m,v,n_i$, $M\ge2$, $\gcd(v,abc)=1$, $g=\gcd(n_1,n_2,n_3)$ and $\gcd(g,6P)=1$. The [forward identities](RankTwoReconstruction.md#from-a-plane-back-to-the-integers) give
$$
 q_i n_j n_k-v n_i^2=mY_i \quad (i,j,k\text{ cyclic}).
 \tag{4}
$$
Hence $g^2\mid M$. Divide (4) by $g^2$. Modulo every prime of $H$ the three coordinates of $n/g$ must all be units. If one vanishes then all vanish, contradicting primitivity. Thus they determine a unique line $(1,l,k)$ modulo $H$ as in step 2.

Use the complex linear map $\mathcal A(e)=\sum_i e_i L_i$ from [the separation proof](OneVector.md#why-one-vector-suffices). The subscripted $L_i$ are complex columns. The unsubscripted $L$ is the modular root. We have $\mathcal A(n)=0$ and
$$
 \frac{L_2}{L_1}=\frac{Y_1}{Y_3}\frac{\alpha_3}{\beta},\qquad
 \frac{L_3}{L_1}=\frac{Y_1}{Y_2}\frac{\overline{\alpha_2}}{\overline\beta}.
$$
All denominators here are units at primes dividing $g$. In the residue ring modulo $g$, $\alpha_i/\beta$ equals the scalar $r_i=q_i/v$. Thus $r_1r_2r_3=1$ and $Y_i^3=P r_i^2$ by norms. Put
$$
 \lambda=\frac{Y_1}{Y_3}r_3,\qquad \mu=\frac{Y_1}{Y_2}r_2\pmod g.
$$
It follows that $\lambda^2Y_2=\mu^2Y_3=Y_1$, $\lambda\mu=r_1$, $\lambda^3 r_2=r_1$ modulo $g$. For instance $Y_3^2=Y_1Y_2r_3^2$ gives the first square identity. Multiply $\lambda^2Y_2=Y_1$ by $\lambda r_2$ and use $Y_1^2=Y_2Y_3r_1^2$ to get the cubic. These identities give exactly $w=\lambda$ and $K=\mu\bmod g$.

Fix $p^s\parallel g$, $p^e\parallel M$, so $e\ge2s$. Since $\mathcal A(n)=0$ and all coordinates are divisible by $p^s$,
$$
 F=x+Ly+Kz=0\bmod p^{2s}.
$$
We need this modulo $p^e$. The lift gives $vLK=a$, $bL^2=vK$ and $cK^2=vL$ modulo $p^e$ by $abc=v^3$ there. Subtract two of (4) after scaling. The exact identity
$$
 v(x-Ly)F=-m(Y_1-L^2Y_2)+(a-vLK)zy+(vK-bL^2)zx
$$
shows that $p^{e+s}$ divides the left side. The same holds with $Ly$ and $Kz$ exchanged and the corresponding coefficients exchanged. At least one of $x-Ly,x-Kz$ has valuation exactly $s$. Otherwise after dividing by $p^s$ all three terms of $F$ are equal modulo $p$ and sum to zero. Since $p\ne3$ they are all zero, contradicting the definition of $g$. Cancel the difference of valuation $s$ to get $p^e\mid F$.

Doing this at each such prime gives $G\mid F$. Since $n/g$ generates the line modulo $H$, it also proves the compatibility test modulo $h$. We have proved $n\in\Lambda$. It is primitive **in this lattice** because $n/g$ is primitive in $\mathbb Z^3$ and $\Lambda\subseteq g\mathbb Z^3$.

## Why the lattice still separates different inputs

Put $J_1=I_2\overline I_3$ and $\mathcal I=L_1 J_1^{-1}$. By [the missing class calculation](PairRank.md#a-stronger-bound-from-the-missing-class), $\mathcal A(\mathbb Z^3)\subseteq\mathcal I$. Its containing lattice $\mathcal I$ has covolume $\sqrt d/2$ and minimum squared length $a(C_4)$, the least ideal norm of $C_4=C_2/C_3$. Indeed multiplying $J_1$ by an element of $\mathcal I/L_1$ gives every integral ideal in that class. I claim
$$
 \mathcal A(\Lambda)=M\mathcal I.
 \tag{5}
$$

Take $b\in\Lambda$. By the line condition there is an integer $j$ with $b=jn+(M/g)e$ for $e\in\mathbb Z^3$. Subtract the two linear congruences (1) for $b$ and $jn$. Since $G$ has all the prime powers of $M$ at the primes of $g$, cancellation gives
$$
 e_1+Le_2+Ke_3=0\bmod g .
$$
At these primes $J_1$ is a unit ideal and $L_2/L_1,L_3/L_1$ reduce to $L,K$ modulo $g$. Thus $\mathcal A(e)\in g\mathcal I$ locally at the primes of $g$. Elsewhere this follows from $\mathcal A(e)\in\mathcal I$. This proves inclusion in (5).

For equality extend $n$ to a basis $n,b_2,b_3$ of $\Lambda$. The signed minors of the real matrix of $\mathcal A$ are $-n_i\sqrt d/2$. The area spanned by $\mathcal A(b_2),\mathcal A(b_3)$ is therefore $|\det(n,b_2,b_3)|\sqrt d/2=M^2\sqrt d/2$. This equals the covolume on the right of (5).

Conversely any vector passing the test gives ideals with precisely these properties. Integrality of $Y_i,D$ gives the integral generators by [the trace identities](RankTwoReconstruction.md#reconstruct-the-generators). The [primitive cube root argument](UnitLines.md#why-the-ideal-tests-follow) uses only these generators, the fundamental discriminant and $\gcd(v,abc)=1$. It imposes no primitivity requirement on $n$. Equations (1) and (2) give the required labels, uniquely. For $\sqrt d>4R$ the recovered classes are nonidentity since $1<Y_i<d/4$.

Two consequences of (5) are useful.

* **No equal classes pass.** If all three classes coincide and the first basis vector is $n$, (5) gives $b\in\Lambda$ with $|\mathcal A(b)|=M$. Put $N=\|n\|_2^2$ and project orthogonally to $n^\perp$ by $\Pi$. The [singular value and LLL estimates](RankWindow.md#why-a-positive-score-forces-independence) give $N\|\Pi b\|_2^2\le12R^2 M^2$ and $\|\Pi b\|_2^2\ge N/4$. Hence $N^2\le48R^2M^2$, contradicting the strict length cut. The other possibility is independence of $C_1,C_2$.
* **A recovery guarantee.** Starting from a triple, the first LLL vector $b$ satisfies $\|b\|_2\le2\|n\|_2$. If it is not $\pm n$, it is nonparallel by primitivity. Then
$$
 M^2 a(C_4)\le|\mathcal A(b)|^2\le
 4\|n\|_2^2(Y_1Y_2+Y_2Y_3+Y_3Y_1).
 \tag{6}
$$
Thus a strict reverse inequality between the endpoints forces recovery. Unlike a test based on the line modulo $H$ alone, this estimate loses no factor of $g$.

## Why the width can shrink

Take natural logarithms, $X$ sufficiently large and
$$
 10^8\log\log X\le R\le X^{1/7}.
 \tag{7}
$$
The deliberately large constant is convenient for the estimates. The smaller asymptotic order of growth need not give a practical saving at a given $X$.

We need a bound for each ideal class on the number of distinct prime divisors of norms and cubic coefficients. Let $\omega(u)$ denote the number of distinct prime divisors of $|u|\ne0$. Call a nonidentity class killed by three exceptional if either of these conditions holds.

* Its least norm is below $H_0\sqrt d/R$ for a sufficiently large fixed $H_0$.
* Some primitive ideal in the class, with norm $Y$ in our interval and cube generator $(t+q\sqrt D)/2$, has $\omega(Y)+\omega(q)>\delta R$ with $\delta=10^{-7}$.

Write $K_D$ for the number of exceptional classes. Then
$$
 \sum_D K_D\ll X/R .
 \tag{8}
$$
For the first condition use the [short class count](RankWindow.md#the-classes-that-can-cause-errors). For the second, sum $2^{\omega(Y)+\omega(q)}$ over all the eligible ideals, choosing $q>0$. The same norm count works here because it used primitivity and the cube generator, both still available. In detail, put $Z=R\sqrt X$. Then $Y\asymp Z$, $q\ll Z^{3/2}/\sqrt X$ and $t^2+dq^2=4Y^3$. At fixed $Y,q$ there are at most $8\cdot2^{\omega(q)}$ allowed residues for $t\bmod q^2$. Each contributes $O(1+X/Z^{3/2})=O(X/Z^{3/2})$ integers since $R\le X^{1/7}$. Each $(Y,q,t)$ determines at most one ideal. We obtain
$$
 \sum_{D,I}2^{\omega(Y)+\omega(q)}
 \ll\frac X{Z^{3/2}}
  \left(\sum_{Y\ll Z}2^{\omega(Y)}\right)
  \left(\sum_{q\ll Z^{3/2}/\sqrt X}4^{\omega(q)}\right)
 \ll XR(\log X)^4 .
$$
Indeed $k^{\omega(n)}$ is bounded by the number of ordered factorizations into $k$ positive integers. The sum to $U$ is at most $U(1+\log U)^{k-1}$ by summing the first $k-1$ factors harmonically. Multiply the displayed bound by $2^{-\delta R}$. In (7), $R^2 2^{-\delta R}(\log X)^4$ stays bounded by monotonicity in $R$ and $10^8\delta\log 2>6$. This proves (8).

Now count signed witnesses for an ordered independent pair as in [the smaller search](RankWindow.md#counting-witnesses-from-one-triple-of-classes). First suppose none of $C_1,C_2,C_3,C_4$ is exceptional. At primes $p\le R$ impose the two old conditions, excluding both $p\mid\gcd(v,abc)$ and $p\mid\gcd(n_1,n_2,n_3)$. This is for a lower bound only. The [primitive ray estimates](RankWindow.md#primitive-rays-at-the-smaller-scale) and [finite prime exclusions](RankWindow.md#enforcing-the-two-gcd-conditions) are uniform here. They use a fixed cutoff, a sufficiently large $H_0$ and a loss $O(R^3/p^2)$ between that cutoff and $R$.

For $p>R$ one projective direction contains at most eight ideals in a class by separation of the angles, with count at most $1+2\pi R/p$. There are at most $8R$ ideals overall per class. We discard only the following triples.

* At least two ideals are nonunits at $p$. Pick a first index and an ideal. There are at most $\delta R$ primes dividing its norm. For a second index there are at most two nonunit directions. The third index is free. The union bound costs at most $6(8R)(\delta R)16(8R)$ triples.
* All are units and $p\mid v,q_i$ for some $i$. Pick $i$ and its ideal. There are at most $\delta R$ primes dividing this nonzero $q_i$. Fix one of the other ideals in a prescribed order. The scalar condition on $\beta$ forces the last direction. This costs at most $3(8R)(\delta R)(8R)8$ triples.

With exactly one nonunit neither old condition can fail by [the local analysis](PairRank.md#exact-local-exclusions). With three units, divisibility of all the $n_i$ is now **allowed**, since the norms are units. This last point removes the earlier need to list primes dividing an integer constructed from two ideals. After the four signs and division by two, the two losses above total at most $15360\delta R^3<0.002R^3$.

The remaining [angular cuts and recovery](RankWindow.md#ensuring-recovery-from-the-first-vector) apply by (6). In particular $R^{3/2}d^{-1/4}\le X^{-1/28}$, and the missing class still has least norm at least $H_0\sqrt d/R$. The original lower coefficient exceeds $0.343381$ before arbitrarily small losses from the fixed prime cutoff, angular exclusions and ray estimates. Choose these losses below $0.04$ combined. Even after the new $0.002$ allowance the lower bound is $0.3R^3$. The upper bounds, counting every representative regardless of exclusions, are unchanged.

Each recovered label accounts for exactly two opposite signed inputs. Each signed triple determines its label by (2) and (4). Thus the half-weighted counts per ordered pair satisfy the [same two-sided bounds](RankWindow.md#counting-witnesses-from-one-triple-of-classes), including the universal upper bound $1024R^3$ when any class is exceptional. By [charging errors to exceptional classes](RankWindow.md#charging-the-errors-to-short-classes) and (8), with $T_D=|\mathrm{Cl}(D)[3]|$ and $P_j=(3^j-1)(3^j-3)$,
$$
 W_D=\sum_{j\ge1}2\cdot3^j\mathbf1_{\{N_D>2R^3P_j\}},\qquad
 \boxed{\displaystyle\sum_D|W_D-\max(T_D-3,0)|\ll X/R.}
 \tag{9}
$$

## Counting the expanded search

I claim there are $O(V^4)=O(XR^6)$ labels before LLL. The local cost increases at prime squares. We must control those prime powers on average.

For $p\ne3$ dividing $M$ let $\rho_p$ count roots of $a l^3=b\bmod p$ and write $e=\nu_p(M)$. Root counts at higher powers are the same by simple lifting. Inversion gives the same count for the second cubic. At $s=\nu_p(g)=0$ there are $\rho_p$ labels. At each $1\le s\le e/2$ there are at most $3\rho_p$ by multiplying the two counts, even if the first modulus is one locally. Hence a majorant for the local cost is
$$
 \rho_p f(e),\qquad f(e)=1+3\lfloor e/2\rfloor.
$$
This also bounds the cost at 2. At 3 the second root is absent and the full cost is at most three by [the elementary unit calculation](RankWindow.md#how-many-roots-are-tested). We omit 3 throughout the sieve. Each local cost is at most $4^e$. The entire weight is $O_\epsilon(V^\epsilon)$ for any fixed $\epsilon>0$, since $M\le V^4$, $3 f(e)$ grows only linearly and for all sufficiently large primes $4^e\le p^{\epsilon e/4}$. The finitely many small primes each cost a constant times $p^{\epsilon e/4}$.

Set $y_0=V^{1/64}$. First discard the quadruples for which
$$
 \prod_{p\le y_0,\ p\mid M}p^{\nu_p(M)-1}>V^{1/8}.
$$
Then $\prod p^{\lfloor\nu_p(M)/2\rfloor}>V^{1/16}$ over the same primes. Multiply factors one at a time until reaching a divisor $d_0$ with $V^{1/16}<d_0\le V^{5/64}$ and $d_0^2\mid M$. Fix $v,a,b$. Since $ab$ is a unit at these primes there is just one possible residue of $c\bmod d_0^2$. Thus there are $O(V^4/d_0^2)$ such quadruples per $d_0$. Summing and using the pointwise weight bound with $\epsilon<1/16$ costs $o(V^4)$.

For the remaining quadruples use the [finite sieve](RankWindow.md#a-finite-sieve-bound) with the following changes. For a selected set of primes of product $s\le V^{1/4}$, prescribe divisibility by $t=\prod_{p\mid s}p^{e_p}\le V^{3/8}$, where $e_p\ge1$. Use weight $\prod_{p\mid s}\rho_p f(e_p)$. On complete periods the weighted mean, including $p\nmid v$, is
$$
 \prod_{p\mid s}\frac{f(e_p)}{p^{e_p-1}}\,g_0(p),\qquad
 g_0(p)=(p-1)^3/p^4 .
$$
Indeed each extra digit forces one digit of $c$. The avoidance factors for the other primes through $y\le y_0$ are unchanged. In the proof of the finite sieve, the error relative to this prescribed mean is $O(t y^8/V)$. This is still absorbed by the avoidance product, which is at least $1/\lfloor y\rfloor$, since $3/8+9/64<1$. We sum over possible **actual** exponents and use divisibility for each upper bound. Dropping their size restrictions in the resulting nonnegative sum replaces the selected factor by
$$
 g_1(p)=g_0(p)\sum_{e\ge1}\frac{f(e)}{p^{e-1}}
       =g_0(p)(1+O(1/p)).
$$

Now repeat the [split according to the product of distinct primes](RankWindow.md#large-multiplicities). If their product through $y_0$ is at most $V^{1/4}$, the larger primes have total exponent at most 256. The sum over all small prime sets costs at most a constant because $\prod_{p\le y_0}(1-g_0(p)+g_1(p))=O(1)$.

Otherwise take the product $s$ of distinct primes before first crossing $V^{1/4}$. Then $s>V^{15/64}$ and the selected powers have product at most $V^{3/8}$ by the first discard. With $y_j=V^{1/(64\cdot2^j)}$ take the crossing prime in $(y_{j+1},y_j]$. The remaining prime factors, now **with multiplicity**, number at most $512\cdot2^j$ since $M\le V^4$. Charge $4^{512\cdot2^j}$. Sieve through $y_{j+1}$. Use the factor $s^\theta V^{-15\theta/64}$ with $\theta=64/\log y_j$ on the **distinct** product $s$. As in the previous bound, the sum with $s^\theta$ stays bounded. Replacing each selected $g_0(p)$ by $g_1(p)$ adds only $O(e^{64}/p^2)$ per prime to the product factors since $p^\theta\le e^{64}$. The gain $V^{-15\theta/64}=\exp(-960\cdot2^j)$ still beats the loss, since $512\log 4<960$. Summing in $j$ proves the claim.

## What remains

Use (7) with $R=\lceil10^8\log\log X\rceil$ for sufficiently large $X$. Take the least $J\ge2$ with $3^J\ge R^4$. We need only $O(\log\log\log X)$ thresholds. Indeed [the bound on discarded levels](RankTail.md#the-limit-to-evaluate) uses just (9) and the total number of labels. With
$$
 S(X)=\sum_{1\le j<J}2\cdot3^j\#\{D:N_D>2R^3P_j\}
$$
the same [first moment](https://arxiv.org/pdf/2107.12819#page=1) yields
$$
 2\#\{D:T_D=1\}=\frac{3X}{\pi^2}+S(X)+O(X/\log\log X).
$$
For [the original question](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) with trivial target at 3, it remains to prove or disprove
$$
 \frac{S(X)}X\longrightarrow
 \frac3{\pi^2}\left(2\prod_{i\ge1}(1-3^{-i})-1\right).
$$
The first threshold already requires counting **distinct** discriminants. Neither sieving all labels nor counting all successes evaluates this sum.

The [large group argument](RankTail.md#fields-with-many-classes-killed-by-three) also applies with our enlarged $K_D$. Taking $R=\lfloor U^{1/4}\rfloor$ gives $\sum_{T_D\ge U} T_D\ll XU^{-1/4}$ for $U\ge(2\cdot10^8\log\log X)^4$. This uses no second moment assumption. A linear second moment bound would be stronger.

## Examples and checks

**One recovered field.** At $X=16384$, $R=2$ take
$$
 Q=(23,41,-28,21),\quad M=36275,\quad g=5,\quad H=1451,\quad l=698,\quad w=2.
$$
Then $G=25$, $(L,K)=(12,16)$. Rows (3) give
$$
 (5,32510,2400),\quad(0,36275,0),\quad(0,14510,7255).
$$
The first reduced vector is $(-530,65,-475)$, with squared length $510750>7MR=507850$. The norms are $(213,197,163)$ and $D=-19427$. A direct search starting with this $Q$ gives two labels and exactly one acceptance. Over all $Q$ this field has 24 successful labels, all new.

**A shared prime.** At $D=-3321607$, $R=3$, take $Q=(267,-110,-107,26)$, $M=18728143$, $g=7$, $H=382207$, $l=182027$, $w=3$. Here $G=343$ and $h=7$. For $n=(21077,-10787,15505)$, replacing the coefficients by their residues $(1,3,3)$ modulo 7 leaves remainder 245 modulo 343. The lifted row $(1,290,87)$ gives zero. The first reduced vector equals $n$. This example explains the precision requirement in (1).

**Finite census.** Reusing the [four intervals](RankWindow.md#examples-and-checks) below the asymptotic range, the program checks the newly allowed inputs at width 2. Of 9,312 signed inputs, 432 have a prime common to $g$ and $H$. All 48 inputs guaranteed by (6) were recovered. In total 1,484 were recovered, 380 passed the remaining cuts and the two signs paired to give 190 extra successes. Eight fields gained successes, one for the first time. The aggregate score rose from 258 to 264, compared with true excess 312. This is 44 detections among 52 rank-two fields out of 9,338 fields. The score can still miss a field.

Run `python -I -B check-rank-lift.py` beside the earlier programs. The [exact report](RankLiftCheck.json) also checks (1) against (3) on 979,923 residue triples for 17 small lattices. It includes trials with repeated prime factors and mixed moduli. The integral squared length on the basis and the recovery bounds are checked independently of the row test on actual ideal triples.

[Twelve Lean lemmas](RankLift.lean) check the modular identities, cancellation, determinant, change of coordinates, the residual divisibility for (5) and a cubic lifting step. They use Lean 4.33.1 with formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The ideal theory, analytic estimates and distribution problem are outside those formal checks. Solving this limit would still leave the other groups and odd primes open.