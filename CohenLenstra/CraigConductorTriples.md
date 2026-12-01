# Three small ideal classes of order three or five in the same field

For $p=3$ and $p=5$, I proved a lower bound for distinct imaginary quadratic fields containing three ideal classes in a single copy of $C_p\times C_p$. The three least norms are distinct and each is between fixed positive multiples of $|D|^{1/p}$. Each corresponding $p$th ideal power has a generator of conductor one. Write $T_p(X)$ for the number of such fields with $X<|D|\le2X$, using the fixed norm bounds in the sector below. Then

$$
 \lim_{X\to\infty}\frac{T_p(X)}{X^{1/p}}=+\infty \qquad (p=3,5).
$$

Thus the count eventually exceeds every fixed multiple of $X^{1/p}$. The proof gives no fixed improvement to the exponent. The full Cohen–Lenstra frequency for any prescribed Sylow group remains open. [Original statement](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier single sextic with two order-three classes](ConductorOnePairFamily.md)

Maurice Craig supplied the symmetric formula at three. I used it to characterize triples with rational generator product, control the overlaps between different parameter families and obtain the stated bounds with three conductor conditions. For the larger family specified only by rank at least two, Lee, Lee and Yoo proved a lower bound of order $X^{2/3}$ at three. Bartz, Levin and Thamminana proved a lower bound of order $X^{1/3}/(\log X)^2$ at five. [Craig, §2](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-01402-7.pdf) · [Lee, Lee and Yoo](https://doi.org/10.1142/S1793042123500306) · [Bartz, Levin and Thamminana](https://doi.org/10.1007/s11139-025-01184-6)

## The three classes and their relation

For positive odd $x,y,z$ define

$$
\begin{aligned}
 (a_1,a_2,a_3)&=(xy,xz,yz),\\
 (v_1,v_2,v_3)&=(x^p+y^p-z^p,\ x^p-y^p+z^p,\ -x^p+y^p+z^p),\\
 D&=v_i^2-4a_i^p\quad(i=1,2,3).
\end{aligned}
$$

The three expressions agree by expansion. Put $\alpha_i=(v_i+\sqrt D)/2$. Then $\alpha_1\alpha_2=-x^p\bar\alpha_3$, so $\alpha_1\alpha_2\alpha_3=-(xyz)^p$. Take $11/10\le z/y\le6/5$ and $13/10\le x/y\le4/3$. For both primes, $x^{p/2},y^{p/2},z^{p/2}$ are the sides of a nondegenerate triangle, with a uniform margin. Indeed $(4/3)^{p/2}<1+(11/10)^{p/2}$, and $x$ is the largest variable. Hence $-D$ is bounded above and below by positive constants times $y^{2p}$. The three functions $a_i/|D|^{1/p}$ are positive and continuous on this closed rectangle. Their common minimum and maximum give fixed bounds in the theorem.

Keep the squarefree $D$. It is $5\bmod8$ and fundamental. The coefficient of $(1+\sqrt D)/2$ in each $\alpha_i$ is one. No rational prime ideal $(\ell)$ divides it. Unique factorization of ideals and $N(\alpha_i)=a_i^p$ then give $(\alpha_i)=I_i^p$ with $N(I_i)=a_i$. In particular a ramified prime cannot occur, since its positive exponent would have to be at least $p$ and divisibility by its square is impossible. For sufficiently large $|D|$, $4a_i^2<|D|$. Centering the middle coefficient of the ideal form modulo $2a_i$ gives a reduced form of least norm $a_i>1$. All three classes therefore have exact order $p$. Their distinct least norms give three different inverse pairs.

Their classes add to zero, since $I_1 I_2 I_3$ is principal by the displayed product. Three different inverse pairs cannot fit in one cyclic group of order three or five, which has respectively one or two nonidentity inverse pairs. Their span thus has dimension two and any two of them are independent. At larger primes the same counting argument does not imply independence. [Checked polynomial identities](CraigConductorTriples.lean)

The parameterization also has a converse. Suppose three conductor-one generators $(v_i+\sqrt D)/2$ with positive norms $a_i^p$ have rational product, after choosing signs and conjugates. Its imaginary part gives $v_1v_2+v_2v_3+v_3v_1=-D$. Thus $(v_i+v_j)(v_i+v_k)=4a_i^p$. The three half-sums $(v_i+v_j)/2$ are integers. All their pairwise products are positive $p$th powers. Each prime valuation in the three half-sums is zero modulo $p$, because its three pairwise sums are zero and two is invertible modulo $p$. After simultaneous change of trace signs, the half-sums are therefore positive $p$th powers $x^p,y^p,z^p$. Solving for the traces and norms recovers the displayed construction. This characterization holds for every odd prime.

The converse also gives an upper bound for this precise subclass. If the three least norms are at most $C X^{1/p}$, the norm equations give $a_i\ge(X/4)^{1/p}$. Since $x^2=a_1a_2/a_3$ and likewise for $y,z$, all three parameters are $O_C(X^{1/(2p)})$. There are consequently $O_C(X^{3/(2p)})$ distinct fields from rational-product triples in this norm range. This upper bound counts fields with at least one such triple. It allows their class groups to contain further independent classes.

## Counting one slope

Fix coprime odd $m>n>0$ in the given range $11/10\le m/n\le6/5$ and put $y=nw,\ z=mw$. Set $S=m^p+n^p$ and $P=m^p-n^p$. The discriminant is the binary form

$$
 B_{m,n}(x,w)=x^{2p}-2Sx^pw^p+P^2w^{2p}.
$$

Its discriminant as a binary form is $(2p)^{2p}P^{2p-2}(S^2-P^2)^p$. This follows by taking the resultant of $B_{m,n}(x,1)$ with its derivative $2p x^{p-1}(x^p-S)$. The form is separable, and $B_{m,n}(1,0)=1$ rules out a fixed prime square. At three the degree is six. At five restrict the slopes to $m=M^2,n=N^2$, with $M,N$ odd and coprime. The degree-ten form then factors as

$$
 (x^5-(M^5+N^5)^2 w^5)(x^5-(M^5-N^5)^2 w^5).
$$

Every irreducible factor has degree at most five. In both cases the binary squarefree-value theorem applies. If $\rho_{m,n}(\ell^2)$ counts the zeros modulo $\ell^2$ in two variables, the number of accepted odd parameter pairs for each fixed slope is asymptotic to

$$
 c_{m,n} X^{1/p},\qquad
 c_{m,n}=\frac{A_p(m/n)}{4n}\prod_{\ell>2}
     \left(1-\frac{\rho_{m,n}(\ell^2)}{\ell^4}\right)>0 .
$$

Here $A_p(\theta)$ is the area in the $(x,y)$-plane with $1<-D(x,y,\theta y)\le2$ and $13/10\le x/y\le4/3$, $y>0$. It has a uniform positive lower bound on the selected compact $\theta$ interval. Changing $y=nw$ supplies $1/n$. Odd $x,w$ supply $1/4$ and exclude the square at two. To localize the squarefree theorem, impose primes up to $L$ by lattice counting in this sector. The remaining loss is bounded by the difference between the finite-sieve count and the full squarefree count in a surrounding box. For fixed slope its upper density tends to zero as $L$ grows. [Xiao, Theorem 1.1, including the Greaves and Helfgott squarefree estimates](https://arxiv.org/html/1505.05587)

## Why slopes count different fields

For an even-degree binary form $B=\sum_{j=0}^{2p} b_j U^{2p-j}V^j$, define

$$
 I_2(B)=\sum_{j=0}^{2p}\frac{(-1)^j b_j b_{2p-j}}{\binom{2p}{j}} .
$$

Under a linear change by $L$, this expression scales by $(\det L)^{2p}$. To verify it, apply $(\partial_{U_1}\partial_{V_2}-\partial_{V_1}\partial_{U_2})^{2p}$ to $B(U_1,V_1)B(U_2,V_2)$ and divide by $((2p)!)^2$. Each alternating derivative contributes one determinant. The binary discriminant scales by $(\det L)^{2p(2p-1)}$. Consequently $I_2^{2p-1}/\operatorname{disc}(B)$ is unchanged by linear equivalence and by multiplication of the form by a nonzero scalar.

For our form, set $u=S^2/P^2>1$ and $h=\binom{2p}{p}/2$. The invariant is a positive constant depending only on $p$ times $(h-u)^{2p-1}/(u-1)^p$. This function is strictly decreasing for $u>1$. Its derivative has the sign of $-((p-1)u+ph-(2p-1))(h-u)^{2p-2}$. Meanwhile $u=((\theta^p+1)/(\theta^p-1))^2$ strictly decreases for $\theta=m/n>1$. Different slopes therefore give inequivalent forms, even over the algebraic closure.

For two slopes consider the projective surface $B_{m,n}(x,w)=B_{m',n'}(x',w')$ of degree $d=2p$. It is smooth because both binary forms are separable. A line on which the common value is nonzero is the graph of a linear equivalence. Indeed, if one projection to a coordinate pair has rank two, the other must have rank two since a separable form cannot be a pure $d$th power. If both have rank one, their linear parameters must be independent to give a line, forcing both represented values to be zero. There are thus no such lines for distinct slopes. For an identical slope there are at most $d\,d!$ possible equivalences, since a projective automorphism permutes the $d$ roots faithfully and has at most $d$ scalar lifts.

Squarefree values force each parameter vector to be primitive. All coordinates have size $O(X^{1/d})$. The bound away from lines on the surface is $O_\epsilon(H^{3/\sqrt d+\epsilon}+H^{1+\epsilon})$ at projective height $H$. For each fixed finite list of slopes, the total number of parameter pairs with equal values away from lines is therefore $o(X^{1/p})$. A primitive positive parameter vector contributes at most $d\,d!$ matches on the lines, all on its own slope. Removing the off-line collisions and dividing by $d\,d!$ gives

$$
 \liminf_{X\to\infty}\frac{T_p(X)}{X^{1/p}}
 \ \ge\ \frac{1}{d\,d!}\sum_{\text{slopes in the list}}c_{m,n}.
$$

The sum ranges over a fixed list before taking the limit. The estimate uses no squarefree theorem uniform over growing coefficients. [Stewart and Xiao, equation (2.5), following Salberger](https://arxiv.org/html/1605.03427)

## Why the constants have divergent sum

Write $R=2p\,mnP$. At primes $\ell\nmid R$, smooth lifting of at most $d$ projective roots and the residue vector $(0,0)\bmod\ell$ give $\rho(\ell^2)/\ell^4\le(d+1)/\ell^2$. At primes dividing $R$, reduction modulo $\ell$ gives the upper bound $(d+1)/\ell$, since the form is monic in $x$. At each bounded odd prime the allowed fraction is at least $\ell^{-4}$ by $(1,0)$. Thus, with constants depending only on $p$, the whole product is bounded below by $c_p/(\log\log(100R))^{K_p}$ for some fixed $K_p>0$. Indeed, split the sum of $1/\ell$ over prime factors of $R$ at $\log(3R)$. Mertens' estimate bounds the first sum by $\log\log\log(3R)+O(1)$ for large $R$. The second is $O(1)$ because $R$ has $O(\log R)$ prime factors.

Use square slopes $m=M^2,n=N^2$ for **both** primes. For each large odd $N$ the interval $\sqrt{11/10}\,N\le M\le\sqrt{6/5}\,N$ contains $\gg N/\log\log(100N)$ odd integers coprime to $N$. Inclusion–exclusion gives an error $O(2^{\omega(2N)})$ around the interval length times $\varphi(2N)/(2N)$, and the usual lower bound for Euler's totient gives the assertion. All these slopes are distinct in lowest terms. Since $R$ is at most a fixed power of $N$, their total contribution for this $N$ is

$$
 \gg_p \frac{1}{N(\log\log(100N))^{K_p+1}} .
$$

The sum over odd $N$ diverges. Choosing a sufficiently large finite list gives any prescribed lower multiple of $X^{1/p}$. This proves the stated limit. It leaves open an explicit rate of divergence, a larger fixed exponent, and the contribution from the much larger least norms in the full frequency problem.

## Exact checks

At $p=3$, $(x,y,z)=(15,11,13)$ gives $D=-11{,}673{,}419$, least norms $165,195,143$ and traces $2509,4241,153$. A complete enumeration of reduced forms gives class number $1341=9\cdot149$. Independence therefore proves that the **entire 3-Sylow group** of this field is $C_3\times C_3$.

At $p=5$, $(x,y,z)=(581,441,529)$ gives least norms $256221,307349,233289$. PARI verified every one of the 25 distinct products of the first two classes. Across the checked boxes it found 1,125 distinct fields in 22 cubic slopes and 229 distinct fields in 10 quintic slopes. The cubic check included a slightly wider interval $x/y\le7/5$, where the triangle inequality still holds at three. It also checked 18 full class groups. The quintic check certifies the subgroup of order 25 in every case. Five polynomial declarations passed Lean. The divergent lower bound is a written proof. [PARI checks and all parameters](check-craig-conductor-triples.gp) · [Lean declarations](CraigConductorTriples.lean)
