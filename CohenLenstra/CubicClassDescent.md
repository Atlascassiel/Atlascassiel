# Recovering quadratic 3-class groups from cubic fields

I reduced the exact distribution at 3 to a joint count on a different family. Take each complex cubic field of fundamental discriminant once. Compute its 3-class rank and one quotient of the class group of its normal closure. The frequencies of these two quantities determine every quadratic 3-Sylow frequency. This works even when cubic fields with the same discriminant are counted separately and the records of their common discriminant are discarded. The joint limiting count is still open. [Arithmetic check](check-cubic-descent.gp) · [Independent inversion](check-cubic-kernel-law.py)

## What a single cubic field tells us

Let $D<0$ be fundamental and $K=\mathbf Q(\sqrt D)$. Write $A=\mathrm{Cl}_3(K)$ for its 3-Sylow subgroup and $r$ for the number of cyclic factors of $A$. Hasse's correspondence gives $(3^r-1)/2$ cubic fields $F$ of discriminant $D$. Each normal closure $L$ is cyclic and unramified over $K$ of degree three. These extensions correspond to the index-three subgroups of $A$. Gerth proved that the 3-class rank of every such $F$ is $r-1$. [Hasse's correspondence as used by Bhargava and Varma](https://arxiv.org/abs/1401.5875) · [Frank Gerth III, Theorem 3.4](https://bibliotekanauki.pl/articles/1393414.pdf)

Let $\sigma$ generate $\mathrm{Gal}(L/K)$. Form the group

$$B_F=\mathrm{Cl}_3(L)/(\sigma-1)\mathrm{Cl}_3(L).$$

The quotient identifies an ideal class with its conjugate by $\sigma$. It is called the group of coinvariants. The ideal norm identifies $B_F$ with the kernel of the Artin map $A\to\mathrm{Gal}(L/K)$. Indeed class field theory identifies the norm image with this kernel. Furtwängler's theorem identifies the kernel of the ideal-class norm with $(\sigma-1)\mathrm{Cl}_3(L)$. All of this holds with any odd prime $p$ in place of three for a cyclic unramified extension of degree $p$. [Franz Lemmermeyer, Proposition 8](https://arxiv.org/pdf/math/0301387) · [Artin reciprocity and the norm](https://www.jmilne.org/math/CourseNotes/cft.html)

One more ideal recovers the whole group from one extension. Choose an unramified rational prime $q$ whose Frobenius is a nonidentity rotation, and an ideal $\mathfrak P$ over it in $L$. Then $q$ splits in $K$ and $\mathfrak q$ below $\mathfrak P$ is inert in $L$. Let $z$ be the image in $B_F$ of the $p$-primary component of $[\mathfrak P]$. If $x$ is the $p$-primary component of $[\mathfrak q]$ in $A$, the norm of $\mathfrak P$ is $\mathfrak q^p$, so $z$ maps to $px$. The class of $x$ generates $A/B_F$ by its Frobenius. Consequently

$$A\simeq (B_F\oplus\mathbf Z)/\langle(-z,p)\rangle.$$

To check the presentation, send $(b,n)$ to $b+nx$. This map is onto. If it vanishes, then $n=ph$ in the quotient of order $p$, and $b=-hz$. This gives precisely the displayed relation. Changing the prime or generator gives the same group type. [Lean presentation and kernel proof](MarkedClassPresentation.lean)

For $j\ge1$, the group $A[p^j]$ maps to either zero or all of $A/B_F$. Its kernel has size $|B_F[p^j]|$. Its image is all precisely when some lift of $x+B_F$ is killed by $p^j$, which means $p^{j-1}z\in p^j B_F$. Equivalently $z\in pB_F+B_F[p^{j-1}]$. If $e$ is the least nonnegative $i$ with $z\in pB_F+B_F[p^i]$, then

$$|A[p^j]|=|B_F[p^j]|\begin{cases}1&j\le e,\\p&j>e.\end{cases}$$

For $D=-527$ and $F$ defined by $x^3+5x+1$, the group $B_F$ is $C_3$. The prime 2 gives $e=1$ and the answer is $C_9$. For $D=-4027$ and $x^3+10x+1$, the group $B_F$ is again $C_3$. The prime 13 gives $e=0$ and the answer is $C_3\times C_3$. Both normal closures and the comparison quadratic class groups were independently certified.

## The joint count sufficient for the full distribution at 3

Choose $F$ uniformly from the cubic fields above with $|D|\le X$. Let $B$ be any fixed finite abelian 3-group of rank $s$. Write $w_B=\prod_{i\ge1}(1-3^{-i})/|\operatorname{Aut} B|$. The original conjecture at 3 is equivalent to the following two limits for every $B$:

| Event in the cubic sample | Limiting probability required |
| --- | --- |
| $B_F\simeq B$ and $\operatorname{rk}_3\mathrm{Cl}(F)=s$ | $w_B\,3^{-s}$ |
| $B_F\simeq B$ and $\operatorname{rk}_3\mathrm{Cl}(F)=s-1$ | $w_B(1-3^{-s})$ |

The second event is empty for $s=0$. The two rows are exhaustive because $B_F$ has index three in $A$ and Gerth's theorem gives the rank of $A$. In particular the predicted marginal law of $B_F$ is the ordinary Cohen–Lenstra law. Conditional on $B_F=B$, the only additional statistic is whether the two ranks agree.

Here is the counting argument. Write a finite abelian $p$-group as $\bigoplus_i C_{p^{a_i}}$ with positive exponents in decreasing order. An index-$p$ subgroup is the kernel of a nonzero linear form on $A/pA$, unique up to a nonzero scalar. If $m$ is the shortest exponent with a nonzero coefficient, its kernel has the type obtained by shortening one such factor by one. To see this, choose that generator as pivot. Subtract a multiple of it from each other generator with nonzero coefficient. Their exponents are at least $m$, so these changes preserve their orders and give an invertible change of generators. The kernel uses $p$ times the pivot. If $r_j$ is the number of $a_i\ge j$, the number of kernels with this type is

$$g(A,B)=\frac{p^{r_m}-p^{r_{m+1}}}{p-1}.$$

For the forward implication, the ratio of cubic fields to quadratic discriminants tends to $1/2$ by Davenport–Heilbronn. Thus the model mass contributed by a given quadratic type $A$ to a cubic kernel $B$ is $(p-1)g(A,B)w_A$ at $p=3$. Only finitely many $A$ contribute to a fixed $B$. To evaluate the sum, mark both endpoints of an exact sequence $0\to B\to A\to C_p\to0$. Choosing a lift of $1$ identifies the equivalence classes with $z\bmod pB$ by the presentation above. For each middle group $A$ there are $|\operatorname{Aut} B|(p-1)g(A,B)$ choices of endpoint maps. The stabilizer of an endpoint-marked sequence under $\operatorname{Aut} A$ has size $|\operatorname{Hom}(C_p,B)|=|B[p]|=|B/pB|$. Indeed each stabilizing map adds to an element of $A$ a homomorphism applied to its image in $C_p$. Orbit-stabilizer now gives equal model mass $w_B/|B/pB|$ to each class $z\bmod pB$. Exactly the zero class gives rank $s+1$ for $A$, hence rank $s$ for $F$. The others give rank $s$ for $A$. This gives both probabilities. [Cubic counting theorem](https://arxiv.org/abs/2107.12819) · [Formal endpoint automorphisms](ExtensionAutomorphisms.lean)

For the reverse implication, write $Q(A)$ for the number of quadratic fields of each type at a finite cutoff. Fix its order $p^n$, its rank $r$, and a candidate partition $A$ with shortest part $m$. Shorten this part to obtain $B$. The observed cubic count with kernel $B$ and cubic rank $r-1$ is exactly $\sum_{A'}g(A',B)Q(A')$ over parents of that rank. If $m=1$, the only parent of rank $r$ appends a part of size one to $B$. If $m>1$, $B$ has a unique shortest part $m-1$. Every other parent of the same rank leaves that part in place and has minimum $m-1$. Recover $Q(A)$ by increasing $m$, subtracting the already determined terms and dividing by $g(A,B)>0$. This finite triangular argument works unchanged for limits of the normalized counts.

The trivial group needs one last argument because it has no cubic above it. At a finite cutoff the fraction of nontrivial quadratic groups equals the cubic-to-quadratic count ratio times the cubic mean of $2/(3^{s_F+1}-1)$, where $s_F$ is the cubic 3-class rank. This function is bounded by one. The two proposed limits sum over all types to $\sum_B w_B=1$. Therefore their pointwise convergence gives convergence of this bounded mean, by first truncating to finitely many types. Evaluating it under the model cancels each positive quadratic type's number of cubic fields and gives total quadratic mass $1-w_{\{1\}}$. This proves the reverse implication including the trivial target. [Exact inversion and model checks](check-cubic-kernel-law.py)

There is also a reconstruction when one retains the common discriminant and discards the individual prime marks. Put $T_j=|A[p^j]|$, with $T_0=1$. If the quadratic rank $r$ is positive, then

$$T_{j+1}=p\sum_{[A:H]=p}|H[p^j]|-\frac{p(p^{r-1}-1)}{p-1}T_j.$$

Indeed an element outside $pA$ belongs to $(p^{r-1}-1)/(p-1)$ maximal subgroups, and one in $pA$ belongs to $(p^r-1)/(p-1)$. There are $T_{j+1}/p^r$ elements of $A[p^j]$ in $pA$, by multiplication by $p$. Substitution proves the recursion. For each $F$ in the fiber, $B_F$ supplies one of the subgroups $H$.

## The first unknown ordinary rank moment

Put $I_k(t)=\prod_{i=0}^{k-1}(t-3^i)$ and $I_0=1$. This counts ordered independent quotient characters when $t$ is the size of the 3-torsion. Write $T_K=|\mathrm{Cl}(K)[3]|$ and $U_F=|\mathrm{Cl}(F)[3]|$. Gerth gives $T_K=3U_F$ above each $K$ with a cubic. The number of cubic fields there is $(T_K-1)/2$, so for every cutoff and $k\ge0$,

$$\sum_K I_{k+1}(T_K)=2\cdot3^k\sum_F I_k(U_F).$$

The formula includes $T_K=1$, where both sides on that fiber vanish. Hence the quadratic elementary moment in degree $k+1$ tends to one exactly when the cubic elementary moment in degree $k$ tends to $3^{-k}$. In particular the first unknown moment for a quotient $C_3\times C_3$ is equivalent to the **ordinary cubic 3-torsion mean tending to $4/3$** in this fundamental-discriminant family. The limiting cubic rank law predicted by the quadratic law is $\eta_\infty/[3^{s(s+1)}\eta_s\eta_{s+1}]$, with $\eta_j=\prod_{i=1}^j(1-3^{-i})$. [Lean finite identity and limit equivalence from the stated arithmetic inputs](CubicRankDescent.lean)

There is a short criterion for each nontrivial cyclic target. If $A=C_{3^n}$, the maximal everywhere-unramified pro-3 Galois group over $K$ is generated by one element by the pro-$p$ basis theorem. It is cyclic and equals its finite abelianization. Hence its unique cubic layer over $K$ has 3-class group $C_{3^{n-1}}$. Conversely $3\nmid h(F)$ gives rank one for $A$ by Gerth. Therefore the number of quadratic fields with group $C_{3^n}$ equals the number of cubic fields in this family with $3\nmid h(F)$ and $v_3(h(L))=n-1$. For $n=1$, $3\nmid h(L)$ alone suffices by the norm-kernel formula. The predicted fraction among cubic fields for each such $n$ is $\eta_\infty/3^{n-1}$. [Class towers and the pro-$p$ presentation](https://arxiv.org/abs/1111.4679)

## Independent checks through discriminant 10,000

I computed all 3,043 quadratic class groups, all 1,062 cubic class groups and all 1,062 sextic class groups. PARI certified each group. The presentation gave the same result for both rotations, two different rational primes and both prime ideals over each prime. All 8,496 reconstructions matched the quadratic groups. The mark-free recursion recovered six torsion levels on all 1,041 nonempty quadratic fibers. The cubic 3-torsion mean was $1118/1062=559/531$. [PARI census](check-cubic-descent.gp)

With the discriminant labels discarded, the independent triangular inversion recovered 2,002 trivial groups, 761 groups $C_3$, 231 groups $C_9$, 35 groups $C_{27}$, seven groups $C_{81}$, five groups $C_3\times C_3$ and two groups $C_9\times C_3$. For example, 20 cubics have kernel $C_3$ and cubic rank one. Each quadratic group $C_3\times C_3$ gives four of them, so there are five such quadratic fields. The 231 cubics with the same kernel and cubic rank zero instead give 231 quadratic fields with group $C_9$. I also checked both model probabilities and the inversion on 2,455 group–kernel pairs per prime at $3,5,7,11$ through order $p^{16}$. [Exact inversion](check-cubic-kernel-law.py)

To reproduce the arithmetic, save the output of the PARI script and pass its path to the Python script. Lean checks the abelian presentation and the finite and limiting moment identities. The class-field and rank theorems enter as cited arithmetic results.

Syxtek (GitHub **Atlascassiel**), working with Codex. I used the cited theorems of Hasse, Gerth, Furtwängler and Davenport–Heilbronn. The reconstruction and finite inversion isolate the joint cubic and sextic frequencies. Their limits, and the original conjecture, remain open.
