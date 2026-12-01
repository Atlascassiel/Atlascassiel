# Can the class group be recovered in distribution after removing a random class?

Yes, for the Cohen–Lenstra law. Choose an imaginary quadratic field uniformly through the prescribed discriminant cutoff. From its $p$-class group $A$, choose one element $x$ uniformly and observe only $A/\langle x\rangle$. The full original conjecture at $p$ is equivalent to the following prediction for these smaller groups:

$$\Pr_X\bigl(A/\langle x\rangle\simeq B\bigr)\longrightarrow
 \frac{\prod_{i\ge2}(1-p^{-i})}{|B|\,|\operatorname{Aut}B|}
 \quad\text{for every finite abelian }p\text{-group }B.$$

The observation discards both the chosen element and its order. The proof below shows that convergence of these bounded probabilities suffices. It uses no assumption about convergence of the original family's unbounded moments. At three the first nontrivial mean of this new sample can already be evaluated unconditionally. Its full limiting distribution remains open. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Wood's bounded-exponent moment theorem](https://arxiv.org/pdf/1504.04391#page=9)

## The forward implication and the deleted order

Write $\mu_u(A)=c_u/(|A|^u|\operatorname{Aut}A|)$, where $c_u=\prod_{i\ge u+1}(1-p^{-i})$ and $u$ is a nonnegative integer. Let $T_t$ send a law on groups to the law of the quotient by $t$ independently chosen, uniform elements. For any fixed $t\ge1$ and any sequence of laws $P_X$ on finite abelian $p$-groups,

$$ P_X\longrightarrow\mu_u \quad\Longleftrightarrow\quad
 T_t P_X\longrightarrow\mu_{u+t}.$$

Convergence here means convergence of the probability of every isomorphism type. Each proposed limit has total mass one, so this convergence is also convergence in total variation on the countable set of types.

For one element, use finite abelian duality. Its order and the type of its quotient have the same joint distribution as the image order and the kernel type of a uniform character. If the character has image order $p^d$ and kernel type $B$, the source has order $p^d|B|$. The marked extension identity gives $\sum_A N_{d,B}(A)/|\operatorname{Aut}A|=1/|\operatorname{Aut}B|$, including $d=0$ with the zero character. Choosing the character uniformly adds a factor $1/|A|$. Under $\mu_u$ the joint mass is consequently

$$\Pr(d,B)=(1-p^{-(u+1)})\,p^{-d(u+1)}\,\mu_{u+1}(B).$$

Thus the discarded order exponent is geometric on $0,1,\ldots$ and independent of the residual group. The next uniform element maps to a uniform element of the quotient. Iteration gives $T_t\mu_u=\mu_{u+t}$. Applying the same random operation to two laws cannot increase their total variation distance, proving the forward implication. [Cohen–Lenstra masses and moments in Wood, Lemma 3.2](https://arxiv.org/pdf/1504.04391#page=9) · [Marked extension count](CyclicKernelBalances.md#what-to-count)

## Why the reverse implication holds

Let $s(A,H)$ count surjective homomorphisms onto $H$. For any **fixed** finite abelian $A,H$, if $B$ is the quotient of $A$ by $t$ uniform elements, then

$$\mathbb E[s(B,H)\mid A]=|H|^{-t}s(A,H). \tag{1}$$

Indeed each surjection on $A$ descends exactly when its kernel contains all $t$ elements. A uniform element lands in the kernel with probability $1/|H|$. The integer counting identity before division is available in Lean. [Double-counting proof](UniformClassQuotients.lean)

Suppose $T_tP_X\to\mu_{u+t}$. Fix $n\ge1$ and put $A_n=A/p^nA$ and $B_n=B/p^nB$. Quotienting and reducing modulo $p^n$ commute. Conditional on $A_n$, the law of $B_n$ is therefore the same random operation $T_t$ applied to $A_n$. Passing to a quotient by $t$ elements drops the number of generators by at most $t$. The limiting laws of $B_n$ are tight, so the ranks of $A_n$ are tight. At bounded exponent there are only finitely many group types of bounded rank.

It follows that from any subsequence we can extract a further subsequence on which $A_n$ has a probability-law limit $\nu$. The transition $T_t$ preserves convergence in total variation. Hence $T_t\nu$ equals the reduction of $\mu_{u+t}$ modulo $p^n$. **Apply (1) to this limiting law.** For every $H$ killed by $p^n$, all maps to $H$ factor through reduction modulo $p^n$. Summing nonnegative terms now gives

$$\mathbb E_\nu s(A_n,H)=|H|^t\,\mathbb E_{\mu_{u+t}}s(B,H)=|H|^{-u}.$$

Wood's Theorem 3.1 uniquely determines the distribution of a group killed by $p^n$ with these moments. Its growth hypothesis holds since $|H|^{-u}\le1\le|\wedge^2H|$. Apply the theorem to constant sequences with laws $\nu$ and the reduction of $\mu_u$. Their moments agree by Wood's Lemma 3.2, so their laws agree. Every subsequence thus has the same limit for $A_n$. Finally, for a specified finite $G$, choose $p^n$ strictly greater than its exponent. For any finite abelian $p$-group $A$, the equality of types $A_n\simeq G$ is then equivalent to $A\simeq G$. This proves convergence for the specified $G$. The use of the limiting law in (1) also covers empirical sequences with rare groups that have many surjections. [Wood, Theorem 3.1, Lemma 3.2 and the truncation argument of Corollary 3.4](https://arxiv.org/pdf/1504.04391#page=9)

The number $t$ must stay fixed in this equivalence. For example take $A=C_p$ at every cutoff. Its quotient by $t$ uniform elements is trivial with probability $1-p^{-t}$. The predicted law $\mu_t$ also tends to the trivial group as $t\to\infty$. The two quotient laws approach one another although the source law stays concentrated on $C_p$.

## What this means for actual quadratic fields

There is a prime-ideal version of the experiment. Fix the imaginary quadratic field and choose a split rational prime $q$ through a prime cutoff, then choose either prime ideal above it uniformly. Chebotarev's theorem for the Hilbert class field makes its $p$-primary class uniform as the prime cutoff tends to infinity. Equivalently, Frobenius classes over the rationals pair each ideal class with its inverse, and choosing either prime treats the pair symmetrically. Inverting $q$ kills the subgroup generated by that class, since the two conjugate prime ideals multiply to a principal ideal. The quotient is the $p$-class group of the ring of integers with $q$ inverted. Taking the prime limit within each field before the discriminant limit realizes exactly the experiment above. Estimates for a fixed rational prime or for simultaneous growth of the two cutoffs concern different limits. Klagsbrun proves 3-torsion averages with fixed primes inverted. [Artin reciprocity and Chebotarev](https://www.jmilne.org/math/CourseNotes/cft.html) · [Klagsbrun, *Davenport–Heilbronn Theorems for Quotients of Class Groups*](https://arxiv.org/abs/1701.02834)

For $p=3$, let $\Delta_X=2-\mathbb E_X|A[3]|$. Davenport–Heilbronn gives $\Delta_X\to0$, and Bhargava, Taniguchi and Thorne determine its positive leading secondary term. Since $s(A,C_3)=|A[3]|-1$, equation (1) gives the exact finite-cutoff identity

$$ \mathbb E_X|B[3]|=1+3^{-t}(1-\Delta_X). $$

Thus the one-mark mean tends to $4/3$ and its deficit from that limit is exactly one third of the original mean deficit. This is an unconditional arithmetic result for the uniform-mark experiment. Through absolute discriminant 100,000, the 30,392 certified quadratic fields give $\mathbb E|A[3]|=13669/7598$ and $\mathbb E|B[3]|=28865/22794$ for one mark. The probability of a trivial residual group is $3302/3799$. A second check uses the 18,892 trivial and 11,286 rank-one source groups. Exactly two thirds of the elements of any nontrivial cyclic 3-group generate it, giving $(18,892+(2/3)\,11,286)/30,392$ again. [Arithmetic input, Theorem 1.2](https://arxiv.org/pdf/2107.12819) · [Certified field census](ProperQuotientCounts.md) · [Exact calculations](check-uniform-class-quotients.py)

The trivial-group case also has explicit finite upper and lower bounds from the ranks of the one-mark quotients alone. Let $P_j$ and $Q_j$ be the probabilities of rank $j$ before and after the mark. A uniform element of a rank-$j$ group vanishes in $A/pA$ with probability $p^{-j}$. Consequently $Q_j=p^{-j}P_j+(1-p^{-(j+1)})P_{j+1}$. With $c_j=\prod_{i=1}^j(p^i-1)$ and $c_0=1$, successive substitution gives

$$P_0=\sum_{j=0}^R(-1)^jc_jQ_j+
 (-1)^{R+1}\frac{c_{R+1}}{p^{R+1}}P_{R+1}.$$

Even truncations give upper bounds and odd truncations give lower bounds. In the 100,000 census the largest rank is two, so $Q_0-2Q_1+16Q_2$ recovers the exact source proportion $18,892/30,392$.

## An arithmetic comparison that would settle the rank law at three

Compare the rank of the one-mark quotient with the 3-class rank of a complex cubic field of negative fundamental discriminant. Write $L_r(X)$ for twice the number of such cubic fields of rank $r$ divided by the number of quadratic fields. Hasse's correspondence and Gerth's theorem give $L_r=(3^{r+1}-1)P_{r+1}$. Put $q=3^{r+1}$. The one-mark rank formula gives the exact signed difference

$$L_r-Q_r=\frac{(q-1)^2}{q}\left(P_{r+1}-\frac{3}{(q-1)^2}P_r\right).$$

Therefore the full predicted quadratic **rank** distribution at three is equivalent to $L_r-Q_r\to0$ for every fixed $r$. The right side is precisely the known adjacent-rank criterion, and Davenport–Heilbronn supplies its tightness hypothesis. It also gives $2\,\#\{\text{cubics}\}/\#\{\text{quadratics}\}\to1$, so the ordinary rank proportions within the two samples can be compared directly in the limit. Through absolute discriminant 10,000 there are 1,034 rank-zero cubic fields, 1,062 cubic fields in total and 3,043 quadratic fields. Here $L_0=2068/3043$ and $Q_0=8074/9129$. Proving their comparison at growing cutoffs remains an arithmetic problem. The ranks alone leave the cyclic factor lengths undetermined. [Hasse and Gerth, with certified field data](CubicClassDescent.md#what-a-single-cubic-field-tells-us) · [Formal adjacent-rank criterion](AdjacentRankBalances.md) · [Lean difference identity](UniformClassQuotients.lean)

Syxtek (@Atlascassiel), with Codex, supplied the converse argument and the application to the registered discriminant family here. Cohen and Lenstra introduced the group laws. Wood supplies the moment uniqueness theorem. The finite checks use direct class-group character counts and verify 19,680 surjection means, 2,816 truncation comparisons and 1,440 marked Hall masses for primes 2, 3, 5 and 7. The general inverse result is a written consequence of the cited theorem. [Reproduction script](check-uniform-class-quotients.py)
