# The signed count through prime products of size $B^{7/3}$

I subsequently [extended this estimate to $B^{5/2-\eta}$](TangentHeight.md) for each fixed $0<\eta<1/2$ using the same expansion with the corresponding parameter cuts.

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**In the expansion defined here the signed sum through $B^{7/3}$ is $12X/\pi^2+O(X(\log B)^{-1/12})$.** This includes additional primes outside the determinant, without a cutoff on their product other than the overall bound. I use real interval lengths for the three middle coefficients while the determinant still has an untested prime. Once all determinant primes have been tested I use the original normalized integer counts. The fully tested count is unchanged.

The [earlier formula](CentralProducts.md#what-remains-for-the-field-count) had two remaining sums. The [new estimate for primes outside the determinant](OutsideSquares.md) handles the arithmetic tests in the first range. The change of expansion puts the unresolved integer boundary effects in the remaining tail. I do not claim an estimate for the old outside sum with all its integer boundaries separately.

This is a written proof using [Carlo Pagano's parametrization and bounds with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf) and [D. R. Heath-Brown's uniform curve estimate](https://arxiv.org/pdf/math/0405392#page=3). [Lean identities](OutsideSquares.lean) and [exact lift counts](OutsideSquaresCheck.json) verify parts of the geometric input. The [general Sylow distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remains open.

## Define the expansion

Keep the [weights and cuts](LongProducts.md#statement-and-conventions) with the [central estimate's parameters](CentralProducts.md#result)
$$
X=B^4,\qquad A=10(3^{1000}+1),\qquad Z=(\log B)^A,\qquad
\eta=1/6,\qquad \tau=\eta/10000,\qquad h=\tau/(10^5 A).
$$
Let $P$ be the primes in $(Z,B^{20}]$ and $q(T)=\prod_{p\in T}p$. Test primes up to $Z$ and all primes in $T$. At fixed primary tuple $b_0=(v,a,b,c)$ use $m=abc-v^3$ and $[m]_Z=\prod_{p\le Z}p^{\mathrm{ord}_p(m)}$, with $m\ne0$.

Write $S_{h,b_0}(T)$ for the original contribution at $b_0$. Write $S^{\rm len}_{h,b_0}(T)$ for the contribution obtained by the [real length replacement](LongProducts.md#step-1-replace-the-three-middle-coefficient-counts-by-lengths) and removal of the three caps $N_i\le2Y_i$. Explicitly it is
$$
B^{-6}\sum_n\Psi(b_0/B,n/B^2)
\mathbf1_{d_s E_T\le B^h}
\prod_{p\le Z\ \mathrm{or}\ p\in T} W_p,\qquad
d_s=[m]_Z,\quad E_T=\prod_{p\in T}p^{\max(\mathrm{ord}_p(m)-1,0)}.
$$
Here $W_p$ is the [local weight after the length replacement](LongProductsResidues.md#separate-the-local-weight) and $\Psi$ the [scaled real weight](LongProducts.md#step-2-expand-each-extra-prime-and-remove-large-products-of-error-terms). In particular $\Psi$ excludes $xyz F A_2 A_3 A_4=0$ and requires $|m|\ge B^{3-h}$.

Define
$$
\widetilde S_{h,b_0}(T)=
\begin{cases}
S_{h,b_0}(T)&\text{if every prime of }m\text{ is tested},\\
S^{\rm len}_{h,b_0}(T)&\text{otherwise}.
\end{cases}
$$
Take $\widetilde S_h$ to be its sum over $b_0$ and
$$
\widetilde M_h(T)=\sum_{U\subseteq T}(-1)^{|U|}\widetilde S_h(T\setminus U).
$$
The identity $\sum_{T\subseteq P}\widetilde M_h(T)=S_h(P)$ follows by [finite inversion](DeterminantSieve.lean), since $|m|\ll B^3$ and every determinant prime is tested at $P$.

Set $Q=B^{2-\eta}$ and $D_*=B^{7/3}$. If all determinant primes are tested and either contribution is nonzero, then
$$
|m|=d_s E_T\prod_{p\in T,\ p\mid m}p,\qquad
q(T)\ge B^{3-2h}>D_*.
$$
Thus through $D_*$ every term of every difference agrees with the length version. This includes the cases where both contributions vanish. There is no need to guess the size of the integer boundary error outside the previously controlled part.

## Reduce to failures outside the determinant

Through $Q$ the [old Step 1](LongProducts.md#step-1-replace-the-three-middle-coefficient-counts-by-lengths) bounds the length replacement error by a power saving summed over the mixed differences. Hence the [signed estimate](LongProducts.md#step-5-recover-the-main-term-with-a-power-saving) gives
$$
\sum_{q(T)\le Q}\widetilde M_h(T)=\frac{12}{\pi^2}X+O(XB^{-c})
$$
for some $c>0$. In $Q<q(T)\le D_*$ split each difference at fixed $b_0$ using
$$
r=q_{\rm out}(T,b_0)=\prod_{p\in T,\ p\nmid m}p .
$$
For $r\le B^\tau$ the [lattice calculation](DualCubicCount.md#recover-the-actual-middle-coefficient-counts) already allows the length replacement. Its [formula (1)](DualCubicCount.md#the-part-of-the-count-covered-here) and the [signed primary estimate](CentralProducts.md) show that the signed contribution in this range is $O(X(\log B)^{-1/12})$. The local model past $Q$ costs $O(XQ^{-1/2})$ by the earlier convergent product estimate.

We show the part with $r>B^\tau$ costs $O(XB^{-c})$ for some $c>0$, taking absolute values at each $T,b_0,n$ **after** differencing at the primes not dividing $m$. This order is important. If $p\nmid m$ the local factor $W_p$ is just the indicator of success. Its alternating contribution is minus the failure indicator, and selecting it never changes $d_s E_T$. The part with $p\mid m$ can be bounded in absolute value using the ordinary sum over its selected subsets.

Fix such a selected subset and let $d$ be the product of its primes with $p\parallel m$. The small and higher weights together cost $B^{4h}$ from the cut $d_s E_T\le B^h$. The scaled real weight costs $B^{2h}$. At each prime of $d$ use $p^2$ on the allowed residue lines and zero subspace as in [the uniform upper bounds](DualCubicCount.md#uniform-upper-bounds). Expand the majorant as a sum over lattices $\Lambda$ of index $d^2 e$ with weight $d^2$. The number of choices of determinant primes, selected subsets and lattices is $B^{o(1)}$ at fixed $b_0$. At fixed seven-tuple the remaining failing primes divide $F A_2 A_3 A_4\ne0$, so the number of possible $r$ is $B^{o(1)}$ as well.

We may charge the whole normalized lattice mass for irregular $b_0$ and for regular $b_0$ with $e>B^{20\tau}$. By [the frequency estimate](DualCubicFrequencies.md#from-frequencies-to-integer-counts) the total cost including the factor $B^{6h+o(1)}$ is
$$
\ll B^{6h+o(1)}(B^{7/2}+X B^{-20\tau}).
$$
For the rest use regular $b_0$ and $e\le B^{20\tau}$. In the following estimates normalize each lattice sum by $d^2/N^3$, $N=B^2$, and keep the factor $B^{6h+o(1)}$ outside.

## Bound the outside failures

There are three cases.

**Only primes up to $B^\tau$ in $r$.** Extract a divisor $s\mid r$ between $B^\tau$ and $B^{2\tau}$ by multiplying the primes one at a time. All its primes fail. The period of the failure indicators divides $s^8\le B^{16\tau}$ and is coprime to $d$. Thus the [lattice comparison](DualCubicFrequencies.md#from-frequencies-to-integer-counts) bounds this event by a constant times its complete mean. The [local table](LongProductsResidues.md#separate-the-local-weight) gives mean at most $C/p^2$ unless $p\mid vabc$, when it gives $C/p$. Insert $s^{1/2} B^{-\tau/2}$ as an upper bound for one. Summing the products of means over $s$ therefore costs $B^{-\tau/2+o(1)}$, since $\sum_p p^{-3/2}<\infty$ and $vabc$ has $o(\log B)$ distinct prime factors. We used the pointwise bound for the number of $r$ before taking the union over $s$.

**A prime $p>B^\tau$ outside $m$ dividing $vabc$.** At such a prime failure forces $F A_2 A_3 A_4=0\bmod p$, a nonzero polynomial modulo $p$ by [the determinant-unit case](LongProductsResidues.md#when-the-determinant-is-a-unit). This allows the [short-translation argument](DualCubicFrequencies.md#counting-the-next-digit-by-short-translations). Indeed $p\nmid d$ makes $\Lambda/p\Lambda\to\mathbb F_p^3$ an isomorphism. Choose three short generators whose reductions give a basis. Translating by their integer combinations with coefficients from zero to $\lfloor B^\tau\rfloor-1$ stays in a fixed enlarged box. The grid root bound in the three coefficients gives a proportion $O(B^{-\tau})$ for the polynomial of degree 12. Sum over the $B^{o(1)}$ possible primes dividing $vabc$.

**A prime $p>B^\tau$ outside $mvabc$.** Failure implies $p^2\mid F$ or $p\mid F,A_i$ for some $i$. Necessarily $dp\le q(T)\le D_*$. Apply the [new outside-prime estimate](OutsideSquares.md#variables-and-statement) directly, with $\theta=\tau/10$. It gives $O(B^{-\theta+o(1)})$ summed over these primes.

The last two cases can overlap, which is harmless in the upper bound. Restoring the common factor and the $O(X)$ primary tuples gives the claimed power saving since $6h<\theta$. This proves
$$
\boxed{\displaystyle
\sum_{q(T)\le B^{7/3}}\widetilde M_h(T)
=\frac{12}{\pi^2}X+O\big(X(\log B)^{-1/12}\big).
}
$$

## The remaining tail

By the [cost of the cuts on genuine representations](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation) and exact finite inversion, the symmetric count of [order-three representations](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions) satisfies
$$
\boxed{\displaystyle
R(X)=\frac{12}{\pi^2}X+
\sum_{\substack{T\subseteq P\\q(T)>B^{7/3}}}\widetilde M_h(T)
+O\big(X(\log B)^{-1/12}\big).
}
$$
The new tail includes the effects of the exact integer middle coefficients. In particular no estimate above justifies replacing them by lengths at full determinant support, where $N_i$ can be comparable to $Y_i$. Another issue is the count of directions when the modulus approaches $|m|\asymp B^3$. Then a typical direction lattice of index about $B^6$ has only boundedly many points in a box of volume about $B^6$. A volume estimate per lattice is insufficient.

A proof that the remaining **signed** sum is $o(X)$ would give the predicted second moment of 3-torsion by the earlier ordered-basis calculation and the Davenport–Heilbronn first moment. This last estimate and the general distribution remain open.

[Outside-prime proof](OutsideSquares.md) · [Lean identities](OutsideSquares.lean) · [Reproduction program](check-outside-squares.py) · [Exact tests](OutsideSquaresCheck.json)
