# Counting order-three planes by a weight on ideal norms

I subsequently [bounded the extra mass from conductors and reduced the question to one average over full lattices](ConductorRays.md#the-remaining-discrepancy).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**I can remove all three integer middle-coefficient intervals at the same time.** I sum over the primitive ideals in each class using a positive weight that depends only on the norm and the discriminant. The weights add to one in every class. A cubic test in the seven input integers excludes different ideals representing the same class.

The [earlier formula](MiddlePhases.md#what-would-finish-the-moment) had a length remainder and a boundary correction. Here a single signed remainder with a changed real weight suffices. This does **not** estimate that remainder or prove either earlier term is small separately. The second moment and the [full Sylow law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open.

I use [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf), the [seven-integer reconstruction](RankTwoReconstruction.md) and [the three-projection estimate](CubicDescent.md). [Seven Lean results](RadialIdeals.lean) prove the sum normalization given the theta relation and the algebra of the cubic test. The ideal theory, transfer of the estimates and counting argument below are written proofs awaiting independent review.

## One unit of weight for every class

Let $D=-d<-4$ be fundamental. For a primitive integral ideal $I$ let
$$
t(I)=2N(I)/\sqrt d,\qquad
G(t)=2\sum_{n\ge1}\left(e^{-\pi n^2 t/2}-2e^{-2\pi n^2 t}\right)
\quad (t>0).
$$
Primitive means that $I$ is contained in no $p\mathcal O_D$. I claim that for every ideal class $C$,
$$
\boxed{\displaystyle\sum_{[I]=C,\ I\ {\rm primitive}}G(t(I))=1.}
\tag{1}
$$
Take any integral ideal $J$ of class $C^{-1}$. The map $\gamma\mapsto(\gamma)J^{-1}$ identifies nonzero elements of $J$ modulo sign with integral ideals of class $C$. Indeed the inverse comes from a generator of $IJ$, and the units are $\{\pm1\}$. A rational prime divides the ideal as an integer factor exactly when $\gamma\in pJ$.

In the complex embedding $J$ has covolume $N(J)\sqrt d/2$. Divide all its vectors by the square root of this covolume to get an area-one lattice $\Lambda$. The squared length of the vector from $\gamma$ is $2N((\gamma)J^{-1})/\sqrt d$. For any planar area-one lattice its dual is a rotation by a right angle, as is seen by taking an oriented basis of determinant one. Thus [Gaussian Poisson summation](https://www.math.rwth-aachen.de/~Gabriele.Nebe/talks/lat1op.pdf#page=19) gives
$$
\Theta_\Lambda(1/2)=2\Theta_\Lambda(2),\qquad
\Theta_\Lambda(s)=\sum_{w\in\Lambda}e^{-\pi s|w|^2}.
$$
The origin contributes $-1$ to the difference, so the sum over nonzero vectors is 1. The [Lean theorem theta_mass](RadialIdeals.lean) checks this step for unconditional sums. Regroup the absolutely convergent difference by primitive rays modulo sign. The multiples $\pm n$ yield exactly $G$, proving (1).

### Positivity and the tail

The function decreases from 1 to 0. For $t\ge1/2$ differentiate the defining series. Each derivative is negative because $e^{3\pi n^2 t/2}>8$. For $0<t\le1/2$ use one-dimensional Poisson summation,
$$
G(t)=1-2\sqrt{2/t}\sum_{n\ge1}
  \left(e^{-\pi n^2/(2t)}-e^{-2\pi n^2/t}\right).
$$
For $x=\pi n^2/(2t)\ge\pi$, the derivative of $t^{-1/2}(e^{-x}-e^{-4x})$ has the sign of $(x-1/2)-(4x-1/2)e^{-3x}>0$. Both differentiated series are locally uniformly convergent on the indicated ranges. The same formulas give the limits at zero and infinity, proving $0<G(t)<1$. Integrating gives
$$
\int_0^\infty G(t)\,dt=\frac2\pi\sum_{n\ge1}\frac1{n^2}=\frac\pi3.
\tag{2}
$$
The two positive series of integrals converge separately.

For $L\ge1$ keep $G_L(t)=G(t)\mathbf1_{t\le L}$. At most $O(1+H)$ primitive rays of an area-one lattice have squared length at most $H$. For two different rays the determinant of primitive vectors is a nonzero integer. Their angular separation modulo $\pi$ is therefore at least $1/H$ when $H\ge1$. Use the bound $G(t)\ll e^{-\pi t/2}$ for $t\ge1$ and sum unit intervals. Uniformly in the field and class,
$$
1-\delta_L\le \sum_{[I]=C,\ I\ {\rm primitive}} G_L(t(I))\le1,
\qquad \delta_L\ll (1+L)e^{-\pi L/2}.
\tag{3}
$$
This uses an absolute implied constant. We will first let the discriminant bound grow at **fixed** $L$.

## Exclude a repeated class by a cubic

Use the notation of the [integer test](RankTwoReconstruction.md#the-integer-test). In a dyadic range $X\le d<2X$ put $B=X^{1/4}$. For $v>0$, $(q_2,q_3,q_4)=(a,b,c)$ and $(n_2,n_3,n_4)=(x,y,z)$ set
$$
m=abc-v^3,\qquad A_i=q_i n_j n_k-v n_i^2,\qquad Y_i=A_i/m,\qquad D=F/m^4.
$$
Here $F$ is the same sextic numerator, and $\{i,j,k\}=\{2,3,4\}$. Keep $mabcxyz\ne0$, the fundamental discriminant test, integral $Y_i>1$ and all the [local core tests](LongProductsResidues.md#separate-the-local-weight). Require $t_i=2Y_i/\sqrt d\le L$ throughout. Omit the three middle-coefficient tests. The [reconstruction through the primitive ideal step](RankTwoReconstruction.md#reconstruct-the-primitive-ideals) gives
$$
I_i^3=(\alpha_i),\quad \alpha_i=(w_i+q_i\sqrt D)/2,\quad
N(I_i)=Y_i,\quad I_2 I_3 I_4=(\beta),\quad
\beta=(u+v\sqrt D)/2,\quad v w_i=2Y_i n_i+u q_i .
$$
These statements precede strict reduction. No principal class occurs for $X$ sufficiently large at fixed $L$. In fact a generator of norm at most $L\sqrt d/2<d/4$ must be a rational integer, and a primitive principal ideal generated that way has norm one.

Thus all classes are nonidentity and killed by three. Two inverse classes would force the third class to be trivial. If two classes are equal all three are equal. Consequently it suffices to exclude equality for the **first pair**. The following test applies to any pair. Write
$$
N=Y_iY_j,\qquad
\alpha_i\overline{\alpha_j}=(T+H\sqrt D)/2,\qquad
H=\frac{q_i w_j-w_i q_j}{2}=\frac{q_j n_i^3-q_i n_j^3}{m}.
\tag{4}
$$
The last equality uses $v w_i=2Y_i n_i+u q_i$ and the [row difference identity](RadialIdeals.lean).

**The classes agree if and only if there is an integer $s$ with**
$$
|s|\le L,\qquad H=s(3N+D s^2),\qquad N+D s^2\ne0.
\tag{5}
$$
If they agree, $I_i\overline I_j$ is generated by $\gamma=(l+s\sqrt D)/2$. Choose its sign so that $\gamma^3=\alpha_i\overline{\alpha_j}$. Then $l^2=4N+D s^2$, and expansion gives
$$
T=l(N+D s^2),\qquad H=s(3N+D s^2).
$$
In particular $|s|\le 2\sqrt{N/d}\le L$. If $N+D s^2=0$ then $l^2=3d s^2$ with $s\ne0$. This would give the quadratic field of discriminant $-3$, excluded here.

Conversely, from the norm of the product and (5),
$$
T^2=4N^3+D H^2=(4N+D s^2)(N+D s^2)^2 .
$$
Thus $l=T/(N+D s^2)$ is rational with integral square and is an integer. The element $(l+s\sqrt D)/2$ has integral trace and norm $N$, hence is integral, and the two cube formulas above show it cubes to the desired product. Unique factorization of ideals proves that $I_i\overline I_j$ is principal.

After clearing denominators the equality in (5) is just
$$
m^3(q_j n_i^3-q_i n_j^3)=s(3m^2 A_i A_j+s^2 F).
\tag{6}
$$
The nonzero test is $m^2 A_i A_j+s^2 F\ne0$. This removes finitely many algebraic subsets for fixed $L$. Each equality has zero real volume. For $s\ne0$ the term $s^3 F$ has degree six in the auxiliary variables, while the others have lower degree. For $s=0$ the left polynomial is nonzero.

**Example of why this filter matters.** For $D=-3299$ the ideals with $(Y,\ell)=(11,1)$ and $(75,-1)$ are different but reduce to the same class. Their cube generators have $(w,q)=(45,1)$ and $(-1063,13)$. We get $N=825$, $T=-2474$ and $H=-824$. Taking $s=1$ gives $3\cdot825-3299=-824$ and $N+D=-2474\ne0$. An equality test on the ideals themselves would miss this pair.

## Compare the new count with the planes

Let $P(X)$ count the two-dimensional subspaces of $\mathrm{Cl}(D)[3]$ summed over the signed discriminants in the dyadic window. For each of the four omissions, order the remaining lines and orient them so their three classes multiply to one. There are six orders and two orientations. Choose the three primitive ideals independently in those classes. Weight their triple by $\prod_i G_L(t_i)$. Choose $\beta$ with $v>0$ or, when $v=0$, $u>0$. There are four choices of generator signs with $\prod_i\alpha_i=\beta^3$. Thus before exceptional cases and cuts the weight is between
$$
192(1-\delta_L)^3P(X)\quad\text{and}\quad192P(X)
\tag{7}
$$
for sufficiently large fixed $L$. This follows directly from (3). The untruncated weight gives exactly $192P(X)$.

For $vmxyz\ne0$ the forward construction gives the same integral $n_i=(v w_i-u q_i)/(2Y_i)$ and [the same seven-tuple](RankTwoReconstruction.md#from-a-plane-back-to-the-integers). Conversely the primitive ideals are uniquely recovered by the preceding reconstruction, including the choice of generators, and (5) ensures distinct classes. Integral input tuples carry no multiplicity beyond these choices. The only use of minimal representatives in the old argument that all three classes are different has been replaced by (5).

### Why the exceptional estimates still apply

This step uses the counting arguments of [Pagano, Part II, Sections 3–7](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). I explain the changes because arbitrary primitive ideals need not be reduced. Write $O_L$ for constants allowed to depend on the fixed cutoff. Each class has $O_L(1)$ primitive representatives under consideration by the ray count. We have
$$
Y_i\ll_L B^2,\quad |q_i|\le 2Y_i^{3/2}/\sqrt d\ll_L B,\quad
v\le2\sqrt{Y_2Y_3Y_4/d}\ll_L B,\quad
|n_i|\le2\sqrt{Y_iY_2Y_3Y_4/d}\ll_L B^2 .
$$
The last bound follows by taking the imaginary coefficient of $\beta\overline{\alpha_i}/Y_i$. The three primitive ideals lie on distinct lines and obey the same identities (3.1)–(3.5) of the manuscript. Their cube generators satisfy the divisibility in Lemma 3.3, even when the generators are divisible by a ramified prime.

* For $v=0$, the proof of Proposition 4.1, pp. 25–29, starts with $Y_i\mid u/2$, since the product is the rational ideal $(u/2)$ and each ideal is primitive. The substitution $m_i=u/(2Y_i)$ gives $Y_i=m_jm_k$. The ramification conditions, nine integer parameters and recovery by (4.1) there are unchanged. The upper bounds on the products of two $m_i$ and on $|q_i|$ can be met by using a size parameter $C_L B$ in the subsequent three cases.
* For $v>0,m=0$, the two coincidences ruled out in Step 1 of Proposition 4.2, pp. 30–31, would give equal primitive ideals via a rational ratio of their cubes. Distinctness of the classes suffices. The same substitution $q_i=g r_i^3$ and $v=g r_2r_3r_4$ applies. The lattice counts use the bounds on $Y_i$ and the coefficients. They apply with the same fixed enlargement.
* For $vm\ne0$ and some $n_i=0$, Proposition 4.3, pp. 36–37, uses the upper bounds on $Y_i,v,|q_i|,|m|$. The other two auxiliary coordinates cannot vanish by $A_j=mY_j$. The six remaining parameters recover the ideals by the same algebra. No choice of a shortest generator is needed.

In each case the enlargement concerns the upper bounds **after** deriving the parameter system. The discriminant still lies in $[B^4,2B^4)$ in absolute value. Each recovered triple fixes its plane. These estimates cost $O_L(B^{3.999})$ after the bounded multiplicities.

### Real and determinant cuts

Fix the sieve parameters of [the three-projection estimate](CubicDescent.md#application-and-remaining-sum), writing
$$
A=10(3^{1000}+1),\quad Z=(\log B)^A,\quad
0<\varepsilon\le1/100,\quad \tau=\varepsilon/10^6,\quad h=\tau/(10^5 A).
$$
Impose $Y_i\ge B^{2-h}$, $|m|\ge B^{3-h}$ and
$$
d^\sharp=[m]_Z\prod_{p>Z}p^{\max(\nu_p(m)-1,0)}\le B^h
$$
on the fully tested tuples, where $[m]_Z$ keeps the prime powers through $Z$. Denote the new count with these cuts by $R_L(X)$.

For clarity the following transfer uses only the **omitted** class as a shortest-ideal input in the nondegenerate bound. Put $\kappa=h/(1000A)$. First remove all planes with any least norm below $B^{2-\kappa}$ using the original least-norm representatives. Their number is $O_\eta(B^{3.999}+B^{4-3\kappa/98+\eta})$ by the [small-norm estimate](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation). Every other representative of a retained class has norm at least its least norm. The removed planes cost at most 192 each by (1).

On each retained plane take the reduced primitive ideal for the omitted class. For the other three ideals, all norms now lie between $B^{2-\kappa}$ and $O_L(B^2)$. In the manuscript's Lemma 3.6 the domain of the map into the orthogonal lattice is the omitted ideal. The basis and shortest-vector inequality concern exactly that ideal. The other inputs are the generator relations, so the cross product and (3.12) still hold. The local constraints use primitivity and the same integral identities. In the [box estimate with arbitrary omission](RankTwoMass.md#the-real-boundary-for-actual-planes) the ratio of the square roots of the largest norm and the omitted norm is now $O_L(B^{\kappa/2})$. This is the loss used in the [sparse-set transfer](DeterminantSieve.md#how-many-genuine-representations-do-the-size-cuts-remove). The upper ends of the dyadic ranges grow only by fixed factors. Recovery from a seven-tuple still holds, so the bounds on the number of tuples apply.

Consequently for $|m|<B^{3-h}$ the dimension-two, dimension-three and constant contributions cost at most
$$
\ll_{L,\eta} B^{\eta}\left(B^{4+\kappa/2-h/2}+B^{4-h/14}+B^{4-h}\right).
$$
For $d^\sharp>B^h$, the [smooth-divisor and square-divisor count](LongProducts.md#cost-on-genuine-fields-and-remaining-obligation) gives at most $B^{4-h/(4A)+o(1)}$ primary tuples, now with fixed box constants. The sparse estimate gives cost $O_{L,\eta}(B^{4+\kappa/2-h/(196A)+\eta})$. All costs save a power on choosing $\eta>0$ small enough. Thus for some $c>0$ and sufficiently large fixed $L$,
$$
\boxed{192(1-\delta_L)^3P(X)-O_{L,\varepsilon}(B^{4-c})
 \le R_L(X)\le192P(X).}
\tag{8}
$$

## Only a signed radial remainder is needed

Keep the [length-based expansion](OutsideSquaresCount.md#define-the-expansion) at **every** stage, including full determinant support. The following changes specify the real weight completely. Replace the three old interval fractions by $\prod_i G_L(2Y_i/\sqrt d)$. Replace the old real upper bounds on $Y_i$ by $2Y_i/\sqrt d\le L$. Exclude (5) for the first pair by the finite tests (6) and the accompanying nonzero condition, including on rational inputs. Keep the real lower cuts, $X\le d<2X$, the other nonvanishing conditions and $v>0$.

More explicitly let $\mathcal P$ consist of the primes in $(Z,B^{20}]$. For $T\subseteq\mathcal P$ test the primes up to $Z$ and all primes in $T$. Write $q(T)=\prod_{p\in T}p$. For the local factors $W_p$ use [the core weight](LongProductsResidues.md#separate-the-local-weight). Define
$$
S_L(T)=\sum_{v,a,b,c,x,y,z}
\frac{\mathbf1_{\rm real}}{m^2}\prod_iG_L(t_i)
\,\mathbf1_{[m]_Z\prod_{p\in T}p^{\max(\nu_p(m)-1,0)}\le B^h}
\prod_{p\ {\rm tested}}W_p,\qquad
M_L(T)=\sum_{U\subseteq T}(-1)^{|U|}S_L(T\setminus U).
$$
The real indicator includes the exclusions just specified. At full testing the product of the local normalizations is $m^2$ on accepted inputs. For fixed $L$ all relevant prime divisors are at most $B^{20}$ for large $B$ by the polynomial sizes of the numerators. Therefore $S_L(\mathcal P)=R_L(X)$ without a middle-coefficient correction.

Put
$$
\lambda_L=\frac3\pi\int_0^L G(t)\,dt .
$$
The signed estimate becomes
$$
\sum_{q(T)\le B^{3-\varepsilon}}M_L(T)
=\frac{12}{\pi^2}\lambda_L^3 X+
O_{L,\varepsilon}\big(X(\log B)^{-1/12}\big).
\tag{9}
$$
Here is how to carry the weight through [the previous proof](CubicDescent.md#application-and-remaining-sum).

1. In the [real change of variables](RankTwoMass.md#the-real-place) each of the three norm integrals changes from $(\sqrt d/2)(\pi/3)$ to $(\sqrt d/2)\int_0^L G$. The angular volume and all local means remain unchanged. In particular (6) is removed by a real indicator, never by a test modulo a prime. Its exact equality sets have zero real volume. The [determinant sublevel estimate](RankTwoMass.md#a-uniform-bound-near-the-determinant-zero-set) applies on a fixed larger box with bounded radial factors. The discarded small norm intervals have normalized length $O(B^{-h})$.
2. The scaled auxiliary weight has the factor $|m/B^3|^{-2}\le B^{2h}$. Each $G_L$ is nonnegative, bounded by 1 and decreasing. Express it as the integral of its superlevel indicators over $[0,1]$. Each superlevel set in $t_i$ is an interval. With three independent levels, the product is an average of indicators of fixed-complexity semialgebraic regions at fixed $L$, because (6) contributes only finitely many polynomials. The remaining inverse-square weight can also be integrated by levels up to $B^{2h}$. The real scaling of (6) is homogeneous, with every term of degree 16 under primary scale $B$ and auxiliary scale $B^2$. Thus line variation, translations and the smoothed comparisons are uniform in the levels. This also accounts for integer points **on** the excluded hypersurfaces.
3. This gives the same inputs for [the small-product real sums](LongProducts.md#step-2-expand-each-extra-prime-and-remove-large-products-of-error-terms), [the central interval](CentralProducts.md#result), [the uniform upper interval](CentralProductsUniform.md#uniform-bounds-on-the-two-sides-of-the-central-interval) and [the frequency comparison](FrequencyAverageCount.md#the-comparison-to-real-and-local-means). The outside-prime estimates use the same $F,A_i$, the same nonvanishing conditions and fixed box constants. The [three-projection proof](CubicDescent.md#the-auxiliary-count) allows any fixed box constant. The endpoint and exponent checks are unchanged. Integrating the uniform estimates proves (9).

Now define
$$
\mathcal R_L(X)=\sum_{q(T)>B^{3-\varepsilon}} M_L(T).
$$
By [finite inversion](DeterminantSieve.lean), $R_L(X)$ equals (9) plus $\mathcal R_L(X)$. It follows that the desired second moment 6 is equivalent to
$$
\boxed{\displaystyle
\lim_{L\to\infty}\ \limsup_{X\to\infty}\frac{|\mathcal R_L(X)|}{X}=0.}
\tag{10}
$$
Indeed the moment is equivalent to $192P(X)/X\to12/\pi^2$ by the [ordered-basis and first-moment calculation](RankTwoReconstruction.md#exact-count-and-the-exceptional-omissions). If the latter limit holds, (8) and (9) bound the inner limsup by $O(\delta_L+1-\lambda_L^3)$, which tends to zero. Conversely put $a_L=\limsup_X |\mathcal R_L(X)|/X$. For all sufficiently large fixed $L$ with $a_L$ finite,
$$
\frac{12}{\pi^2}\lambda_L^3-a_L
\le\liminf_X\frac{192P(X)}X
\le\limsup_X\frac{192P(X)}X
\le\frac{(12/\pi^2)\lambda_L^3+a_L}{(1-\delta_L)^3}.
$$
Use (2), (3) and then (10). It is unnecessary to assume a uniform error term in (9) as $L$ grows.

The remaining problem is cancellation in (10) at and above the determinant scale. A proof would settle this moment. It would still leave the group-by-group Sylow frequencies open.

## Reproduce the checks

Run **python -I -B check-radial-ideals.py** in this directory. The [program](check-radial-ideals.py) uses the existing [ideal arithmetic](check-small-ideal-classes.py) and [plane census](check-rank-two-reconstruction.py).

* Over 312 fields and 2,532 oriented nontrivial classes killed by 3, the program enumerated 60,650 primitive ideals through $t=24$. The largest **observed** mass deficit was $2.658\cdot10^{-16}$ to four significant figures. This is numerical evidence with 44-digit decimal arithmetic and 13 terms in the appropriate series.
* At $t\le3$ the exact test (5) agreed with reduction on 115,783 pairs including repetitions. There were 96,849 pairs in different classes, 10,772 pairs of different ideals in the same class and 8,162 identical pairs.
* Taking one orientation, order and generator sign convention per triple, the program tested 1,344 omissions on 336 planes. It recovered all 42,181 nondegenerate triples and recorded 602 cases with $v=0$, 322 further cases with $m=0$ and 201 further cases with a zero auxiliary coordinate. These finite counts do not show that the exceptional contributions are asymptotically negligible.

[Lean checks](RadialIdeals.lean) · [Exact and numerical output](RadialIdealsCheck.json) · [Unposted Activity draft](RadialIdealsActivity.txt)
