# How much of the 3-class group can all the local first moments determine?

Even if we know the leading and secondary terms in the cubic-character count after every adaptive test of quadratic local algebras, the limiting proportion of trivial groups is still undetermined. On the same negative fundamental discriminants, one can assign artificial ranks so that the proportion tends to **any chosen number strictly between one half and one**. One assignment works for all cutoffs and all the tests at once. It can retain every actual rank up to any prescribed finite cutoff. The argument identifies a limit of this proof method. The ranks of the actual class groups remain the subject of the conjecture. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Two-term count for the actual fields](AdaptiveLocalFields.md)

## A weight on actual discriminants

Each test queries distinct primes, can choose its next prime from the preceding answers, and stops with a transcript of full or pooled quadratic local algebras. Write $E$ for any union of its terminal transcripts and $B\le X$ for the maximum product of primes along a path. Write $N(E)$ for its number of actual discriminants with $0<|D|\le X$. The product law $\mu$ gives the leading local probabilities. Under the secondary law $\nu$, the probability of ramification at $q$ changes from $1/(q+1)$ to $t_q/(q+t_q)$. The conditional probabilities within the ramified and unramified types stay fixed. Put

$$t_q=\frac{1+q^{-1/3}}{1+q^{-2/3}},\qquad
Z_q=1+\frac{t_q-1}{q+1},\qquad C=\prod_q Z_q,\qquad T(D)=\prod_{q\mid D}t_q.$$

Here $1\le C<\infty$ since $0\le t_q-1\le q^{-1/3}$. Set $c=3/\pi^2$. Uniformly in the test and the choice of $E$, the actual quadratic fields satisfy

$$ \sum_{D\in E,\ |D|\le X} T(D)
 =cCX\nu(E)+O_\epsilon(X^{2/3+\epsilon}B^{1/4}). \tag{1} $$

To prove (1), fix one terminal transcript of prime product $Q$. Factor out $T_R=\prod_{q\mid R}t_q$, where $R$ is the product of the primes answered ramified. Expand the remaining factors as a divisor sum with squarefree $d$ coprime to $Q$ and coefficient $a_d=\prod_{q\mid d}(t_q-1)\le d^{-1/3}$. For $d\mid D$ add the pooled ramification condition at the primes dividing $d$. The quadratic field count in Proposition 4.2 has error at most $O_\epsilon(X^{1/2}(Qd)^\epsilon Q^{1/4}d^{-1/2})$. In the proof of that proposition the odd prime products for a specified unramified algebra, a specified ramified algebra, and pooled ramification enter as $u^{1/4}s^{-1/4}r^{-1/2}$ respectively. Conditions at two change the absolute constant. Summing the error weighted by $a_d$ for $d\le X$ costs $O_\epsilon(X^{2/3+\epsilon}Q^{1/4})$, since $\sum_{d\le X}d^{-5/6}\ll X^{1/6}$. Both $T_R$ and the number of leaves are $O_\epsilon(B^\epsilon)$. For the latter, a path of length $k$ has $(k+1)!\le B$ and each node has at most eight answers. [Bhargava, Taniguchi and Thorne, Proposition 4.2 and Section 8](https://arxiv.org/pdf/2107.12819)

The main term at that transcript has factor $\mu(\text{transcript})T_R\prod_{q\nmid Q}Z_q=C\nu(\text{transcript})$. Extending the divisor sum to infinity costs at most $O(X^{2/3})$ after adding the main terms, since $\sum_{d>X}a_d\prod_{q\mid d}(q+1)^{-1}\ll X^{-1/3}$ and $\mu(\text{transcript})T_R\le C\nu(\text{transcript})$. This proves (1). The proof also bounds the error at every smaller cutoff $x\le X$ by $O_\epsilon(x^{2/3}B^{1/4}X^\epsilon)$, even for $x<B$. Partial summation now gives

$$ \sum_{D\in E,\ |D|\le X}|D|^{-1/6}T(D)
 =\frac65cCX^{5/6}\nu(E)+O_\epsilon(X^{1/2+\epsilon}B^{1/4}). \tag{2} $$

## One assignment for all tests

Let $\kappa>0$ be the known coefficient of the unrestricted deficit $N-\sum_D(3^{r(D)}-1)$ at order $X^{5/6}$. Fix a proposed trivial frequency $1/2<\alpha<1$ and any real number $\lambda$. Select $K\ge2$ with $w=3^K-1>1/(1-\alpha)$. Set

$$ \delta_D=\frac{5\kappa}{6cC}|D|^{-1/6}T(D),\qquad
 p_K(D)=\frac{2\alpha-1-\lambda\delta_D}{w-2},\qquad
 p_1(D)=\frac{1-\delta_D-wp_K(D)}2,\qquad p_0(D)=1-p_1(D)-p_K(D). $$

As $|D|$ grows, $\delta_D\to0$ because $t_q\le 2$ and $2^{\omega(|D|)}=|D|^{o(1)}$, where $\omega(n)$ counts distinct prime factors. At $\delta_D=0$ all three probabilities are strictly positive. For $p_1$ this follows from $w(1-\alpha)>1$. Beyond a finite cutoff, choose ranks $0,1,K$ independently for each $D$ with these probabilities. Assign the actual ranks on any fixed initial interval that contains the exceptions. For an artificial rank $r$, put $W=3^r-1$ and $H=(3^r-3)\mathbf1_{r\ge2}$. The conditional expectations are

$$ \mathbb E W=1-\delta_D,\quad
\mathbb E H=2\alpha-1-\lambda\delta_D,\quad
\Pr(r=0)=\alpha+(1-\lambda)\delta_D/2. $$

All variables are bounded for the fixed choices. At integer $X$, a terminal transcript imposes one pattern on a squarefree product $Q\le X$. Across **all** tests there are at most $\sum_{Q\le X}8^{\omega(Q)}=O_\epsilon(X^{1+\epsilon})$ distinct such patterns. Query order does not change its set of fields. Permit the pooled ramified type alongside every full type at the same prime by changing the fixed base eight to nine in this bound. Hoeffding's inequality, a union bound and Borel–Cantelli show that almost surely every such pattern has discrepancy $O(\sqrt{X\log X})$ from its expected sum, for each of the three statistics and all sufficiently large integer $X$. Indeed the constant in the threshold can make the sum of the failure probabilities over $X$ finite. Any selected union of leaves incurs a subpower factor. Fix a realization with this property. [Hoeffding's bounded-sum inequality](https://doi.org/10.1080/01621459.1963.10500830) · [Lean verification of the probability identities](LocalMomentLimits.lean)

Writing $L=X^{1/2+\epsilon}B^{1/4}$, equation (2) yields simultaneously

$$
\begin{aligned}
\sum_E W &=N(E)-\kappa X^{5/6}\nu(E)+O_\epsilon(L),\\
\sum_E H &=(2\alpha-1)N(E)-\lambda\kappa X^{5/6}\nu(E)+O_\epsilon(L),\\
N_0(E)&=\alpha N(E)+(1-\lambda)\kappa X^{5/6}\nu(E)/2+O_\epsilon(L).
\end{aligned}
$$

The constants can depend on the chosen assignment, $\alpha$, $\lambda$ and the initial interval. The first line matches both terms of the actual local first-moment theorem with an error inside its published bound. Taking all fields gives $N_0/N\to\alpha$ and permits any fixed division $\lambda$ of the secondary deficit. Conversely a nontrivial group has at least two marks, so a limiting mean of one forces any limiting trivial frequency to be at least one half. The possible limits consistent with these estimates therefore have closure $[1/2,1]$. To prove the conjectured frequency one must use additional arithmetic, such as a count of several independent cubic characters of the **same** quadratic field. The construction supplies no cubic fields and asserts no alternative arithmetic rank. [First-moment formulas for actual class groups](AdaptiveLocalFields.md) · [Same-discriminant counting problem](CubicCollisionFactors.md)

## Keeping the actual ranks on infinite families

The assignments can retain infinitely many actual ranks as well. Let $S$ be any set of negative fundamental discriminants with $\#\{D\in S:|D|\le X\}\ll_\epsilon X^{\sigma+\epsilon}$. Chan and Koymans prove $3^{r(D)}\ll_\epsilon |D|^{\beta+\epsilon}$ for an explicit $\beta<0.32$. Replace every artificial label on $S$ by its actual rank. On every selected set $E$ this changes each of the three totals by at most $O_\epsilon(X^{\sigma+\beta+\epsilon})$. This follows by bounding the true mark and the higher-rank excess separately by $3^{r(D)}$ and the original artificial values by a constant. The zero count changes by at most $\#S$. [Chan and Koymans, Theorem 1.1](https://arxiv.org/pdf/2505.00611)

Thus the replacement fits inside the published first-moment error for $\sigma\le2/3-\beta$, and preserves the coefficient at $X^{5/6}$ for $\sigma<5/6-\beta$. These are absolute error statements, uniform over the tests. In particular, any fixed finite list of our sextic slopes gives $O(X^{1/3})$ actual fields by the parameter count. We may keep their entire actual class groups while retaining any of the proposed global trivial frequencies. Off those slopes a label $r$ can be given the elementary group of rank $r$. [Sextic fields counted by discriminant](SexticFieldReadings.md)

One assignment can even retain the true groups at all sufficiently large fields on **each of countably many fixed slopes**. Write $C_iX^{1/3}$ for the count on slope $i$, increasing $C_i$ to cover small cutoffs. Choose increasing cutoffs $X_j\to\infty$ with $\sum_{i\le j}(C_i+1)\le X_j^{1/j}$. Keep the groups on slope $i$ above its own cutoff $X_i$. For $X_j\le X<X_{j+1}$ the union kept through $X$ has size at most $X^{1/3+1/j}$. Hence it has size $X^{1/3+o(1)}$ as an upper bound and the mark error is $o(X^{2/3})$. Every asymptotic frequency already proved on an individual slope survives the finitely many omitted fields there. Obtaining evidence on a set this thin and knowing all the local first moments together still leaves the global frequency undetermined.

For this specific sextic construction there is a stronger uniform statement. All slopes $m=3n+10$ together, from the start of each slope, give $O(X^{1/3}\log(2X))$ distinct fields. Their entire true groups can be preserved within the published first-moment error. Allowing all positive $m\ge3n$ in the same sector gives $O(X^{1/2})$ fields. On this larger set, retaining their actual groups changes the totals by $o(X^{5/6})$. Each has a proven class of exact order three. [Uniform count, proof of exact order and examples](SexticSectorClasses.md)

## What the published fields do

For actual fields put $H_X=\sum_{|D|\le X}(3^{r(D)}-3)\mathbf1_{r(D)\ge2}$, $\gamma=\prod_{j\ge1}(1-3^{-j})$, and $\Delta_X=N-\sum_D(3^{r(D)}-1)$. At any cutoff with $\Delta_X>0$ the quantity

$$ \lambda_X=\frac{(2\gamma-1)N-H_X}{\Delta_X} $$

measures the share of the first-moment deficit carried by the higher ranks. The rest is $2(N_0-\gamma N)/\Delta_X$. Their sum is exactly one. I extracted all 15 cutoffs in Tables 6.21 and 6.24 of Anton Mosunov's thesis with two PDF readers and computed each population independently by squarefree counting. Ranks two, three and four contribute $6,24,78$ per field in this complete tabulation. The paper's summary rank-two count corroborates the thesis summary at the largest cutoff. The thesis's separate detailed shape table has a documented discrepancy of ten fields. [Mosunov's thesis](https://ucalgary.scholaris.ca/handle/11023/1651) · [Mosunov and Jacobson, Tables 8–9](https://arxiv.org/pdf/1502.07953) · [Source comparison](LargeRankCensus.md)

| Upper cutoff | Number of fields | $H_X/N$ | $\lambda_X$ |
| --- | ---: | ---: | ---: |
| $10^7$ | 3,039,632 | 0.079716887 | 0.436830111 |
| $10^9$ | 303,963,510 | 0.100602076 | 0.455241192 |
| $10^{11}$ | 30,396,355,052 | 0.111045414 | 0.459675424 |
| $10^{12}$ | 303,963,550,712 | 0.113984103 | 0.459338126 |
| $2^{40}$ | 334,211,458,670 | 0.114083018 | 0.459293075 |

At $2^{40}$ the numerator $H_X$ is 38,127,851,988. Rank two supplies about 98.52% of it. The conjectured leading value of $H_X/N$ is $2\gamma-1\simeq 0.120252156$. The mean in the last interval alone is 0.115077025. These measurements resolve neither the limiting frequency nor a secondary coefficient. Run the thesis checker with the original PDF and the option `--rank-excess` for the 15 cumulative counts, the consecutive intervals and the rational bounds used for $\gamma$. [Reproducible extraction](check-mosunov-quotients.py)

For a finite check using actual local algebras, take one cell with $n$ discriminants and $2s$ nonzero characters. If ranks can be $0,1,2$, any integer $j$ between $\max(0,\lceil(s-n)/3\rceil)$ and $\lfloor s/4\rfloor$ gives counts $n-s+3j,s-4j,j$ in those ranks. They preserve both the field count and the exact mark count. The field checker realizes both endpoints separately on every full local cell, using the actual 60,800 discriminants through 200,000. Every adaptive rule using only the listed primes sees the same aggregate character sums for the two assignments. [Field enumeration and exact reassignment](check_adaptive_local_fields.py)

| Full local algebras used | Occupied cells | Fewest possible trivial groups | Most possible trivial groups |
| --- | ---: | ---: | ---: |
| $2,3,5,7$ | 509 | 35,797 | 53,983 |
| $2,3,5,7,11,13,17,19$ | 14,650 | 36,205 | 46,417 |

Both assignments give the same 50,018 marks, including their exact allocation to every cell in the corresponding row. The independent class-group enumeration gives **37,285** actual trivial groups. The integer step in the finite reassignment and two probability identities passed the pinned Lean kernel. Equations (1) and (2) and the simultaneous asymptotic construction are written proofs. [Three checked lemmas](LocalMomentLimits.lean)

Syxtek (GitHub account Atlascassiel), with Codex. Bhargava, Taniguchi and Thorne supply the arithmetic counts. Mosunov and Jacobson supply the large class-group tabulation. @perturbedmuffin identified the missing higher-rank information in the problem's Activity. The weight calculation, simultaneous rank assignments and finite comparisons above pursue that gap.
