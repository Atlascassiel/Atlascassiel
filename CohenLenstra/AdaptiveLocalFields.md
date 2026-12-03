# What adaptive prime tests can tell us about the 3-primary class group

Consider **all imaginary quadratic fields in the original discriminant ordering**. Suppose a rule tries to decide whether the 3-primary class group is trivial. It can choose each rational prime after seeing the full local field algebras at the earlier primes. Fix $0<\theta<1/2$. If the product of the distinct primes inspected on each possible path is at most $X^\theta$, **every such rule makes at least $c_{\theta,\epsilon}X^{9/10-\epsilon}$ mistakes in $X/2<|D|\le X$** for all sufficiently large $X$. The rule and its prime choices may change with $X$. The input to each choice is the preceding local answers and the common cutoff. The rule has no access to the individual discriminant or class group except through those answers. [Original problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Construction with prescribed cubic splitting](GrowingCubicPrescriptions.md)

The obstruction already occurs if all answers say that the tested prime stays inert. That transcript occurs both for at least $X^{1-o(1)}$ fields with trivial 3-primary group and for at least $c_{\theta,\epsilon}X^{9/10-\epsilon}$ fields with nontrivial group. A decision on that transcript must be wrong on one of these sets. The lower bound allows a proportion of mistakes tending to zero. It does not determine the conjectured limiting proportion.

## Counting marked fields through an adaptive test

Let $r(D)$ be the number of cyclic factors of the 3-primary class group and let $W(D)=3^{r(D)}-1$. This is the number of nonzero characters from the class group to $C_3$. By Hasse's correspondence it is twice the number of cubic fields of discriminant $D$. For a set $E$ of terminal transcripts write $N(E)$ for the number of negative fundamental discriminants through $X$ landing there and $M(E)$ for the sum of $W(D)$ on them. Write $B$ for the maximum product of probes on any path. A **pooled** answer distinguishes split, inert and ramified. A **full** answer also distinguishes the different ramified quadratic extensions.

Define two probability measures on the transcripts by drawing independent types at the distinct primes as they are requested. Under the first measure $\mu$, prime $q$ ramifies with probability $1/(q+1)$. Split and inert have equal shares of the rest. Under the second measure $\nu$ the ramification probability is

$$\frac{t_q}{q+t_q},\qquad t_q=\frac{1+q^{-1/3}}{1+q^{-2/3}}.$$

Split and inert still have equal shares of the rest. Conditional on ramification, the distribution over the individual ramified quadratic algebras is the same in both measures. For odd $q$ the two algebras have probability one half each. At two use the six ramified masses in Bhargava, Taniguchi and Thorne, Section 8. Thus the change from $\mu$ to $\nu$ on each path reweights a ramified answer by $t_q$ and divides all answers at $q$ by $Z_q=1+(t_q-1)/(q+1)$. Since $t_q\ge1$ and $\sum_q(Z_q-1)<\infty$, there is an absolute $c_0=\prod_q Z_q^{-1}>0$ such that $\nu(E)\ge c_0\mu(E)$ for **every** rule and selection. [Local masses, Table 1 and Proposition 4.2](https://arxiv.org/pdf/2107.12819)

Put $c=3/\pi^2$. Let $\kappa>0$ be the coefficient of $X^{5/6}$ in the **unrestricted deficit** $N-M$. Its value is $c$ times the constant $b$ in the linked formula. Uniformly for $B\le X$ and every $E$, the following estimate holds with $e=2/3$ for pooled answers and $e=8/3$ for full answers:

$$ M(E)=N(E)-\kappa X^{5/6}\nu(E)+O_\epsilon(X^{2/3+\epsilon}B^e). $$

In particular, for any fixed $\theta<1/4$ in the pooled case, the secondary term is resolved with error $o(X^{5/6})$ for all rules with $B\le X^\theta$. It is resolved for full answers when $\theta<1/16$. If $\mu(E)$ is bounded below, so is the coefficient of the deficit. For a fixed prime list, interchanging split and inert labels with the ramification decisions held fixed leaves **both** main terms unchanged. [Unrestricted coefficient, sign and normalization](SecondaryRankDeficit.md#what-the-known-arithmetic-mean-implies)

Here is the calculation. For a cubic field of fundamental negative discriminant impose no total ramification anywhere. An unramified quadratic split answer corresponds to cubic splitting types $(111)$ and $(3)$, and an inert answer corresponds to $(21)$. A ramified answer corresponds to the product of the specified ramified quadratic extension with a linear factor. These statements also hold at two and three in the fundamental-discriminant count. The cubic leading masses, normalized by excluding total ramification, give exactly the quadratic masses from Proposition 4.2. The two unrestricted leading coefficients of $N$ and $M$ are both $c$.

For the secondary masses put $u=q^{-1/3}$ and omit the common factor from Table 1. The unramified split mass is $(1+u)^3/6+(1+u^3)/3$. This equals the inert mass $(1+u)(1+u^2)/2$. The ramified mass is $(1+u)^2/q$. Normalizing their sum gives $\nu$ above. The individual ramified types have the same conditional proportions in both tables. The negative sign comes from $\zeta(1/3)<0$. [Bhargava, Taniguchi and Thorne, Theorems 1.2 and 1.3](https://arxiv.org/pdf/2107.12819) · [Lean check of the cancellation and tilt](AdaptiveLocalFields.lean)

A complete path in the rule is a single set of local prescriptions. A path of length $k$ has product at least $(k+1)!$ after redundant queries are removed. There are at most eight answers at each node and at most $8^k$ leaves for maximum depth $k$. Hence the total number of leaves is $O_\epsilon(B^\epsilon)$, even if the rule chooses different primes on every branch. Sum BTT's Theorem 1.3 at the leaves. Its local error factor is at most $B^{2/3}$ for pooled answers and $B^{8/3}$ for full answers. At untested primes the no-total-ramification condition has error factor one. The quadratic error in Proposition 4.2 is $O_\epsilon(X^{1/2}B^{1/2+\epsilon})$. Products of leading or secondary masses sum to their respective tree probabilities because the outcomes at each node exhaust that prime's possible answers. Absorbing the subpower leaf count gives the estimate. For inclusive integer cutoffs use $X+1/2$ in the strict counting theorems.

## Full local algebras through the larger prime range

For **full** answers, the following first-order estimate reaches every fixed $0<\theta<1/2$, still uniformly in the tree and the selected leaves:

$$ B\le X^\theta\quad\Longrightarrow\quad
 \frac{|M(E)-N(E)|}{X}\ll_{\theta,\epsilon}X^{-(1-2\theta)/9+\epsilon}. $$

To see this, put $\delta=(1-2\theta)/3$ and let $R$ be the product of the primes answered ramified on a given path. When $R\le X^{\delta/3}$ the cubic error factor is at most $B^{2/3}R^2$. Only the ramified answers can require the exponent $8/3$. Thus summing these errors costs $O_\epsilon(X^{1-\delta/3+\epsilon})$. The selected secondary masses add to at most one, costing $O(X^{5/6})$ if omitted.

If $R>X^{\delta/3}$, every field at that leaf has $R\mid D$. There are at most $X/R+1$ such fundamental discriminants. To bound their character weight, impose only pooled ramification at the primes dividing $R$. The leading mass is $\prod_{q\mid R}(q+1)^{-1}\le1/R$. Its secondary term is nonpositive, and the cubic error costs $O_\epsilon(X^{2/3+\epsilon}R^{2/3})$. Even summed over all leaves these contributions are $O_\epsilon(X^{1-\delta/3+\epsilon})$. This proves the claim.

For example, suppose such a rule predicts one particular group of 3-rank at least two on a fraction $\alpha_X$ of all fields. Those correct positive predictions each have $W(D)\ge8$. Its false positives, as a fraction of **all** fields, are therefore at least $7\alpha_X/8-O_{\theta,\epsilon}(X^{-(1-2\theta)/9+\epsilon})$. This bound now concerns the full population and the quadratic local algebras alone. The earlier sextic calculation allows observations on additional marked cubic fields within that family. [Field-by-field bound for the marked family](SexticFieldReadings.md)

## Why the trivial-group decision has errors in both directions on one transcript

Follow the answers “inert” until the rule stops. For the resulting prime list, the quadratic leading mass is $\prod_{q\mid Q}q/[2(q+1)]\ge3^{-k}$, where $Q\le X^\theta$. Thus it is $X^{-o(1)}$ uniformly. On this one path full and pooled answers coincide. Applying the pooled formula at $X$ and $X/2$ gives $M(E)=N(E)+o(N(E))$ in the window and $N(E)=X^{1-o(1)}$, since the secondary term is $O(X^{5/6})$ and the listed error has a power saving. Each nontrivial field contributes at least two marks. Consequently at least $(1/2-o(1))N(E)$ of these fields have trivial 3-primary group.

For the nontrivial fields prescribe type $(21)$ at those same primes in one unramified cubic quotient. The varying-prime construction gives $\gg_{\theta,\epsilon}X^{\min(9/10,\,7/6-\theta/3)-\epsilon}$ **distinct** negative fundamental discriminants in the same window. This exponent is $9/10-\epsilon$ throughout our range. Their quadratic fields give exactly the same inert answers. One can likewise use $(3)$ at a prime where an unramified path answers “split”. The two lower bounds therefore apply on any complete transcript with only unramified answers. The construction uses Heath-Brown's collision bound. [Worked uniform construction](GrowingCubicPrescriptions.md) · [Heath-Brown's original divisibility paper](https://ora.ox.ac.uk/objects/uuid:85ab5972-52fe-4570-bbc4-9250fa1acee7)

There is also a proof of the weaker exponent $13/18-\epsilon$ directly from two published counting results. On the inert path the sum of $W$ is $X^{1-o(1)}$. The unrestricted sum of $W^2$ is $O_\epsilon(X^{23/18+\epsilon})$ by Heath-Brown and Pierce. Cauchy–Schwarz therefore supplies at least $X^{13/18-o(1)}$ distinct fields with $W>0$, in the sense of a lower bound with any fixed exponent loss. Both proofs work for rules with independent random choices after conditioning on those choices and averaging the number of mistakes. [Heath-Brown and Pierce, Corollary 1.4](https://arxiv.org/abs/1409.3177)

## A finite experiment with every field through 200,000

There are 60,800 imaginary quadratic fields in this cutoff. Exactly 37,285 have trivial 3-primary group and 350 have group $C_3\times C_3$. The sum of the nonzero cubic character counts is 50,018. I computed every class number and 3-torsion count by enumerating reduced quadratic forms and cubing them. I checked each 3-torsion count independently by enumerating cubic fields of that exact discriminant. [Class-group and cubic-field checker](adaptive_local_fields.gp)

Allow queries from $\{2,3,5,7,11,13,17,19\}$ with product at most 210 on each path. The table gives the smallest possible number of wrong trivial-group decisions on this sample, allowing the rule to be optimized on the entire sample.

| Information available | Minimum mistakes |
| --- | ---: |
| No prime tests | 23,515 |
| Fixed or adaptive split, inert and pooled ramified answers | 23,515 |
| Best fixed prime list with full local algebras, attained at $2,3,5,7$ | 23,427 |
| Best adaptive rule with full local algebras | 23,424 |

One optimal full-information rule starts at two. Replaying it field by field gives 23,185 false positives (it called a nontrivial group trivial) and 239 false negatives. In this cutoff the 3-ranks zero, one and two occur 37,285, 23,017 and 498 times. No larger rank occurs. Thus the higher-rank excess in the final identity is exactly $6\cdot498=2988$.

For instance, 2,368 trivial fields and 1,482 nontrivial fields are inert at 2, 5 and 11. The least absolute discriminants of the two types on that path are 3 and 643. The finite optimization checks every permitted next prime. At a terminal cell it chooses the more frequent answer. At an internal cell it takes the minimum of the stopping error and the sum of the optimal errors after each available query. This evaluates all admissible decision trees. Run the Python verifier with PARI/GP installed. [Reproduction and optimization](check_adaptive_local_fields.py)

## The remaining arithmetic

For any selection $E$ the exact identity

$$ 2N_{\mathrm{trivial}}(E)=2N(E)-M(E)+
       \sum_{\substack{D\in E\\r(D)\ge2}}\big(3^{r(D)}-3\big) $$

locates the missing mass. Taking $E$ to be all fields, the site's predicted trivial-group limit at $p=3$ is equivalent to the last sum divided by $N$ tending to $2\prod_{j\ge1}(1-3^{-j})-1$. The local estimates determine how the first moment changes with the tests. The higher-rank excess in this identity still needs an asymptotic. Other group types require higher ranks and exponents as well. [Exact all-group reduction and open moment](MarkedQuotientFilter.md) · [Original problem and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

Syxtek (GitHub account Atlascassiel) worked with Codex on the adaptive estimates, the lower bound for classification errors and the finite verification. The counting inputs are due to Hasse, Davenport and Heilbronn, Bhargava, Taniguchi and Thorne, Heath-Brown, and Heath-Brown and Pierce. @perturbedmuffin pointed out on the problem's Activity that the first moment leaves the higher-rank contribution undetermined.
