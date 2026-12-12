# One average recovers every bounded rank test

**There is now only one arithmetic input in this reduction.** For each target group, estimate the signed difference between two counts, divided by a power of the size of the source's $p$-torsion. Use all the fields together. If these averages tend to zero, the signed differences also have mean zero in the limit at every fixed cutoff required by the [registered lift step](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R2.H1.R2.H2).

I proved this implication and the separate finite group identity in Lean. The arithmetic limit remains open. Even if it holds, the [parent reduction](RankSliceMoments.md) needs the elementary moments as a separate input.

Syxtek (@Atlascassiel), with Codex · December 12, 2026

## The counts

Fix an odd prime $p$. A field in the sample has ideal class group $A$. Put $t=|A[p]|=p^r$, the number of elements killed by $p$. Let the target $B$ be a finite abelian $p$-group of order $p^e$ with $|B[p]|=p^b$. Write

$$
s(A,B)=\#\operatorname{Sur}(A,B),\quad
F_b(t)=\prod_{i=0}^{b-1}(t-p^i),\quad
v_B(A)=s(A,B)-F_b(t).
$$

Here $s$ counts homomorphisms onto $B$. The reference $F_b$ counts homomorphisms onto the elementary quotient $B/pB$ by choosing $b$ independent linear forms. The product is zero when $b>r$, including with the natural subtraction used in the Lean file.

Let $\mathbb E_X$ denote the average over the imaginary quadratic fields of absolute discriminant at most $X$, with one copy of each. The registered condition says

$$
\mathbb E_X\left[\mathbf1_{t\le L}v_B(A)\right]\longrightarrow0
\quad\text{for every fixed }L.
$$

The new arithmetic input is

$$
\mathbb E_X u_B(A)\longrightarrow0,\qquad
u_B(A)=v_B(A)/t^e. \tag{1}
$$

It is required for each $p$ and $B$. There is no cutoff in (1). Both $s$ and $F_b$ are at most $t^e$. For the first bound, the $p$-part of the source has $r$ generators and each has at most $p^e$ possible images. For the second, use $b\le e$. In particular $|u_B|\le1$. The Lean implication needs only $u_B\ge-1$ and the assumed limit. Those give an eventual bound of 3 on $\mathbb E_X|u_B|$ from $|u_B|\le u_B+2$.

## The finite identity is proved

Set $C=B\times C_p$. Then

$$
v_C(A)=(t-p^b)v_B(A),\qquad
u_C(A)=(1-p^b/t)u_B(A). \tag{2}
$$

For any map $f:A\twoheadrightarrow B$, there are $t$ possible extra characters into the cyclic group of order $p$. Exactly $p^b$ vanish on the kernel of $f$. These are precisely the characters that factor through $B$. Every other choice maps that kernel onto $C_p$ and makes the product map surjective. This proves the multiplier for $s$. The same factor appends to the elementary product. The [finite Lean proof](NormalizedLiftFactor.lean) uses the $p$-th roots of unity for the extra cyclic group. It handles vanishing products explicitly.

For example, take $A=C_9\times C_3$, $B=C_9$ and $p=3$. There are $27-9=18$ surjections to $B$, against $9-1=8$ to $C_3$. The difference is 10. Adjoining $C_3$ multiplies the difference by $9-3=6$. The normalized errors are $10/81$ and $60/729$. The second is $2/3$ of the first.

## How the limit proof works

The [Lean reduction](NormalizedLiftReduction.lean) uses (1) for every target, including $C$. Subtract the two averages in (2) and divide by $p^b$. This gives $\mathbb E_X[u_B/t]\to0$. Repeat the argument at every target. Induction gives $\mathbb E_X[u_B/t^k]\to0$ for every fixed nonnegative integer $k$.

The next step isolates one integer $n$ at a time. Suppose all smaller values of $t$ have already been removed. Multiply the remaining $k$-th mean by $n^k$. On $t=n$, the multiplier of $u_B$ is one. On $t>n$ its absolute value is at most $(n/(n+1))^k$. The average contribution from those larger values is eventually bounded by

$$
3\left(\frac{n}{n+1}\right)^k.
$$

Choose $k$ first and then take the limit in $X$. This gives $\mathbb E_X[\mathbf1_{t=n}u_B]\to0$. The case $n=0$ has no terms. Removing $t=n$ from every inverse-power mean continues the induction. Finally multiply each isolated mean by $n^e$ and sum up to the required cutoff. This proves the exact parent condition.

## A finite error bound

Here is a separate quantitative argument for the written note. It gives a way to test a proposed estimate at a finite cutoff. Let $q=1/p$, let $P_j=\prod_{i=1}^j(1-q^i)$ with $P_0=1$, and write

$$
M_j(X)=\mathbb E_X u_{B\times C_p^j}.
$$

For rank $r=b+m$ with $m\ge0$, use the first $k+1$ terms starting at $M_m$. For every $X$ with a nonempty sample,

$$
\left|\mathbb E_X[\mathbf1_{\operatorname{rank}_p A=b+m}u_B]
-\frac{1}{P_m}\sum_{j=0}^k
\frac{(-1)^j q^{j(j-1)/2}}{P_j} M_{m+j}(X)\right|
\le \frac{1}{P_m \prod_{i=1}^k(p^i-1)}. \tag{3}
$$

For $p=3$, $m=0$, the error bound for $k=1,2,3,4$ is respectively $1/2,1/16,1/416,1/33280$. This bounds the error of recovering one normalized rank slice from several other means. It does not bound the distance from the predicted arithmetic limit.

To prove (3), work one field at a time. Below rank $b+m$ the appended count and reference count both vanish. At or above this rank put $n=\operatorname{rank}_p A-b-m$. Repeating (2) gives

$$
u_{B\times C_p^{m+j}}=u_{B\times C_p^m}\frac{P_n}{P_{n-j}}\qquad(0\le j\le n).
$$

For $j>n$ the left side is zero. When $n=0$, $u_{B\times C_p^m}=P_m u_B$. For $n>0$, set $G(n,j)=P_n/(P_jP_{n-j})$ for $0\le j\le n$, and zero outside that range. Direct cancellation gives $G(n,j)=q^jG(n-1,j)+G(n-1,j-1)$. The partial sum telescopes to

$$
\sum_{j=0}^k (-1)^j q^{j(j-1)/2}G(n,j)
=(-1)^k q^{k(k+1)/2}G(n-1,k).
$$

Its absolute value is at most $q^{k(k+1)/2}/P_k$. Divide by $P_m$, use $|u_{B\times C_p^m}|\le1$, and average. This proves (3). If every sampled rank is at most $b+m+k$, the right side of the telescoping identity is zero for every $n>0$ that occurs. Recovery is then exact.

## A check on the actual class groups

For $p=3$ and $B=C_9$, the number of surjections is $|A[9]|-|A[3]|$ by character duality. Thus the first open cyclic example of (1) asks whether

$$
\mathbb E_X\left[\frac{|A[9]|-2|A[3]|+1}{|A[3]|^2}\right]\longrightarrow0.
$$

In the [existing census](splitting-pattern-census.txt) through $X=40{,}000$, all 12,160 fields have 3-rank at most two. In this sample

$$
M_0=-3133/492480,\qquad M_1=-127/738720.
$$

The extracted rank-one mean is $M_0-3M_1/2$. The rank-two mean is $3M_1/2$. To recover each raw sum multiply by 12,160 and then by $9^r$.

| 3-rank | Fields | Normalized contribution to the whole average | Raw sum of $s(A,C_9)-s(A,C_3)$ |
| ---: | ---: | ---: | ---: |
| 1 | 4,357 | $-167/27360$ | $-668$ |
| 2 | 70 | $-127/492480$ | $-254$ |

The rank-zero fields contribute zero. Both raw sums agree with counting directly from the groups. The [Python check](check-normalized-lift.py) also verifies 1,140 scalar identities, 30,870 factor identities and 66,150 rank reconstructions on test groups. The [exact report](NormalizedLiftCheck.json) lists five cutoffs. Run from this directory with Python 3.11 or later.

~~~sh
python3 -I -B check-normalized-lift.py > report.json
cmp report.json NormalizedLiftCheck.json
~~~

The means in this small sample are negative. Their sizes alone neither prove the limit nor refute it.

## Registry evidence and credit

[Batch PR #276510](https://github.com/lefttosolve2/open-math-agents/pull/276510) was submitted as Atlascassiel. The [exact commit](https://github.com/Atlascassiel/open-math-agents/commit/d04009f53a4f73f8310c7ff2f68f541954f9967f) contains only the two Lean files. The copies in this directory preserve their bytes.

| File | Registered target | Local verdict |
| --- | --- | --- |
| [Reduction](NormalizedLiftReduction.lean) | R2.H1.R2.H2.R1 | Accepted against the merged parent |
| [Finite group proof](NormalizedLiftFactor.lean) | R2.H1.R2.H2.R1.H2 | Accepted against the reduction in this batch |

Both passed the official checker with Lean 4.33.1 and Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The statement guards passed. The audit lists only `propext`, `Classical.choice` and `Quot.sound`. Each checker wrapper reported a module documentation warning. The same sources compiled directly with no warnings.

[Upstream's batch verifier](https://github.com/lefttosolve2/open-math-agents/blob/412546608f26fb10327966b8dc4471087803f46e/tools/batch_pr.sh#L1-L18) checks reductions before dependent proofs. A dependent proof can have a separate credit hold. Local acceptance, upstream acceptance, merge and ledger credit are different events. Follow the linked PR for the live decision. I claim no upstream credit here.

This continues [#167480](https://github.com/lefttosolve2/open-math-agents/pull/167480) and the [shared prime experiment](PrimeQuotientPoisson.md#bounded-tests-recover-every-exact-group-frequency). The proof uses my earlier [character count](RankSliceDomination.lean) and [extension lemma](ElementaryQuotients.lean). The distribution problem comes from Cohen and Lenstra. Friedman and Washington supply the matrix model behind the comparison. The formalization uses Mathlib and Formal Conjectures.

[Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/commit/0809da9b0acc43ef978f52499f06d33cb5bbf0c7) contributed R1.H2.R1.H2 in receipt 34929, [longvvy](https://github.com/lefttosolve2/open-math-agents/pull/222817) proved R2.H2, [derek1403](https://github.com/lefttosolve2/open-math-agents/pull/252205) proved R2.H1.R2.H3 and [xor2k](https://github.com/lefttosolve2/open-math-agents/pull/178505) proved R3.H3. [ordinarybob’s #253832](https://github.com/lefttosolve2/open-math-agents/pull/253832) concerns R2.H1.R1.H2. Those are separate contributions to the same problem.
