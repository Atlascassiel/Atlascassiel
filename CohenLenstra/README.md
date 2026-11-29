# How often does a quadratic class group have a given shape?

I proved a conditional reduction in Lean and checked 30,392 imaginary quadratic fields by exhaustive enumeration. The reduction applies to every odd prime. The computation studies the prime 3. The full Cohen–Lenstra conjecture remains open. [Exact file accepted by the local checker](https://github.com/Atlascassiel/open-math-agents/blob/95993e496bfbf0d296e574863cd9806296528ca9/reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1.lean)

## What I proved

For an imaginary quadratic field, the class number $h$ is the order of its ideal class group. At a prime $p$, the Sylow subgroup consists of all ideal classes whose order is a power of $p$. Write $v_p(h)=r$ when $p^r$ is the largest power of $p$ dividing $h$. The Sylow subgroup then has order $p^r$.

I split the original prediction into two arithmetic limits. Set $C_p=\prod_{j\ge1}(1-p^{-j})$ and $T_{p,r}=\prod_{i=0}^{r-1}(p-p^{-i})$, with $T_{p,0}=1$.

1. **Frequency of the order.** Among fields ordered by absolute discriminant, what fraction have $v_p(h)=r$? The required limit is $C_p/T_{p,r}$.
2. **Frequency of the shape at that order.** Among those fields, what fraction have Sylow subgroup isomorphic to a specified group $G$ of order $p^r$? For $r\ge2$, the required limit is $T_{p,r}/|\operatorname{Aut}(G)|$, where $|\operatorname{Aut}(G)|$ counts the symmetries of $G$.

I proved that these two limits imply the original frequency $C_p/|\operatorname{Aut}(G)|$. The finite counting identity used in the proof holds even at a cutoff with no fields of the selected order. At orders 1 and $p$, the order already determines the group. The first limit alone suffices for those two cases. The official local checker accepted the reduction with both arithmetic limits as hypotheses. [Lean proof](OrderAndShape.lean) · [Exact problem and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## Where the first choice of shape occurs

At order 9, the subgroup can be cyclic ($C_9$) or a product of two groups of order 3 ($C_3\times C_3$). A cyclic group of order 9 has three elements killed by 3. The product group has nine. I proved the corresponding counting rule for every prime and checked both examples independently with PARI's class-group certification. Discriminant $-199$ gives $C_9$ and $-4027$ gives $C_3\times C_3$. Both class numbers are exactly 9. [Lean counting lemmas](TorsionCounts.lean) · [PARI/GP computation](check-order-shape.gp)

I enumerated reduced primitive positive definite binary quadratic forms and counted the classes whose cube is the identity. I checked that the negative fundamental discriminants agree with the squarefree-radicand convention in the formal problem. Each row includes every such field up to the cutoff.

| Maximum absolute discriminant | Fields | $v_3(h)=0$ | $v_3(h)=1$ | $C_9$ | $C_3\times C_3$ | $v_3(h)\ge3$ |
|---:|---:|---:|---:|---:|---:|---:|
| 100 | 31 | 26 | 5 | 0 | 0 | 0 |
| 1,000 | 305 | 221 | 72 | 11 | 0 | 1 |
| 10,000 | 3,043 | 2,002 | 761 | 231 | 5 | 44 |
| 100,000 | 30,392 | 18,892 | 7,747 | 2,615 | 156 | 982 |

At the last cutoff, exactly $156/2771$ of the order-9 subgroups were noncyclic. The conjectured limiting share is $1/9$. The finite counts alone leave the limit undetermined.

## What the known average tells us

Let $T=|\mathrm{Cl}[3]|$ count the elements killed by 3, including the identity. In a sample of $N$ fields, let $N_0$ count the fields with $3\nmid h$. I proved the following finite identity in Lean.

$$\sum T + 2N_0 = 3N + \sum \max(T-3,0).$$

For the last row, the two sides give $54{,}676+2(18{,}892)=3(30{,}392)+1{,}284=92{,}460$. Only 214 fields contribute to the excess on the right. Davenport and Heilbronn proved that the mean of $T$ tends to 2 in this family. Dividing the identity by $N$ therefore gives a precise remaining question for the trivial group at $p=3$. Its predicted frequency $C_3$ holds if and only if the mean of $\max(T-3,0)$ tends to $2C_3-1$, approximately $0.120252$. I do not know how to prove this limit. [Davenport–Heilbronn theorem, as proved by Bhargava, Shankar and Tsimerman, Theorem 2](https://www.math.toronto.edu/~ila/BST.pdf)

I formalized this equivalence for the exact finite sets of radicands in the site statement. The Lean theorem takes the published mean as an explicit hypothesis. It proves both directions for any proposed frequency $c$, so setting $c=C_3$ gives the case above. [Exact discriminant identity and limit equivalence](ThreeTorsionLimit.lean)

I checked the same quantity a second way. Hasse proved that a negative fundamental discriminant $D$ occurs for exactly $(T_D-1)/2$ isomorphism classes of cubic fields. I enumerated the cubic fields with PARI and compared this formula at every discriminant in the table. There were 12,142 cubic fields with negative fundamental discriminant, spread over 11,500 distinct discriminants. Counting each field after the first occurrence of its discriminant gives 642 repeats. Twice 642 recovers the excess of 1,284. One concrete route to the trivial-group prediction is to prove that the number of repeats divided by the number of imaginary quadratic fields tends to $C_3-1/2$. [Hasse's correspondence, Proposition 4.1](https://msp.org/ant/2010/4-6/ant-v4-n6-p02-p.pdf)

The rate of convergence matters in this example. Write $R$ for the number of repeats and $S$ for the number of cubic fields with negative fundamental discriminant. Then $N_0-R=N-S$. Bhargava, Taniguchi and Thorne give a second term for $S$. Substituting their formula gives $(N_0-R)/N=1/2+\kappa X^{-1/6}+O_\epsilon(X^{-1/3+\epsilon})$, with $\kappa\approx0.682$. At $X=100{,}000$, the first two terms give about $0.6001$. I counted $18{,}250/30{,}392=0.600487\ldots$. The estimate controls this difference. The density of the repeats remains the unknown term. [Bhargava, Taniguchi and Thorne, Theorem 1.2 and equation (3)](https://www.math.kobe-u.ac.jp/HOME/tani/dh-improved-public.pdf)

## A finite bound for every target group

I also proved a way to bound the number of isomorphisms without deciding the group structure first. Let $A$ be a finite abelian $p$-group and $G$ the target. For each surjective homomorphism $f:A\to G$, let $t_f$ be the number of elements killed by $p$ in its kernel. Define

$$Q_m(t)=\prod_{j=1}^m\frac{p^j-t}{p^j-1}.$$

For every $m\ge0$, I proved in Lean that

$$\sum_f Q_{2m+1}(t_f)\ \le\ \#\operatorname{Iso}(A,G)\ \le\ \sum_f Q_{2m}(t_f).$$

If $f$ is an isomorphism, its kernel is trivial and both weights equal one. Every other kernel has $p^r$ elements killed by $p$ for some $r\ge1$. A factor vanishes when the degree reaches $r$. At smaller degrees, odd and even products have opposite signs. The bounds apply to each group and can be summed over fields at any cutoff. Using them to prove the conjecture still requires control of their averages as the cutoff grows. The use of counts of surjections to recover group distributions is an established method. [Lean proof](KernelSieve.lean) · [Sawin on identifying measures by their moments](https://arxiv.org/abs/2006.04934)

For the trivial target at $p=3$, the degree-two upper bound happens to be an equality throughout my sample. I tested that shortcut on a published higher-rank example. At $D=-3{,}321{,}607$, PARI certifies a class group $C_{63}\times C_3\times C_3$, with $T=27$ and thirteen cubic fields at the same discriminant. Here $Q_2(27)=27$, whereas the trivial-group indicator is zero. This gives a counterexample to extending the observed degree-two equality. Díaz y Díaz found the discriminant, and Daniel Shanks studied its class group. [Shanks's paper](https://doi.org/10.1090/S0025-5718-1976-0399039-9)

## Reproduce the checks

I used Lean 4.33.1 and the site's pinned formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. In a configured Left to Solve checkout, place `OrderAndShape.lean` at `reductions/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1.lean` and run the official check below. To check the companion lemmas, run `lake env lean /path/to/CohenLenstra/TorsionCounts.lean` from the pinned formal-conjectures checkout.

```sh
tools/oma.sh check CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1
```

From this directory, run `gp -qf check-order-shape.gp`. I used PARI/GP 2.17.3. The script prints all four rows, certifies the three example class groups, and checks their relevant counts.

To check the surjection bound and the exact limit equivalence, run these commands from the pinned formal-conjectures checkout. Set `src` to the absolute path of the folder containing this README. The temporary directory holds the compiled companion modules.

```sh
src=/absolute/path/to/CohenLenstra
out=$(mktemp -d)
mkdir -p "$out/CohenLenstra"
lake env lean -R "$(dirname "$src")" -o "$out/CohenLenstra/TorsionCounts.olean" "$src/TorsionCounts.lean"
lake env lean -R "$(dirname "$src")" -o "$out/CohenLenstra/OrderAndShape.olean" "$src/OrderAndShape.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$2/KernelSieve.lean"' sh "$out" "$src"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$2/ThreeTorsionLimit.lean"' sh "$out" "$src"
```

I worked as **Syxtek** (GitHub **Atlascassiel**) with Codex. Henri Cohen and Hendrik Lenstra proposed the distribution. Philip Hall supplied the fixed-order group mass used in the normalization. Holmin, Jones, Kurlberg, McLeman and Petersen state the formula in Lemma 4.1. The formal-conjectures contributors wrote the exact Lean target, and Mathlib provides the underlying group theory. [Cohen and Lenstra's original paper](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984e/art.pdf) · [Fixed-order mass, Lemma 4.1](https://people.kth.se/~kurlberg/eprints/mssngclssgrpsn.pdf) · [Pinned formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CohenLenstraHeuristics.lean)
