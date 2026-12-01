# What arithmetic progression counts can determine about the trivial 3-group

I tested whether the known cubic-field counts could determine the frequency of imaginary quadratic fields with a trivial 3-Sylow group. There is an obstruction even if the predicted surjection means are granted for **any prescribed finite list** of abelian 3-groups. I constructed alternative group assignments on the genuine fundamental discriminants that retain those means, the genuine leading and secondary terms in every fixed arithmetic progression, and the proved major-arc Fourier mass. They give different limiting frequencies for the trivial group. The group assignments are synthetic. Determining which frequency the actual class groups have still requires arithmetic information about them. [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Major-arc theorem and two-cosine test](CubicFourierEnergy.md)

## Two examples with the same three moments

Write $C_n$ for a cyclic group of order $n$. A surjection is a homomorphism onto the entire target. Each probability distribution below gives mean one for the number of surjections onto **each** of $C_3$, $C_3^2$ and $C_9$.

| Assigned group | First distribution | Second distribution |
| --- | ---: | ---: |
| Trivial | $9/16$ | $27/52$ |
| $C_3$ | $1/4$ | $5/16$ |
| $C_9$ | $1/6$ | $1/6$ |
| $C_3^2$ | $1/48$ | $0$ |
| $C_3^3$ | $0$ | $1/624$ |

For a rank-$r$ elementary group put $b=(3^r-1)/2$. It has $2b$ surjections onto $C_3$ and $4b(b-1)$ onto $C_3^2$. Every map from it to $C_9$ has image of order at most three. The group $C_9$ itself contributes two, zero and six surjections to the three respective targets. For example, in the first column the mean for $C_3^2$ is $48/48=1$. The two trivial-group probabilities differ from the conjectured $C_3$-product $\prod_{j\ge1}(1-3^{-j})$, which lies strictly between 0.560 and 0.561. Multiplying seven factors and bounding the remaining product below by $1-\sum_{j>7}3^{-j}$ suffices. [Checked rational identities](ProgressionRearrangements.lean) · [Independent enumeration of all generator images](check-cubic-progression-rearrangements.py)

## Keeping the known arithmetic progression terms

Let $m_d$ be the genuine number of cubic fields of fundamental discriminant $-d$, extended by zero at other integers. Let $f_d$ indicate the fundamental discriminants. For a synthetic abelian 3-group assigned to a field, its mark count $\widetilde m_d$ is $(3^r-1)/2$ where $r$ is its 3-rank. Give other integers zero marks. I obtain

$$
 \sum_{\substack{d\le Z\\d\equiv h\bmod q}}(\widetilde m_d-m_d)
       =O_{q,\epsilon}(Z^{18/23+\epsilon})
       \qquad\text{for every fixed }q,h. \tag{1}
$$

This retains the actual coefficient of $Z^{5/6}$ in each fixed progression, including its dependence on the residue. One assignment works for every fixed progression. The proof below applies to either column of the table and to any finite group distribution with mean mark count $1/2$ and positive probabilities at the trivial group and $C_3$.

Partition positive integers into dyadic intervals $(Y,2Y]$, $Y=2^n$. Let $w=\lfloor\sqrt{\log Y}\rfloor$, $l=\mathrm{lcm}(1,\ldots,\max(1,w))$, and $s=64l\,\mathrm{rad}(l)$. Then $s=Y^{o(1)}$ and every fixed $q$ eventually divides $s$. Split the dyadic interval into consecutive blocks of comparable lengths $H\asymp Y^{19/20}$. Within each block form one cell for each admissible residue modulo $s$. The words *field sites* below mean exactly the integers in that cell with $f_d=1$.

Write $F$ for the number of field sites and $A$ for the sum of their genuine marks. On a prefix of length $u$ of a block starting at $T$, write $F_u,A_u$ for the corresponding totals. The progression estimate from the Fourier argument gives, uniformly in these prefixes and residues,

$$
 F_u=c_h u+O(\sqrt Y),\qquad
 A_u-F_u/2=k_h\big((T+u)^{5/6}-T^{5/6}\big)+O(E),
 \quad E\ll_\epsilon Y^{18/23+\epsilon}s^{20/23+\epsilon}.
$$

Here $c_h\asymp1/s$ and $k_h\ll_\epsilon s^{2/3+\epsilon}$. In particular $F\asymp H/s$ and $A/F=1/2+O_\epsilon(Y^{-1/6+\epsilon})$. The progression error divided by $F$ has exponent $18/23-19/20=-77/460<-1/6$. [Uniform estimate, local factors and hypotheses](CubicFourierEnergy.md#why-centering-cancels-the-main-term-near-small-rationals) · [Taniguchi and Thorne, Theorem 6.5](https://arxiv.org/pdf/1102.2914)

Fix one of the finite distributions $\nu$. For each group $G$ in its support other than the trivial group and $C_3$, put $\lfloor F\nu(G)\rfloor$ copies of $G$ in the cell. Fill enough sites with $C_3$ to bring the total number of marks to exactly $A$. Fill every remaining site with the trivial group. The two fill counts equal $F\nu(C_3)+(A-F/2)+O_\nu(1)$ and $F\nu(1)-(A-F/2)+O_\nu(1)$, respectively. They are nonnegative for all sufficiently large $Y$. On the finitely many earlier intervals keep the genuine groups. Randomly permute the assigned groups among the sites in each cell, independently from cell to cell.

Every complete cell preserves $A$ exactly. Each field site in it has expected mark count $\lambda=A/F$. To compare $\lambda F_u$ with $A_u$ on a prefix, write $\Delta_u=(T+u)^{5/6}-T^{5/6}$. The two progression errors cost $O(E)$ because $0\le F_u/F\le1$. For the secondary term use

$$
 \left|\Delta_u-\frac{F_u}{F}\Delta_H\right|
 \ll H^2Y^{-7/6}+\frac{\sqrt Y}{c_hH}\,H Y^{-1/6}.
$$

The first term bounds linear interpolation of $t^{5/6}$ by its second derivative. The second bounds the change from $u/H$ to $F_u/F$. The exponent of the first term is $11/15<18/23$ and the second is $O(sY^{1/3})$. Multiplication by $|k_h|$ and summation over at most $s$ classes cost $Y^{o(1)}$. Once $q\mid s$, the completed blocks contribute zero to the difference in (1). This proves (1) in expectation, to the stated precision.

For the actual permutations, expose the group at each site in turn. Interchanging two unrevealed labels changes any real sum with coefficients of magnitude at most one by at most twice the largest mark. Coupling two choices by that swap gives the same bound for each martingale difference. At most $O(Z)$ sites in cells intersecting $[1,Z]$ need exposure. Azuma's inequality gives deviation $O_\nu(\sqrt{Z\log Z})$ except with probability $O_\nu(Z^{-5})$ for each specified sum, on choosing the constant sufficiently large. A union bound handles all $O(Z^2)$ residue classes with moduli up to $Z$. Borel–Cantelli then gives almost surely the required bound for all sufficiently large integer endpoints. This proves existence in (1). The empirical group proportions tend to $\nu$ over all fields, since the uniform cell error is $O_\nu(|A/F-1/2|+1/F)$ and boundary blocks occupy $o(Y)$ sites. [Azuma's concentration inequality](https://doi.org/10.2748/tmj/1178243286)

## Keeping the major-arc mass

For the same permutations, apply the concentration bound to the real and imaginary parts of the $X$ Fourier coefficients on each $(X,2X]$. The finite union over these frequencies still gives summable failure probabilities. The random fluctuations therefore contribute $O_\nu(|\mathcal A|\log X)$ energy on the major arcs of the preceding report. The deterministic mean centered at $f_d/2$ is pointwise $O_\epsilon(X^{-1/6+\epsilon})$. By Parseval it contributes $O_\epsilon(X^{2/3+\epsilon})$ energy even on the full mesh. Since $|\mathcal A|\ll X^{5/64}$, the centered major-arc energy of the synthetic marks is $O_\epsilon(X^{2/3+\epsilon})$. The field indicator is identical. Its minor-arc bound from the preceding report now gives the same leading uncentered major mass $N_X/4+o(X)$. [Arc definitions, normalization and the fundamental-discriminant estimate](CubicFourierEnergy.md)

Thus the two columns above both have the conjectured two-generator mean, the actual progression terms through the secondary term, and the proved major mass. Their two-cosine limits for positive 3-rank are $(3/\pi^2)(1-9/16)$ and $(3/\pi^2)(1-27/52)$. A proof for the real fields must use further information about their joint cubic counts or the structure of their class groups.

## Any prescribed finite list of surjection targets

Start with the abstract Cohen–Lenstra probability distribution on finite abelian 3-groups. Every group has positive weight and the expected number of surjections to each finite abelian 3-group is one. These are properties of the probability model. One way to verify the mean is to sort the surjections by kernel $K$. The extension count introduces the ratio $|\operatorname{Ext}^1(H,K)|/|\operatorname{Hom}(H,K)|=1$, by decomposing $H$ into cyclic groups. The remaining sum of inverse automorphism orders is the normalization of the model. [Abelian extensions and the finite-group calculation](https://github.com/lefttosolve2/open-math-agents/pull/161862) · [Wood on surjection moments and uniqueness](https://people.math.harvard.edu/~mmwood/Publications/ICM3.pdf)

For the prescribed targets $H_i$ use the finite vector $v(G)=(1,m(G),(\#\mathrm{Sur}(G,H_i))_i)$. Choose a finite basis of its real span from among the vectors $v(G)$. Truncate the model to an increasing finite set containing these basis groups. The lost expectation vector tends to zero by integrability of each coordinate. Add it back as a linear combination of the basis vectors. Its coefficients tend to zero, so the corrected basis probabilities stay positive. The mass coordinate gives total probability one. This gives a finite distribution with exactly the desired moments. We can require any finitely many additional groups to have positive mass by including them before truncation.

Let $K\ge1$ exceed or equal the largest rank of an elementary target on the list. Include $E_r=C_3^r$ for $0\le r\le K+1$. At these groups an elementary target $C_3^k$ has surjection count $\prod_{j=0}^{k-1}(3^r-3^j)$, a polynomial of degree $k$ in $x_r=3^r$. Every target with exponent greater than three has zero surjections from $E_r$. The mass and mark coordinates have degrees zero and one. Put

$$
 h_r=\left(\prod_{\substack{0\le j\le K+1\\j\ne r}}(x_r-x_j)\right)^{-1}.
$$

Lagrange interpolation gives $\sum_r h_rP(x_r)=0$ for each polynomial of degree at most $K$, by comparing the coefficient of $x^{K+1}$. Adding and subtracting a sufficiently small multiple of these $h_r$ to the masses at the $E_r$ gives two positive distributions on their supports, with exactly the same prescribed moment vector. Their trivial masses differ since $h_0\ne0$. Both have mean mark count $1/2$ and positive weights at $1,C_3$, so the cell construction applies. This proves the finite-list obstruction. The number and size of the targets are fixed before constructing the two examples. The merged reduction asks for means for **all** targets. [Registered reduction and credit](https://lefttosolve.com/api/ledger?pr=116897)

## A finite replay with genuine inputs

The interval $65{,}536<d\le131{,}072$ has 19,905 fields, 8,298 genuine marks and 2,004 genuine ordered pairs. I preserved the genuine mark total in each of 96 nonempty cells obtained from four contiguous blocks and residues modulo 64. Packing marks one per site gives **zero** ordered pairs. Packing in groups of four with single leftovers gives **24,444** ordered pairs. The total in every residue modulo 64 is identical, so the 64 Fourier values at $a/64$ agree exactly. For comparison, the true count of fields with a mark is 7,797, against 8,298 and 2,187 in these two synthetic assignments.

The code also tests the calibrated columns by enumerating all generator images for each of the three targets, and checks the interpolation identities with exact fractions for $K=1$ through 8. Across four intervals genuine coefficient inputs agreed with independent Gauss composition in 26,446 fields. The checks cover the finite construction. The progression estimates and stochastic existence argument are written proofs. Five finite identities passed Lean 4.33.1 and its axiom audit. [Lean source](ProgressionRearrangements.lean) · [Python verification](check-cubic-progression-rearrangements.py) · [Independent PARI input](check-cubic-fourier-classes.gp)

~~~sh
gp -qf check-cubic-fourier-classes.gp > fourier-classes.txt
python3 -B check-cubic-progression-rearrangements.py fourier-classes.txt
~~~
