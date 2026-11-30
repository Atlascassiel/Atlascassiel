# Two cubic residue tests on the same quadratic field

I obtained an unconditional correlation between two tests on the 3-torsion of an imaginary quadratic class group. Restrict to fields in which 19 and 37 both split. Give each field weight equal to the size of its 3-torsion. At each prime separately, the probability that **all** cubic residue tests vanish tends to one half. For the two primes together the lower limiting probability is at least one third. Independence would give one quarter. The probability is over fields weighted as stated. The original problem asks for the unweighted frequency of each fixed Sylow group.

## What is being tested?

Write $K$ for the field and $T=|\mathrm{Cl}(K)[3]|$. A *virtual unit* is an element $\alpha$ of $K^\times$ whose valuations are all multiples of three, taken modulo cubes. The map $(\alpha)=I^3\mapsto[I]$ identifies the virtual units $V$ with $\mathrm{Cl}(K)[3]$ for imaginary $K\ne\mathbb Q(\sqrt{-3})$. Its kernel is the unit group modulo cubes, which is trivial here. Thus $V$ is an $\mathbb F_3$-vector space of size $T$.

Choose one prime above each of 19 and 37. At a chosen prime above $q$, divide $\alpha$ by a cube to make it a local unit. Its residue modulo cubes in $\mathbb F_q^\times$ gives a linear functional on $V$, after choosing an identification of that quotient with $\mathbb F_3$. Call the two functionals $x,y$. A different residue generator changes only the sign. Changing to the conjugate prime also changes at most the sign, because $N(\alpha)$ is a rational cube. The conditions that a functional vanishes or that two nonzero functionals are parallel are independent of these choices.

Let $R_1,R_2,R_{12}$ be the numbers of cubic characters of the ray class groups of conductors $19,37,19\cdot37$ on which conjugation acts by inversion. Include the trivial character. The ordinary class group has $T$ such characters. The ray exact sequence gives

$$R_1=T(1+2\mathbf1_{x=0}),\quad R_2=T(1+2\mathbf1_{y=0}),\quad
R_{12}=T\,\#\{(a,b)\in\mathbb F_3^2:ax+by=0\}.$$

Here is the extension test behind the last equality. A local cubic character of the ray kernel extends to the ray group exactly when it annihilates the intersection of the ray kernel with three times the ray group. This follows by passing to the quotient modulo three and extending a linear functional from a subspace. The intersection modulo triple multiples of the ray kernel is the image of ordinary 3-torsion under the connecting map. For a class $[I]$ with $I^3=(\alpha)$, that map is the residue of $\alpha$ at the ray primes, up to a common sign. Each anti-invariant local character gives one coefficient per split prime. The residues at conjugate primes are inverse modulo cubes, and the factor two from subtracting them is a unit in $\mathbb F_3$. This gives precisely $ax+by=0$. Every admissible restriction has $T$ extensions in the minus eigenspace. Taking that eigenspace is exact because two is invertible modulo three. [Ray class and cubic field correspondence, Varma](https://arxiv.org/abs/1609.02292) · [Ray class sequences and their heuristic, Pagano and Sofos](https://arxiv.org/abs/1710.07587)

Subtracting the cases in which a coefficient vanishes gives the field-by-field identity

$$\frac{R_{12}-R_1-R_2+T}{2}
 =T\left(2\mathbf1_{x=y=0}+\mathbf1_{x,y\ne0\text{ and parallel}}\right).$$

The left side also counts the non-Galois cubic fields of discriminant $D_K(19\cdot37)^2$. A nonzero character of exact conductor $19\cdot37$ and its inverse define the same cubic field. [Varma, Theorem 2.5 and the conductor formula](https://arxiv.org/pdf/1609.02292)

## Why the averages are known

For $a=2,4$ take $E_a:y^2+axy+y=x^3$ with its rational kernel $M=\langle(0,0)\rangle$ of order three. The isogenies $E_a\to E_a/M$ realize the single-prime conditions. At good primes their Kummer image is the unramified subgroup. At their respective bad primes, 19 and 37, a split quadratic twist is locally the original split Tate curve of type $I_1$. Its order-three subgroup lies in the torus. In Tate coordinates the quotient sends $z\bmod t^{\mathbb Z}$ to $z^3\bmod t^{3\mathbb Z}$. The image of the connecting map is the full local group $\mathbb Q_q^\times/\mathbb Q_q^{\times3}$ of size nine. This allows all local cubic characters at that prime. They are at most tamely ramified since $q\ne3$. Restricting from $\mathbb Q$ to $K$ identifies global classes of the sign-twisted kernel with the anti-invariant characters. [Local conditions for these two curves](ModularSelmer.md)

For the two-prime condition start with $E_2\times E_4$. Quotient it by the anti-diagonal copy of $M$ and map the result to $(E_2/M)\times(E_4/M)$. This last isogeny has degree three. Addition identifies its kernel with $M$. Functoriality of the connecting map gives the **sum** of the two local images, so both bad primes are allowed. The diagonal-kernel isogeny from the same two curves realizes the intersection, giving the ordinary characters. The finite local Selmer ratio is the image size divided by the number of local kernel points. It is three at each allowed split bad prime and one elsewhere. The real ratio for an imaginary twist is one. The theorem of Bhargava, Klagsbrun, Lemke Oliver and Shnidman gives mean Selmer size one plus the global ratio. Conditioning on splitting at both primes and on the 2-adic squareclass is permitted. On each 2-adic class the absolute discriminant is a fixed multiple of the squarefree twist parameter.

It follows that the unweighted means of $(T,R_1,R_2,R_{12})$ tend to $(2,4,4,10)$. This uses a first-moment theorem for four fixed isogenies. [Twist-average theorem, Theorem 2.1](https://arxiv.org/pdf/1709.09790)

Normalize the weights $T$ to sum to one at each cutoff. Write $b$ for the resulting probability that $x=y=0$, and $f$ for the probability that $x,y$ are both nonzero and parallel. The single-prime identities give $\Pr(x=0),\Pr(y=0)\to1/2$. The exact-conductor identity gives $2b+f\to1$. By inclusion and exclusion, the probability that both are nonzero is $b+o(1)$. Thus $f\le b+o(1)$, which gives $\liminf b\ge1/3$. Also $b\le\Pr(x=0)$, giving $\limsup b\le1/2$. The argument does not determine a limit for $b$.

## Arithmetic checks

At discriminant $-107$ the virtual-unit space has dimension one. Both functionals are nonzero. The ray counts are $(R_1,R_2,R_{12})=(3,3,9)$ and $T=3$. Direct enumeration gives three cubic fields of discriminant $-107\cdot703^2$.

| Maximum absolute discriminant | Eligible fields | Sum of $T$ | Weight with $x=0$ | Weight with $y=0$ | Weight with both zero | Weight with nonzero parallel tests |
|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 708 | 1,220 | 662 | 632 | 488 | 414 |
| 400,000 | 28,130 | 51,950 | 26,558 | 27,053 | 19,772 | 16,482 |

I verified the class group certificates and the principal ideals that supply the virtual units. I compared the residue calculation with independently constructed ray class groups in every field. Each of the six smallest eligible discriminants also passed a separate enumeration of cubic field polynomials. At $400{,}000$ the sums of $R_1,R_2,R_{12}$ were $105{,}066,106{,}056,271{,}224$. The two remaining nonzero tests were linearly independent with total weight 1,629. [Reproducible PARI check](check-ray-prime-pairs.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex. The ray class correspondence and the Selmer average used here are due to the cited authors.
