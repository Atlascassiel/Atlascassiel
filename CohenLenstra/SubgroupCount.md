# How many cyclic subgroups pass the first three congruences?

I next [restricted the count to cubic roots modulo the full determinant](UnitLines.md). That test detects nontrivial 3-torsion for sufficiently large negative fundamental discriminants.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**At a fixed prime power, the three congruences reduce to a sum over coordinate valuations. Each term uses one unit cube test at most.** The formula also covers primes dividing $v$, the primes 2 and 3, and residues with a zero coordinate. For $p\nmid v$ it becomes [a single formula](#when-the-leading-coefficient-is-a-unit).

This is an exact local count for [step 2 of the one-vector test](OneVector.md#the-integer-count). The coordinates come from Carlo Pagano, with Cogentic and Aletheia 2, [Part II, Section 3](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf#page=17). The probability of passing the later tests is unknown. The [second moment at 3](OneVector.md#what-remains-to-be-estimated) and the [full conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open.

[Lean identities](SubgroupCount.lean) · [Independent enumeration](check-subgroup-count.py) · [Exact counts](SubgroupCountCheck.json)

## The local question

Fix $Q=(v,a,b,c)$ with $vabc\ne0$, $M=|abc-v^3|\ne0$ and $q=(a,b,c)$. For cyclic indices $i,j,k$ define
$$
 A_i(n)=q_i n_jn_k-v n_i^2.
$$
For $p^e\parallel M$ and $0\le s\le e$, let $C_p(s)$ count cyclic subgroups of $(\mathbb Z/p^e)^3$ of order $p^{e-s}$ whose generator $n$ satisfies $A_i(n)=0\bmod p^e$ for every $i$. All generators give the same answer by homogeneity.

For $g\mid M$, the number of subgroups of order $M/g$ passing these tests is exactly
$$
 \prod_{p^e\parallel M} C_p(\nu_p(g)).
 \tag{1}
$$
This uses the Chinese remainder theorem and the coprime orders of the local cyclic groups. A tuple that eventually succeeds has $g$ equal to the gcd of its three coordinates by [the content argument](OneVector.md#why-one-vector-suffices). One may exclude $6s>4e+1$ at odd $p$ or $6s>4e+3$ at 2 by fundamentality. The local counts here precede these exclusions.

## Remove the content

Set $h=e-s$ and $l=\max(e-2s,0)$. A generator is $p^s u$ with $u$ primitive modulo $p^h$, up to scalar units. A primitive triple has a unit coordinate. If $l=0$ the congruences are automatic, giving
$$
 C_p(s)=
 \begin{cases}
 1 & h=0,\\
 p^{2(h-1)}(p^2+p+1) & h>0 .
 \end{cases}
 \tag{2}
$$
The second value counts the primitive triples divided by the number of units. If $l>0$, the test on $u$ has modulus $p^l$. Each primitive class modulo units there lifts to $p^{2(h-l)}$ classes at level $h$. Normalize the first unit coordinate to one at both levels and lift the other two independently.

## Count at level l

Write $b_0=\nu_p(v)$, $a_i=\nu_p(q_i)$, $V=v/p^{b_0}$ and $Q_i=q_i/p^{a_i}$. Let $U_t$ be the unit group modulo $p^t$, with $U_0$ trivial. Write $F(t)=|U_t|$, so $F(0)=1$ and $F(t)=(p-1)p^{t-1}$ for $t>0$.

Run over $\lambda_i\in\{0,\ldots,l\}$ with $\min_i\lambda_i=0$. These are the coordinate valuations capped at $l$, so a zero residue has valuation $l$. Discard this choice unless for all $i$
$$
 d_i=\min(l,a_i+\lambda_j+\lambda_k)
     =\min(l,b_0+2\lambda_i).
 \tag{3}
$$
Let $t_i=l-d_i$ and $D_i=V/Q_i\in U_{t_i}$. Relabel the coordinates and their equations so $t_1\ge t_2\ge t_3$.

* Discard the choice unless $D_1D_2D_3=1$ in $U_{t_3}$.
* Put $K$ equal to the number of cube roots of $D_1/D_2$ in $U_{t_2}$. This is 1 at level zero.

Every surviving triple contributes
$$
 \boxed{\displaystyle
 p^{2(h-l)}\,
 \frac{F(l-\lambda_1) F(l-\lambda_2) F(l-\lambda_3)}
      {F(l)}\,
 \frac{K}{F(t_1)F(t_2)}
 }
 \tag{4}
$$
to $C_p(s)$. Sum these contributions. The fractions in (4) count actual residue orbits after multiplication.

### Proof at unequal precisions

Before quotienting by units, a triple with these valuations has $\prod_i F(l-\lambda_i)$ choices. The scalar action is free because a coordinate is a unit. This gives the first fraction. For a uniformly random triple in this part write $u_i=p^{\lambda_i}z_i$ with $z_i$ independent uniform units at level $l$. This prescription also gives the right distribution if the coordinate is zero. Whenever $t_i>0$, (3) implies $t_i\le l-\lambda_j$ for **each** of the three positions $j$. Thus no invisible digit of a unit affects the equations.

The equations become $r_i=z_j z_k/z_i^2=D_i$ in $U_{t_i}$. Their product before reduction is one. Also $r_1/r_2=(z_2/z_1)^3$. The first two equations determine the third at its lower precision if and only if the displayed product test on the $D_i$ holds. Write $y=z_2/z_1$ and $z=z_3/z_1$. These are independent uniform units. The change of variables $(y,z)\mapsto(y,yz)$ is bijective. Hence $r_1=yz$ at precision $t_1$ and $y^3=D_1/D_2$ at precision $t_2$ are independent tests with probabilities $1/F(t_1)$ and $K/F(t_2)$. The result follows after multiplying by the lift count. The [Lean file](SubgroupCount.lean) checks the bijection and identities, including the equivalence under two successive group homomorphisms.

### Computing K

For a unit $d_0$ modulo $p^t$ the number of cube roots is one if $3\nmid F(t)$. Otherwise it is three if $d_0^{F(t)/3}=1$ and zero if that equality fails.

Here are details including the case $p=3$. If the order is coprime to three, a power map inverts cubing. Otherwise, for $p\ne3$ one has $3\mid p-1$. All three roots of $x^3-1$ over the residue field exist because that polynomial divides $x^{p-1}-1$, and each lifts uniquely by its nonzero derivative. The cube image has size $F(t)/3$. All elements in it satisfy the power test by Lagrange's theorem. Reducing the test modulo $p$ bounds its solutions by $(p-1)/3$ residues there, since raising to $p^{t-1}$ acts trivially in the residue field. Their lifts number at most $F(t)/3$.

For $p=3$, $t\ge2$, a cube root of one is $1\bmod3$. For $x\equiv1\bmod3$, $x^3-1=(x-1)(x^2+x+1)$ gains exactly one factor of 3 over $x-1$ when $x\ne1$. Thus the kernel has three elements. The power test is $(d_0^2)^{3^{t-2}}=1\bmod3^t$, equivalent by the same calculation to $d_0^2=1\bmod9$. Exactly one third of the units pass. As before all cubes pass, proving equality.

## When the leading coefficient is a unit

Suppose $p\nmid v$ and $l>0$. Now all $q_i$ are units. In (3) a coordinate of valuation zero forces both others to have valuation zero. Normalize $u_1=1$. The first two equations are $a u_2u_3=v$ and $b u_3=v u_2^2$, so $a u_2^3=b$. The third follows from $abc=v^3\bmod p^l$. Hence
$$
 C_p(s)=p^{2s}\#\{x\bmod p^{e-2s}:a x^3=b\bmod p^{e-2s}\}.
 \tag{5}
$$

**Example.** Take $Q=(1,1,1,82)$, $M=81$. As $s$ runs from 0 to 4, (5) gives 3 and 27, then (2) gives 117, 13 and 1. These are 161 subgroups in total. The fundamental-discriminant bound $6s\le17$ retains only the first three counts, totaling 147. This illustrates the effect of a later test.

For $Q=(3,3,3,6)$ we have $M=27$. Now the leading coefficient is divisible by 3. At $s=0$ all three coordinates of a primitive solution must be units, as one sees after dividing the equations by three. The product requirement then fails modulo 9 since $1\cdot1\cdot(1/2)\ne1\bmod9$. At $s=1$ the equations on the primitive part are automatic modulo 3 and the lift gives $13\cdot9=117$. The full row is $0,117,13,1$.

## Checks and the remaining step

Run `python -I -B check-subgroup-count.py` with assertions enabled. The program needs only the Python standard library. It compares (2)–(4) against a separate enumeration that fixes the first unit coordinate and tests all three original quadratics. It checks (5) by directly enumerating roots when applicable. The [recorded report](SubgroupCountCheck.json) includes four examples.

| Inputs | Cases | Subgroups examined | Passing |
|---|---:|---:|---:|
| $p\nmid v$ | 160 | 78,334 | 1,540 |
| $p\mid v$ | 3,472 | 1,557,616 | 87,447 |

Counts include repeats across parameter choices. Separate tests compared all 849 unit targets in the selected prime power rings with the cube-root rule. The [Lean file](SubgroupCount.lean) compiles with the original import on Lean 4.33.1 at formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The counting proof and the cube-root test are written arguments for review.

The local count does not test whether the global lattice has a short enough vector, whether the shortest residue generates the subgroup, or whether the reconstructed discriminant and row conditions pass. A next comparison is to impose the length and generator conditions on the actual subgroups in (1) before testing the remaining arithmetic. The final [target for subgroups](OneVector.md#what-remains-to-be-estimated) is $324 B^7/\pi^5$ at $R=B$.
