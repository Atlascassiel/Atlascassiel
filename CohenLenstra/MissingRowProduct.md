# The two missing rows at the next digit

I next [recovered the signed error from two intervals away from the prescribed line](SlopePencils.md#statement-and-coordinates).

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**One congruence tests both missing rows, and the next digit of their joint equation has the same number of possibilities for every admissible first digit.** This is a local calculation. The weights and the integer size restrictions are still essential to the [signed comparison at 3](ShortSlopeLists.md#one-step-shared-by-all-primary-tuples). The predicted second moment 6 and the [full Cohen–Lenstra conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open.

## Why the mean cannot finish the proof alone

Take any prime $p>3$. Consider the artificial function on the nonzero residues
$$
f(1)=2,\qquad f(j)=\frac{p-3}{p-2}\quad(j\ne1).
$$
Its mean is exactly 1 and it is bounded by 2. On every set of $m$ distinct units containing 1, its mean differs from 1 by
$$
\frac{p-1-m}{(p-2)m}.
$$
Thus every growing list can give an accurate mean while its first entry stays off by one. This is a counterexample to an inference from short-list estimates alone. It says nothing against the conjecture. The next test uses equations of the actual points.

## One integer test for both rows

Use [the chosen row and coordinates](OneConic.md#the-box-and-the-selected-equation) and write $r=dp$ with $p\nmid d$, $p\equiv2\bmod3$. Put $n=(x,y,z)$ and
$$
abc-v^3=sdp,\qquad
U=\frac{a y z-v x^2}{dp},\quad
V=\frac{b x z-v y^2}{d},\quad
W=\frac{c x y-v z^2}{d}.
$$
These variables are integers. At every prime of $d$ we use actual lines, so all three numerator equations hold there, even at zero residues. At $p$ we impose the first row. A zero vector at $p$ is common to all choices and cancels in the difference. For a nonzero point on a selected unit line, $a,b,c,v,x,y,z$ are all units modulo $p$.

Write $j=a y^3/(b x^3)\bmod p$. As in [the cubic parameter calculation](ConicDirections.md#one-integer-for-the-two-missing-equations), the first equation and $abc=v^3\bmod p$ imply
$$
\frac{b x z}{v y^2}=\frac1j,\qquad
\frac{c x y}{v z^2}=j,\qquad
dV=v y^2(1/j-1),\qquad dW=v z^2(j-1)\pmod p.
\tag{1}
$$
In particular
$$
j=1\quad\Longleftrightarrow\quad p\mid W
\quad\Longleftrightarrow\quad p\mid V.
$$
If a list entry is $j=1+n'\alpha\ne0$, its test is simply $dW\equiv n'\alpha v z^2\bmod p$. All the conditions at $d$ stay in force.

## An exact equation and its first lift

The integer definitions give
$$
\boxed{a\big(v y^2 W+v z^2 V+d V W\big)=p y z(s x^2-v^2 U).}
\tag{2}
$$
Indeed multiply $(v y^2+dV)(v z^2+dW)=bc x^2 y z$ by $a$, use $abc=v^3+sdp$ and $a y z=v x^2+dpU$, then cancel $d$. See [missing_row_product](MissingRowProduct.lean). This identity is a consequence of the integer definitions. We retain them when counting.

For a proposed unit $j$ take least nonnegative representatives $V_0,W_0$ from (1). Write
$$
V=V_0+p i,\quad W=W_0+p k,\qquad
C=\frac{p y z(s x^2-v^2U)-a(v y^2 W_0+v z^2 V_0+d V_0 W_0)}{p}.
$$
Here $C$ is integral since $(1+d V_0/(v y^2))(1+d W_0/(v z^2))=1\bmod p$. By [first_lift](MissingRowProduct.lean), (2) becomes
$$
\boxed{a\big((v z^2+dW_0)i+(v y^2+d V_0)k+dp i k\big)=C.}
\tag{3}
$$
Modulo $p$ the coefficients inside the parentheses are $v z^2 j$ and $v y^2/j$. Both are units, so there are exactly $p$ pairs $(i,k)\bmod p$ satisfying **this equation alone**, one for each $i$. This holds also at $j=1$, where $V_0=W_0=0$. In fact for every $e\ge1$ the same count is $p^e$ modulo $p^e$. After fixing $i$, the coefficient of $k$ is $a(v y^2+dV_0+dp i)$, still a unit.

### Worked example

Take $p=5,d=7,v=a=b=s=x=1,c=36,y=22,z=8$. Then $abc-v^3=35$ and $(U,V,W)=(5,-68,104)$. The first row holds and the vector is on the actual line at 7. At 5 we have $j=3$, giving $(V_0,W_0)=(2,4)$ and $(i,k)=(-14,20)$. Equation (3) reads
$$
92(-14)+498(20)+35(-14)(20)=-1128.
$$
This is a replacement point, with neither missing row satisfied at 5. Modulo 5 the equation is $2i+3k=2$, giving five pairs.

## What constrains the integer count

There is a direct obstruction to averaging by fixing $a,v,x,y,z,d,p,s$ and varying $b$ alone. Consider the part with $\gcd(xyz,d)=1$. The actual equations at $d$ force
$$
b\equiv v y^2(xz)^{-1}\bmod d .
$$
Since $d\asymp B^3/p$, $p\le B^{1/100}$ and $|b|\ll B$, this allows at most one integer $b$ in the box for large $B$. The determinant equation then fixes $c$. In particular the uniform count for (3) modulo a power does not yield uniform counts in the original boxes. The nonunit part at $d$ also remains in the sum.

A next test is to keep $a,v,d,p,s$ fixed while summing over the point variables and both coefficients $b,c$ together, with $bc=(v^3+sdp)/a$. Track the distribution of $dW/(v z^2)\bmod p$ in (1), including the original weights and line conditions. The missing estimate compares its mass at zero with its average over the shifted residues. No conclusion about that comparison follows from (2) or (3) alone.

## Checks

[Two Lean identities](MissingRowProduct.lean) · [Program](check-missing-row-product.py) · [Recorded output](MissingRowProductCheck.json) · [Unposted draft](MissingRowProductActivity.txt)

Run **python -I -B check-missing-row-product.py**. The program checks the polynomial identity on all 823,543 seven-tuples in $[-3,3]^7$. It checks the artificial function on 24,856 progressions, then uses $d=7$ and ten primes to construct 53,748 unit cases by the Chinese remainder theorem. Of these 1,287 use the prescribed parameter and 52,461 use another one. The checks include (1), (2), (3) and both unit coefficients modulo $p$. For the worked example the test counts all five solutions modulo 5 and all 25 solutions modulo 25. These finite examples test the equations without assuming the large-box conditions.

The original integer parametrization comes from [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). See [the integer reconstruction](RankTwoReconstruction.md#the-integer-test) for the earlier derivation and conventions.
