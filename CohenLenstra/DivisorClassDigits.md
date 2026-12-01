# The full third ternary digit from a single sum of cubed divisors

On the fixed-slope four-cubic family, the full 3-Sylow group is $C_3\times C_3$ exactly when

$$
 B(d)=\sum_b\sigma_3\big((d-b^2)/4\big)\equiv9\text{ or }18\pmod{27}.
$$

Here $b$ runs over positive odd integers below $\sqrt d$, and $\sigma_i(m)=\sum_{\ell\mid m}\ell^i$. Every term uses ordinary positive divisors. More generally the residue of $B$ agrees with $h(-3d)/2$ modulo 27 for **every** squarefree $d\equiv13\bmod24$ whose imaginary class group has 3-rank at least two. On the family this rank bound is automatic. At the first field, $d=91837$, the single sum has residue 18. Its limiting residue frequencies remain open. [Family and 46 certified groups](SexticCharacterDigits.md)

## A symmetry that removes two thirds of the traces

For any positive $d\equiv13\bmod24$ write $m_b=(d-b^2)/4$ and $R(m)=\sum_{\ell\mid m}\chi_3(\ell)$, where $\chi_3$ has values $0,1,-1$ on $0,1,2\bmod3$. Set $S=\sum_b R(m_b)$ and $A=\sum_b\sigma_1(m_b)$. For squarefree $d$, the previous quaternionic norm identity gives $S=h(-3d)/2$. In the following two identities $d$ can have square factors.

$$
 S=2\sum_{\substack{c>0\ \mathrm{odd}\\3c<\sqrt d}}
       R\big((d-9c^2)/4\big),\qquad S\equiv4(B-3A)\pmod{27}.
$$

The first formula visits about $\sqrt d/6$ candidates. At $d=91837$ it uses 51 traces in place of 152. They contribute 117 before doubling. [Earlier exact norm identity](SexticCharacterDigits.md#an-exact-sum-over-odd-traces)

To prove the symmetry, sum over all signed odd triples $(b,t,y)$ satisfying $d=b^2+t^2+3y^2$. For fixed positive odd $b$, write $m_b=x^2-xy+y^2$ and $t=2x-y$. The norm argument $m_b$ is odd, so its Eisenstein representatives are nonzero modulo 2 in the field with four elements. The six units move them evenly among its three nonzero residues. Exactly two of those residues have $y$ odd. Of the $6R(m_b)$ representatives, precisely $4R(m_b)$ give an odd pair $(t,y)$. Conversely $x=(t+y)/2$ recovers every such pair.

Including both signs of $b$ gives $8S$ triples. Reduction modulo three shows exactly one of $b,t$ is divisible by three. Swapping $b$ and $t$ bijects the two sets of triples. Thus the traces with $3\mid b$ account for exactly half the weight. Those with $3\nmid b$ account for the other half. [Eisenstein norm weights](SexticCharacterDigits.md#an-exact-sum-over-odd-traces) · [Checked coordinate statement](DivisorClassDigits.lean)

## The congruence modulo 27

If $3\nmid\ell$, write $\ell=\epsilon+3z$ with $\epsilon=\chi_3(\ell)\in\{1,-1\}$. Expansion gives $4\ell^3-3\ell\equiv\epsilon\bmod27$. When $3\mid\ell$, the cube term vanishes modulo 27. Restoring the missing linear terms gives

$$
 R(m)\equiv4\sigma_3(m)-3\sigma_1(m)+9\,{\bf1}_{3\mid m}\sigma_1(m/3)\pmod{27}.
$$

Let $T$ be the sum of the last divisor sums $\sigma_1(m_b/3)$ for $3\mid m_b$. For all $m$, $\sigma_1(m)\equiv R(m)\bmod3$ by reducing each divisor. Also $R(3m)=R(m)$, since $\chi_3$ vanishes on multiples of three. Here $3\mid m_b$ precisely when $3\nmid b$. The trace symmetry then gives $T\equiv S/2\bmod3$. As $A\equiv S\bmod3$, it follows that $T\equiv-A\bmod3$. Substitution into $S\equiv4B-3A+9T\bmod27$ proves the universal congruence.

Two independent characters force $9\mid S$ in the four-cubic family. Hence $9\mid B-3A$ and $4(B-3A)\equiv B-3A\bmod27$. The third ternary digit of the **full** sum is therefore $(B-3A)/9\bmod3$. This also gives a special-value formulation. For squarefree $d$ in this progression, Siegel's formulas give $L(-1,\chi_d)=-2A/5$ and $L(-3,\chi_d)=2B$. On the family,

$$
 h(-3d)\equiv L(-3,\chi_d)+15L(-1,\chi_d)\pmod{27}.
$$

Rational denominators prime to three are inverted in this congruence. The symmetry proof above uses only integer divisor sums. [Siegel's two formulas, Theorem 1.38](https://people.mpim-bonn.mpg.de/zagier/files-restricted/doi/10.1007/978-3-540-74119-0/fulltext.pdf#page=131) · [Earlier interpolation at negative special values](MirrorSpecialValues.md)

## Why the linear divisor sum drops out

Suppose $d$ is squarefree and set $F=\mathbf Q(\sqrt d)$, $K=\mathbf Q(\sqrt{-3d})$. The finite group $K_2(\mathcal O_F)$, called the tame kernel, has the same 3-rank $r$ as $\mathrm{Cl}(K)$. The quadratic mirror comparison at $p=3,k=1$ gives the isomorphism modulo three. In this case 3 ramifies in $K$, so inverting 3 removes at most a class of order two. The local term at 3 in the minus eigenspace vanishes. [Quadratic mirror calculation](MirrorClassGroups.md#two-groups-on-the-mirror) · [Jordan, Klagsbrun, Poonen, Skinner and Zaytman, §§2–4](https://math.mit.edu/~poonen/papers/Kheuristic.pdf) · [Lim, Theorem 4.2](https://arxiv.org/pdf/2210.00168)

For these real quadratic fields, the odd part of the Birch–Tate formula gives $v_3(|K_2(\mathcal O_F)|)=v_3(24\zeta_F(-1))$. The exceptional real discriminants 5 and 8 do not occur. Siegel's formula reads $\zeta_F(-1)=A/30$, so this valuation is $v_3(A)$. A finite abelian group of 3-rank $r$ has order divisible by $3^r$. Therefore $3^r\mid A$. When $r\ge2$, $9\mid A$ and $9\mid S$. The preceding congruence now gives $S\equiv B\bmod27$. Thus on the four-cubic family it suffices to count the discriminants with $9\parallel B(d)$, equivalently $9\parallel L(-3,\chi_d)$. [Browkin, introduction and the odd Birch–Tate formula of Mazur and Wiles](https://www.degruyterbrill.com/document/doi/10.1515/dema-1985-0113/pdf) · [Siegel's formulas](https://people.mpim-bonn.mpg.de/zagier/files-restricted/doi/10.1007/978-3-540-74119-0/fulltext.pdf#page=131)

The 3-rank hypothesis matters. At $d=1957$ the true $S$ is 36, but $B\equiv0\bmod27$ and $A\equiv15\bmod27$. Its 3-rank is one. The formula with both divisor sums still gives $S\equiv9\bmod27$.

There is a single modular form for this test. Write $\theta(q)=\sum_{n\in\mathbf Z}q^{n^2}$ and $E_4(q)=1+240\sum_{m\ge1}\sigma_3(m)q^m$. For these nonsquare $d$, the coefficient of $q^d$ in the weight-$9/2$, level-four form $\theta(q)E_4(q^4)$ is $480B(d)$. The constant term of $E_4$ contributes zero, and the two signs of $b$ give the factor two. On the family this coefficient is divisible by 27. The elementary group occurs precisely when 81 does not divide it. [Zagier on the theta and Eisenstein-series construction](https://www.math.uni-bielefeld.de/chronik/booklets/1972.pdf#page=25)

The size of this particular coefficient is accessible even on the thin family. The functional equation for the even primitive character gives $B(d)/d^{7/2}=3L(4,\chi_d)/(8\pi^4)$. The logarithm of the Euler product for $L(4,\chi_d)$ has a tail bounded uniformly by $O(z^{-3})$ beyond prime $z$. Thus the normalized $B(d)$ has the limiting distribution of $3\prod_p(1-Z_p/p^4)^{-1}/(8\pi^4)$ on the fixed-slope family. Here $Z_p$ are its independent squarefree-conditioned local signs. Fix $z$, apply their joint law, then send $z$ to infinity. Uniform upper and positive lower bounds give convergence of every fixed real moment. The unresolved statistic is the integer coefficient modulo 81. [Zagier's functional equation](https://people.mpim-bonn.mpg.de/zagier/files/scanned/QuadraticToModularFunctions/fulltext.pdf#page=6) · [Local sign law in this family](SexticCharacterDigits.md#counting-the-fields-and-their-local-signs)

## A divisor expansion at every precision

There is also an optimal integer-valued polynomial for evaluating an individual quadratic character. Let $p$ be any odd prime, $\chi_p(x)=(x/p)$ and $k\ge1$. Among rational polynomials taking integer values at nonnegative integers and agreeing with $\chi_p$ there modulo $p^k$, the smallest possible degree is

$$N=(k-1)(p-1)+(p-1)/2.$$

For the proof take forward differences $c_j=\Delta^j\chi_p(0)$ and use the binomial basis $\binom{x}{j}$. Binomial inversion gives $\chi_p(x)=\sum_{j=0}^x c_j\binom{x}{j}$ at each nonnegative integer. By the period $p$,

$$
 \sum_{j\ge0}c_jt^j=
 \frac{\sum_{a=0}^{p-1}\chi_p(a)t^a(1+t)^{p-1-a}}
 {(1+t)^p-t^p}=\frac{Q(t)}{1+pV(t)} .
$$

The usual binomial transform gives the first equality by substituting $t/(1+t)$ into the periodic generating series and dividing by $1+t$. The highest coefficient of $Q$ is $\sum_a\chi_p(a)=0$, so $\deg Q\le p-2$. The polynomial $V$ is monic of degree $p-1$. Modulo $p$ the character equals $x^r$ for $r=(p-1)/2$. Hence $Q\bmod p$ has degree $r$ and leading coefficient $r!$. Expand the reciprocal by the finite geometric series through exponent $k-1$ modulo $p^k$. Every term below that exponent has degree at most $(k-1)(p-1)-1$. In the last term only $Q\bmod p$ matters. Thus $c_j=0\bmod p^k$ for $j>N$, while $c_N\equiv(-p)^{k-1}r!\ne0\bmod p^k$. The truncated binomial polynomial works and any smaller degree would have zero $N$th difference. This specializes the finite-difference approach to this quadratic character. [Clark and Schauz on functional degrees](https://arxiv.org/abs/2201.02763) · [Schauz on integer-valued binomial polynomials for finite groups](https://arxiv.org/abs/2103.16467)

For $p=3$ the period-three recurrence gives $c_0,\ldots,c_5=0,1,-3,6,-9,9$ and $c_{j+6}=-27c_j$. Indeed $c_{j+2}=-3c_{j+1}-3c_j$, since translation on this zero-mean period-three function satisfies $E^2+E+1=0$ and $\Delta=E-1$. Write

$$
 M_j(d)=\sum_b\sum_{\ell\mid m_b}\binom{\ell}{j}.
$$

Then $S\equiv M_1-3M_2+6M_3-9M_4+9M_5\bmod27$. Each $M_j$ counts choices of $j$ distinct integers between 1 and a divisor $\ell$ of $m_b$. Degree five is necessary for a polynomial representing the individual character at **all** integers. The two ordinary moments $A,B$ above suffice after summing over the quadratic traces. For a prime $\ell\ne p$ a polynomial integer-valued on nonnegative integers cannot represent $\chi_p$ modulo $\ell$. For any fixed rational polynomial, choose $a$ large enough to clear the $\ell$-parts of its coefficient denominators in $P(\ell^a)-P(0)$. That difference is then divisible by $\ell$, while $\chi_p(0)=0$ and $\chi_p(\ell^a)=\pm1$.

## Checks and remaining question

The GP script checks the trace symmetry and the congruences for every $d\equiv13\bmod24$ up to 5,000, including nonsquarefree values. For the 191 squarefree values it also checks the ordinary character sum and class number independently. Of these, 21 have $9\mid S$. The first six fields in the certified family provide larger checks covering all three possible full residues. The odd-prime degree checks cover 78 prime-power cases and 11,328 polynomial evaluations. The Lean file checks the cubic congruence at units, the six-step difference recurrence, the mod-three coordinate split, and the two final divisibility implications. [GP verifier](check-divisor-class-digits.gp) · [Lean declarations](DivisorClassDigits.lean) · [Activity draft](DivisorClassDigitsActivity.txt)

The open estimate is the frequency with which $B(d)/9$ is nonzero modulo three in the family, then the distribution in the full discriminant-ordered population. Counting short initial character sums gives a different residue law. Syxtek (GitHub **Atlascassiel**) with Codex. The quadratic-field construction, Gross's norm identity, Siegel's special-value formulas, the quadratic mirror and Birch–Tate results, and the contributors on the original problem supply the inputs credited above. [Verified count and short-sum obstruction](SexticCharacterDigits.md) · [Exact conjecture and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
