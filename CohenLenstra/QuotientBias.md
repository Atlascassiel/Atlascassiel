# Fixing the cubic quotient can leave a bias

I next [bounded the absolute contribution of the two frequency tails](TightLattice.md#consequences-for-the-signed-sum) for both terms in (3), with fixed cutoffs.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**Even a complete set of allowed frequencies modulo 12 can have a nonzero signed sum when the quotient is fixed modulo 12.** For determinant 11 one class has 216 frequencies whose raw weights add to $-144$. I find an explicit formula for the bias and a way to separate it from irregular sampling.

This concerns the $k=d=1$ part of the [shorter signed count (6)](ShortPeriods.md#the-new-period) for the second moment at 3, following the parametrization in [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). [Five Lean results](QuotientBias.lean) prove the finite projection at 3. The calculation at 2 and the test of the arithmetic criterion are [exhaustive integer checks](check-quotient-bias.py). I verified [Activity #2464886](https://lefttosolve.com/api/desk/board?problem=CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture&since=2463393) under Atlascassiel. The weighted asymptotic and [the full law](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) remain open.

## The finite sum

Take any integers $Q=(v,a,b,c)$ with $T=abc$, $m=T-v^3$ and $(m,6)=1$. Put
$$
 C(w)=ax^3+by^3+cz^3-3vxyz,\qquad w=(x,y,z).
$$
At 2 and 3 use the [original indicators](TernaryMark.md#inputs-and-local-rule) $P_2(n),P_3(n)$ and their **raw** transforms
$$
 V_p(w)=\sum_{n\bmod L_p} P_p(n)\exp(2\pi i\, n\cdot w/L_p),
 \qquad L_2=4,\quad L_3=3 .
$$
The sum ranges over triples. Write $\mathcal F_j(Q)$ for all $w\bmod12$ satisfying $C(w)\equiv mj\bmod12$. Define
$$
 I(Q)=\mathbf1_{\text{exactly two of }a,b,c\text{ are even}}\,
       \mathbf1_{3\parallel T(1+2T^2-3vT)}.
$$
If $c_{12}$ denotes the Ramanujan sum over the units modulo 12, I get
$$
 \boxed{\sum_{w\in\mathcal F_j(Q)} V_2(w)V_3(w)=-72\,c_{12}(j)\, I(Q).}
\tag{1}
$$
Here $c_{12}(j)=12[12\mid j]-6[6\mid j]-4[4\mid j]+2[2\mid j]$, with brackets denoting indicators. The sum of (1) over the twelve classes vanishes. A single class can contribute either sign. The formula needs neither a size limit nor squarefreeness of $m$.

## The projection at 3

Work over $\mathbb F_3$ and put $q=(a,b,c)$. Since $w_i^3=w_i$ and $3=0$ in the field, the constraint is the linear equation $q\cdot w=mj$. Write $\chi(x)=3[x=0]-1$. The indicator $P_3$ is even and $P_3(0)=0$. Pairing opposite terms gives $2V_3(w)=\sum_n P_3(n)\chi(n\cdot w)$.

Here is the projection argument in [Lean](QuotientBias.lean). For any two field elements,
$$
 3[x=0]\chi(y)=\chi(y)+\chi(x+y)+\chi(x-y).
$$
Take $x=q\cdot w-mj$ and $y=n\cdot w$ with $n\ne0$. Sum over all 27 triples $w$. A nonconstant linear form takes each value equally often. The first term therefore has sum zero. Each of the last two has sum zero except when its coefficient vanishes. After dividing by three,
$$
 \sum_{w:\ q\cdot w=mj}\chi(n\cdot w)
 =9\chi(j)\big([n=q]+[n=-q]\big),
$$
since $m$ is a unit. Multiply by $P_3(n)$, sum over $n$, and divide by two. This gives
$$
 \boxed{\sum_{w\bmod3:\ C(w)=mj}V_3(w)
   =9(3[3\mid j]-1)P_3(q).}
\tag{2}
$$
It also holds at $q=0$ since $P_3(0)=0$. The Lean result **project** works for any integer weight vanishing at zero and taking equal values at $q$ and $-q$. Its variable $t$ is the additive offset $-mj$ and its answer is twice (2).

### The remaining test uses only two numbers

I get $P_3(q)=[3\parallel T(1+2T^2-3vT)]$. To see this, evaluate the [integer numerators](PrimeProjections.md#the-exact-difference) at $n=(a,b,c)$. Then
$$
 g=T(a^2+b^2+c^2-3v^2),\qquad
 F=g^2-4m T\big((ab)^2+(ac)^2+(bc)^2-3vT\big).
$$
In all cases $3\mid g$. If $T$ is a unit, each square $a^2,b^2,c^2$ is one modulo 3. Expanding the three pair products modulo 9 gives $(ab)^2+(ac)^2+(bc)^2\equiv1+2T^2$. If $3\parallel T$ exactly one pair product is a unit and the same congruence holds modulo 3, enough after multiplication by $T$. If $9\mid T$ both products with $T$ vanish modulo 9. Hence
$$
 F\equiv-4mT(1+2T^2-3vT)\pmod9 .
$$
The right side is divisible by 3. The original test requires $9\nmid F$. If $T$ is a unit, each $Y_i=(T-vq_i^2)/m$ is a unit since $m\equiv T-v\bmod3$. If $3\parallel T$, then $v$ is a unit and only the row with $3\mid q_i$ has nonunit norm, of valuation exactly one. The row rules thus impose no further condition in either surviving case.

## The factor at 2

It suffices to use $Q,n\bmod4$. The odd determinant makes all denominators units. If $g$ is odd then $D=F/m^4$ is one modulo 4. If $g$ is even, $g^2\bmod16$ is fixed by $g\bmod4$ and the other part of $F$ has coefficient 4. Since $m^4\equiv1\bmod16$, the test $D\bmod16\in\{8,12\}$ is determined. The norm rules use at most modulus 4.

The finite calculation uses 128 choices of $Q\bmod4$ with odd determinant. For each one, evaluate $P_2(n)$ on all 64 triples. At each $w$ sum those weights times $(1,0,-1,0)$ indexed by $n\cdot w\bmod4$. This gives $V_2(w)$ exactly by evenness. Add it to the entry $j=m C(w)\bmod4$, since $m^{-1}=m\bmod4$. The [complete output](QuotientBiasCheck.json) gives

| Number of even rows among $a,b,c$ | Number of $Q$ | Sums in classes $j=0,1,2,3\bmod4$ |
|---:|---:|---|
| 0 | 16 | $0,\ 0,\ 0,\ 0$ |
| 1 | 48 | $0,\ 0,\ 0,\ 0$ |
| 2 | 48 | $-16,\ 0,\ 16,\ 0$ |
| 3 | 16 | $0,\ 0,\ 0,\ 0$ |

In the two-even case let $r_2$ count the entries of $(a,b,c)$ congruent to 2 modulo 4. The corresponding numbers of frequencies are
$$
 N_2(Q,j)=(32-8r_2,\ 12,\ 8+8r_2,\ 12)_{j\bmod4}.
$$
The Chinese remainder theorem makes the sum in (1) the product of the two local sums. Multiply the third row by (2) when $I(Q)=1$. This gives $-72 c_{12}(j)$. In all other cases one of the two sums vanishes.

## Determinant 11

Take $Q=(1,1,2,6)$. We have $I(Q)=1$, $m=11$ and $r_2=2$. For $j\equiv2\bmod12$ there are $24\cdot9=216$ residues. Their sum is $16\cdot(-9)=-144$. Thus their mean raw weight is $-2/3$.

The unique allowed line modulo 11 is generated by $(1,7,8)$. The following frequencies are each perpendicular to this line, and each gives an integer $j=C(w)/m$ in the same residue class.

| $w$ | $j$ | $V_2(w)V_3(w)$ |
|---|---:|---:|
| $(-1,-5,-1)$ | $-22$ | $12$ |
| $(3,-1,-5)$ | $-70$ | $-12$ |
| $(2,1,3)$ | $14$ | $0$ |

The example checks local arithmetic. It omits the real transform and the large-height cuts. The 216 residues in the complete sum are distinct residues modulo 12, without imposing a particular integer representative or a further restriction modulo 11.

## What to estimate next

For $k=d=1$ in [the actual signed sum](ShortPeriods.md#the-new-period), let $W(Q,w)$ include all weights **except** $V_2(w)V_3(w)$, including the factor $1/(4^3 3^3)$, the real transform, the normalization and the line counts. A nonzero summand has $j=C(w)/m\in\mathbb Z$. Use a fixed $Q$ and for $t\bmod12$ set
$$
 M_t(Q)=\sum_{w:\ j\equiv t\bmod12} W(Q,w),\qquad
 b_t(Q)=\frac{-72c_{12}(t)I(Q)}{|\mathcal F_t(Q)|}.
$$
Use zero for an empty class and omit $w=0$ throughout. The exact decomposition is
$$
 \sum_w W(Q,w)V_2(w)V_3(w)
 =
 \sum_t\sum_{w:\ j\equiv t}
 W(Q,w)\big(V_2(w)V_3(w)-b_t(Q)\big)
 +\sum_t b_t(Q) M_t(Q).
\tag{3}
$$
For $I(Q)=1$ the linear form modulo 3 is nonzero, so $|\mathcal F_t(Q)|=9N_2(Q,t)$. Thus the last term equals
$$
 -16\sum_{s\in\{0,2\}}
 \frac{(-1)^{s/2}}{N_2(Q,s)}
 \left(3\sum_{\substack{t\bmod12\\t\equiv s\bmod4\\3\mid t}} M_t(Q)
       -\sum_{\substack{t\bmod12\\t\equiv s\bmod4}} M_t(Q)\right).
\tag{4}
$$
It vanishes for $I(Q)=0$. This identifies a second way a bias can arise. Even if the first term of (3) cancels because the allowed residues receive equal weight within each class, (4) still measures the excess of quotients divisible by 3 at fixed even class modulo 4. An estimate of both terms after summing over $Q$ would suffice here. They could also cancel against each other. No such asymptotic follows from the local table.

## Reproduction

[Program](check-quotient-bias.py) · [Exact output](QuotientBiasCheck.json) · [Activity text](QuotientBiasActivity.txt)

Run with the adjacent [integer indicator](check-ternary-mark.py) and the Python standard library.

~~~text
python -I -B check-quotient-bias.py
~~~

The test evaluates 8,192 transforms at 2 and 118,098 at 3. It combines the local tables with multiplicities, covering all 559,872 coefficient classes modulo 36 with $(m,6)=1$. Of 6,718,464 quotient and coefficient classes, exactly 622,080 give nonzero sums. For the example it also computes the transform directly on triples modulo 12. Averaging the four unit multiples of the phase gives $c_{12}(n\cdot w)/4$ since unit scaling preserves the accepted set. This independent calculation uses 504 accepted points and all 1,728 frequency residues.
