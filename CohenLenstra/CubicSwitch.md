# A Fourier transform for switching the cubic modulus

Syxtek (GitHub **Atlascassiel**), with Codex. December 11, 2026.

**The complementary divisor can be used without losing the cubic characters.** Write $abc-v^3=h N\pi$ using the norm of an Eisenstein integer $\pi$. After completing the weight on two coordinate axes, the transform in $(v,\pi,h)$ has the same cubic equation in the dual variables. It conjugates the character. The [averaging argument](CubicSwitchAverage.md) uses this to bound the signed sum for products above $B^{2+\delta}$. Products around $B^2$ remain difficult.

This concerns the [primary sum for order-three planes](DualCubicCount.md#the-four-variable-term), using [Carlo Pagano's parametrization, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). It leaves the [full distribution problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) open. The [Lean file](CubicSwitch.lean) checks five polynomial identities. The finite-field argument and the estimates are written proofs.

## Encoding the local factors

Let $\omega=\exp(2\pi i/3)$ and $\mathcal O=\mathbb Z[\omega]$. Put $N(x+y\omega)=x^2-xy+y^2$ and $\operatorname{Tr}(x+y\omega)=2x-y$. For a prime element $\varpi$ away from 3, the cubic symbol $(u/\varpi)_3$ is zero on multiples and otherwise the cube root of unity reducing to $u^{(N\varpi-1)/3}$. Extend multiplicatively over the factors in the denominator. I normalize primary generators by $\pi\equiv1\bmod 3\mathcal O$.

Use [Friesen, Spearman and Williams, equations (1.1) and (1.2)](https://people.math.carleton.ca/~williams/papers/pdf/141.pdf). Their normalization for prime factors has sign reversed. Negating either argument leaves the symbol unchanged. Thus for rational $a$ coprime to 3 and primary $\pi$ of norm coprime to $a$,
$$
(a/\pi)_3=(\pi/a)_3.
$$
This follows on prime factors with distinct norms. For rational $a$, a common norm in the split case would contradict coprimality. In the primary convention used here, for $\pi=x+y\omega$,
$$
((1-\omega)/\pi)_3=\omega^{(x-1)/3},\qquad
(3/\pi)_3=\omega^{2((x-1)/3+(N\pi-1)/3)}.
$$
The first formula extends from primes since the real-basis coefficient of the product of two elements congruent to one modulo 3 is the sum of their coefficients minus one modulo 9. The second uses $3=-\omega^2(1-\omega)^2$ and $(\omega/\pi)_3=\omega^{(N\pi-1)/3}$. In particular the factor at 3 depends only on $\pi\bmod9$.

Let $g$ be squarefree, all its primes $1\bmod3$, and $(g,ab)=1$. For a unit $u\bmod p$, let $\rho_p(u)$ count its cube roots. Then
$$
\prod_{p\mid g}(\rho_p(b/a)-1)
=\sum_{\substack{\pi\equiv1\bmod3\\N\pi=g}}
(b/\pi)_3\overline{(a/\pi)_3}.
\tag{1}
$$
Indeed at each $p$ the two primes above it give the two nontrivial cubic characters on rational units, and their sum is the centered root count. Unique factorization gives precisely these choices of normalized generators. A squarefree norm prime to 3 cannot contain an inert prime since that prime would contribute its square.

For example $g=91=7\cdot13$, $a=2$, $b=5$. The two local factors are $2,-1$. Among the four summands on the right, two are $\omega$ and two are $\omega^2$. Both answers are $-2$.

## Local definitions

Let $p>3$ and $A_p=\mathcal O/p\mathcal O$. Write $\chi(z)=(z/p)_3$ on its units. It is trivial on rational units. We also allow $\chi$ to be replaced throughout by its conjugate.

* For $p\equiv2\bmod3$, $A_p=\mathbb F_{p^2}$. The character has order three and is trivial on $\mathbb F_p^\times$.
* For $p\equiv1\bmod3$, $A_p=\mathbb F_p\times\mathbb F_p$. In split coordinates $z=(X,Y)$ we have $\chi(z)=\psi(X/Y)$ for one nontrivial cubic character $\psi$ of $\mathbb F_p^\times$. Norm is $XY$ and trace is $X+Y$.

Define $F_\chi(v,z,h)$ to vanish off $v^3+hNz=0$. On the equation take the following values.

| Condition | Value |
|---|---|
| $Nz\ne0$ | $\chi(z)$ |
| Split, $z=(X,0)$ and $Xh\ne0$ | $\psi(h/X)$ |
| Split, $z=(0,Y)$ and $Yh\ne0$ | $\psi(Y/h)$ |
| All other cases | $0$ |

The two axis values are part of the transform. In particular $F_\chi$ is invariant under multiplication of all four scalar coordinates by one nonzero rational scalar. Use $e_p(u)=\exp(2\pi i u/p)$ and the unnormalized Fourier transform
$$
\widehat F_\chi(t,w,s)=
\sum_{v,z,h} F_\chi(v,z,h)
 e_p(tv+\operatorname{Tr}(wz)+sh).
$$
The formula is
$$
\boxed{\displaystyle
\widehat F_\chi(t,w,s)=p^2\overline{F_\chi(-t/3,w,s)} .
}
\tag{2}
$$

## Trace fibers and the elementary cubic

For $n\in\mathbb F_p^\times$, $T\in\mathbb F_p$ one has
$$
\sum_{\substack{Nz=n\\\operatorname{Tr}z=T}}\chi(z)
=\#\{\xi\in\mathbb F_p:\xi^3-3n\xi+nT=0\}-1.
\tag{3}
$$
To check it let $z_1,z_2$ be the roots of $Z^2-TZ+n$ in an algebraic closure. The discriminant of the cubic is $-27n^2(T^2-4n)$.

If $T^2=4n$ there is one scalar element in the trace fiber of weight one. The cubic has two distinct roots. Otherwise $-3$ is a square precisely in the split case, by the quadratic for a primitive cube root. If the two distinct roots $z_1,z_2$ have the wrong splitting type for $A_p$, there are no elements of the trace fiber. The cubic discriminant is then nonsquare. Frobenius permutes the three roots by an odd permutation, since it negates their Vandermonde product. This is a transposition, giving exactly one rational root.

In the remaining case the two elements in the trace fiber are conjugate. Choose $a^3=n z_1$, $b=n/a$, so $b^3=n z_2$. The three choices of $a$ give the three distinct roots $\xi=-(a+b)$ by the [polynomial identity](CubicSwitch.lean). They are distinct since the sum and product determine the unordered pair and the two cubes differ. In the split case they are all rational exactly when $n z_1=z_1^2z_2$ is a cube in $\mathbb F_p$, equivalently $\chi(z)=1$. In the inert case they are rational exactly when $n z_1$ is a cube in $\mathbb F_{p^2}$. Indeed any cube root there has norm $n$, since the cube map on $\mathbb F_p^\times$ is bijective. Its conjugate is $b$. Conversely a rational sum forces Frobenius to exchange $a,b$ in this case. The cube criterion again says $\chi(z)=1$. If the criterion fails there are no rational roots. The two character values sum to $2$ or $-1$, as required.

Sum (3) against $e_p(T)$ to obtain
$$
\sum_{Nz=n}\chi(z)e_p(\operatorname{Tr}z)
=\sum_{\xi\in\mathbb F_p}e_p(3\xi-\xi^3/n).
\tag{4}
$$

## Proof of the transform

First take $Nw\ne0$ and fix $h\ne0$. For $v\ne0$ replace $z$ by $wz$ in the sum, using norm $n=-v^3 Nw/h$ for the new variable. Apply (4) and put $\xi=v j$. Summing over $v\ne0$ gives
$$
\overline{\chi(w)}
\left(p\,e_p\left(\frac{-h t^3}{27Nw}\right)
      -\sum_j e_p(h j^3/Nw)\right).
$$
In the inert case the last sum is zero. In the split case write $w=(A,B')$, and let $G(\psi)=\sum_{u\ne0}\psi(u)e_p(u)$. For nonzero $c$,
$$
\sum_j e_p(cj^3)=\overline{\psi(c)}G(\psi)+\psi(c)G(\bar\psi).
$$
This follows by counting cube roots. The two axis sums at $v=0$ are
$$
\psi(h A)G(\bar\psi)+\overline{\psi(h B')}G(\psi).
$$
They cancel the subtracted term, using $\psi^3=1$.

At $h=0$ we need $\sum_{Nz\ne0}\chi(z)e_p(\operatorname{Tr}(wz))=p\overline{\chi(w)}$. In split coordinates this is $G(\psi)G(\bar\psi)=p$ after scaling. Indeed the product is the squared absolute value since $\psi(-1)=1$, and the ratio substitution in that square gives $p$. In the inert case the nonzero trace-zero elements form one rational line with its origin removed. Their character is one since their squares are rational. Their character sum is $p-1$. Each nonzero trace has the same sum, necessarily $-1$ because the full character sum is zero. Weighting by the additive character gives $p$ again. Now summing in $h$ gives (2) on the unit locus.

If $w=0$, summing against each norm fiber gives zero because the character is nontrivial on the norm-one group. The split axes also have total zero. For a split axis $w=(A,0)$, $A\ne0$, the $h=0$ term vanishes. At $h\ne0$, write $Y=-v^3/(hX)$ for $v\ne0$. The character becomes $\psi(h/X)$ and the $X$ axis supplies the missing $v=0$ term. The $Y$ axis sums to zero. Thus for fixed $h$ the answer is
$$
p\mathbf1_{t=0}\psi(h A)G(\bar\psi).
$$
Summing with $e_p(sh)$ gives zero at $s=0$ and otherwise $p^2\mathbf1_{t=0}\psi(A/s)$. Exchanging the split coordinates and conjugating the character treats the other axis. This completes the proof.

## Integer frequency coordinates

For squarefree $q$ coprime to 6 take a product of the local $F_\chi$, choosing either character at each prime. Chinese remaindering gives (2) with factor $q^2$, since multiplication of every frequency coordinate by the same local unit preserves the answer.

In the integral basis write $z=x+y\omega$ and use ordinary frequencies $(r,k)$ with phase $rx+ky$. Put $W=r-k\omega$ and $w=(1-\omega)W/3$. Then
$$
\operatorname{Tr}(wz)=rx+ky,\qquad Nw=NW/3,\qquad NW=r^2+rk+k^2 .
$$
The support condition in (2) becomes
$$
t^3-9s\,NW\equiv0\bmod q.
$$
These two coordinate identities are checked in Lean. The new norm is nonnegative as an integer, and the transform vanishes at $W=0$ for $q>1$.

## A single character on the ordinary cubic

The next estimate will use one more consequence of (2). Let $d>1$ be squarefree with all primes $1\bmod3$. For any choice of nontrivial cubic characters $\psi_p$ at its primes put
$$
D_d(t,a,b,c)=\prod_{p\mid d}
\mathbf1_{p\nmid ab,\ t^3\equiv abc\bmod p}\,\psi_p(a/b).
$$
Take each factor as zero outside the indicated locus. Here $t$ and $c$ **may** both be zero modulo $p$. For any smooth fixed test function $V$ of compact support on four real coordinates,
$$
\left|\sum_{x\in\mathbb Z^4}V((x-x_0)/T)D_d(x)\right|
\ll_{\epsilon,V} T^{2+\epsilon}\quad (1<d\le T^2).
\tag{5}
$$
The constants are uniform in $x_0$ and the choices of characters, and only a fixed finite number of derivatives of $V$ is needed for fixed $\epsilon$ and fixed support.

Indeed at each prime use split coordinates $z=(a,b)$ and $h=-c$. Subtract the two axes from $F_\chi$. The transform of each axis has absolute value at most $p$ by factoring into two character sums. The full transform is bounded by $p^2$ and supported on $u^3+27ABC=0\bmod p$ for frequencies $(u,A,B,C)$ in the variables $(t,a,b,c)$. The mean is zero by the character sum on units. This gives exactly the bounds used in [the earlier Poisson estimate](CubicResidueFourier.md#cancellation-for-squarefree-moduli), with the same cubic and a bounded change of constants. That argument proves (5) for each individual character. It needs no sum over the other choices.

## Checks

Run **python -I -B check-cubic-switch.py**. The [program](check-cubic-switch.py) represents cube-root sums by pairs of integers in the basis $1,\omega$. It checks (3) by direct root counting. It checks (2) by summing every nonzero scalar multiple of each projective input, giving $p-1$ at zero additive phase and $-1$ otherwise. Homogeneity covers every frequency from one representative per projective class and the origin.

At 5, 7, 11, 13, 17, 19, 23 and 31 this compares 2,378 trace fibers and 60,372 frequencies including the origins. At 7 there are 12 nonzero axis answers among the projective frequencies. Over squarefree norms up to 500 the program also compares 2,504 prime-symbol evaluations and 2,528 instances of (1) including the factor at 3. [Exact output](CubicSwitchCheck.json) · [Lean identities](CubicSwitch.lean) · [Averaging proof](CubicSwitchAverage.md)
