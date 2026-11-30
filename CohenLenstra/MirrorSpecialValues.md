# Recovering the class number from negative values of the mirror character

I recovered the entire class number of an imaginary quadratic field from finitely many negative special values of one other quadratic character. When the chosen prime splits, the formula also uses one principal ideal power in the original field. It works in that case even though the ordinary interpolated value at zero vanishes. I used an independent upper bound to decide when the reconstructed integer was exact. The result agreed with certified class numbers in all 545 field–prime pairs through absolute discriminant 600.

This gives a finite calculation for the order statistic in the first upstream reduction. Its distribution over the fields remains open. Two groups of order nine illustrate the need for a separate test of the group structure. [Upstream order and shape reduction](https://github.com/lefttosolve2/open-math-agents/pull/112349) · [PARI program](check-mirror-special-values.gp)

## The two quadratic fields

Fix a negative fundamental discriminant $D<-4$ and an odd prime $p$. Put $p^*=(-1)^{(p-1)/2}p$ and let $F$ be the fundamental discriminant of $\mathbf Q(\sqrt{p^*D})$. Exclude $D=p^*$, so the mirror character $\chi_F$ is nontrivial. Write $h=h(D)$ and $\chi_D(a)=(D/a)$ for the quadratic character. Write $v_p$ for the exponent of $p$ in a number, normalized by $v_p(p)=1$.

At precision $k\ge1$ take $i=(p-1)p^{k-1}/2$. The exact rational value satisfies
\[
 L(-i,\chi_F)\equiv(1-\chi_D(p))h\pmod{p^k}.
\]
Thus the multiplier is two when $p$ is inert, one when it ramifies, and zero when it splits. To cover the split case choose a prime ideal $\mathfrak p$ above $p$. Let $n$ be its order in the class group, choose $(\alpha)=\mathfrak p^n$, and let $u$ be the image of $\alpha$ at the other place above $p$, where it is a unit. Then
\[
 -L(-i,\chi_F)/i\equiv 2(h/n)\log_p u\pmod{p^{k+1}}.
\]
In particular, with $v=v_p(\log_p u)$ the number $-n L(-i,\chi_F)/(2i\log_p u)$ recovers $h$ modulo $p^{k+1+v_p(n)-v}$ whenever that exponent is positive.

For the proof use the integral Iwasawa power series $f$ for the even character $\chi_D\omega$, where $\omega$ is the Teichmüller character. In the coordinate $T=(1+p)^s-1$ one has $L_p(s,\chi_D\omega)=f(T)$ with coefficients in $\mathbf Z_p$. The character is of the first kind with a nontrivial prime-to-$p$ component under the stated exclusion. At $s=0$ interpolation gives $f(0)=(1-\chi_D(p))h$. At $s=-i$ it gives $(1-\chi_F(p)p^i)L(-i,\chi_F)$ because $\omega^{i}$ is the quadratic character at $p$. Here $v_p(T)=k$, $i\ge k$, and the Euler factor is a unit. These statements prove the first congruence. [Knospe, equations (1.1)–(1.2)](https://doi.org/10.1007/s40993-026-00762-x) · [Knospe and Washington's construction by measures](https://doi.org/10.1007/s12188-021-00244-0)

In the split case $\chi_F(p)=0$ and $f(0)=0$. Put $L=\log_p(1+p)$, so $v_p(L)=1$. The expansion $T=\exp(sL)-1$ gives $T/s\equiv L\bmod p^{k+1}$ at $s=-i$. The nonlinear terms of $f(T)/s$ after its linear term also lie in $p^{k+1}\mathbf Z_p$. The derivative at zero is $f'(0)L=2(h/n)\log_p u$ by the imaginary quadratic Gross–Koblitz formula, using that this field has two roots of unity. The choice of generator up to sign leaves its logarithm unchanged. The logarithm is nonzero because $\alpha$ is not a root of unity. In fact $v\le n(p-1)+2$. To see this, $v=v_p(u^{p-1}-1)$ and the nonzero integer norm of $\alpha^{p-1}-1$ has absolute value at most $(p^{n(p-1)/2}+1)^2$. [Gross and Dasgupta, §§2–3, including the choice of unit place](https://sites.math.duke.edu/~dasgupta/papers/Gross.pdf)

## Many small exponents replace one large exponent

For $N\ge1$ put $i_j=(p-1)(2j+1)/2$ for $0\le j<N$. Define
\[
 t_j=(1+p)^{-i_j}-1,\qquad
 V_j=(1-\chi_F(p)p^{i_j})L(-i_j,\chi_F),\qquad
 w_j=\prod_{a\ne j}\frac{-t_a}{t_j-t_a}.
\]
The guarantee on precision is
\[
 H_N=\sum_j v_p(t_j)=N+\sum_{j=0}^{N-1}v_p(2j+1).
\]
For a nonsplit prime use $\sum_j w_j V_j/(1-\chi_D(p))$. Its difference from $h$ is divisible by $p^{H_N}$. For a split prime use
\[
 \frac{n\log_p(1+p)}{2\log_p u}\sum_j w_j\, V_j/t_j .
\]
Its difference from $h$ is divisible by $p^{H_N+1+v_p(n)-v}$. For example, $N=t$ always suffices for precision $p^t$ on nonsplit fields. The largest exponent then grows linearly with $t$. Each uncorrected $L(-i_j,\chi_F)$ is also a Fourier coefficient at $|F|$ of Cohen's holomorphic Eisenstein series of weight $i_j+3/2$. [Henri Cohen on special-value algorithms and modular forms](https://arxiv.org/abs/2101.10432)

Here is why the precision survives the denominators of the weights. For $a\in p\mathbf Z_p$ and $g\in\mathbf Z_p[[T]]$, the quotient $(g(T)-g(a))/(T-a)$ has integral coefficients. This follows by writing each monomial difference as a geometric sum. The coefficient sums converge because $v_p(a)>0$. Repeat this division at the $N$ nodes. The resulting interpolation polynomial has degree less than $N$, and its error is $\prod_j(T-t_j)$ times an integral series. Its value at zero is the Lagrange sum of the node values. Apply this to $g=f$ in the nonsplit case and $g=f/T$ in the split case. An integral polynomial $\prod_j(T-t_j)$ attains the precision bound at zero, so knowledge of integrality alone cannot improve it. [Lean proof of the product divisibility for integral polynomials](MirrorInterpolation.lean)

## A stopping rule and an example

Let $m=\lfloor\sqrt{|D|}\rfloor$. By the imaginary quadratic Minkowski bound each ideal class has an integral representative of norm at most $m$. The number of ideals of norm $a$ is at most the divisor count of $a$, by checking each split, inert and ramified prime power. Thus $h\le B=\sum_{b=1}^m\lfloor m/b\rfloor$. Choose $p^t>B$. When the guaranteed precision reaches $t$, the least nonnegative reconstructed residue equals $h$. In the split case the program finds $n$ by composing one reduced quadratic form until the principal form returns. It solves the primitive norm equation for $p^n$ to obtain the unit at the other place. The independent class group is used for verification.

| $D$ | $p$ | Mirror discriminant | Exponents used | Guaranteed modulus used | Upper bound $B$ | Recovered $h$ |
|---:|---:|---:|:---|---:|---:|---:|
| $-23$ | 3 | 69 | 1 | 9 | 8 | 3 |
| $-419$ | 3 | 1257 | 1, 3 | 81 | 66 | 9 |
| $-4027$ | 3 | 12081 | 1, 3, 5, 7, 9 | 729 | 273 | 9 |
| $-11199$ | 5 | $-55995$ | 2, 6, 10 | 625 | 510 | 100 |

At $D=-23$, the norm of $2+\sqrt{-23}$ is $27$, $n=3$, and $L(-1,\chi_{69})=-24$. With $t_0=-3/4$ one gets $V_0/t_0=32$. The split formula reads $48\log_3(4)/\log_3 u\equiv3\bmod9$. At $D=-419$, $n=9$ and $v_3(\log_3 u)=2$. The two exact negative values are $-2988$ and $577689948$. At $D=-4027$ the prime is inert and no unit calculation is needed.

The single-value check covered all 1,826 eligible field–prime pairs for $p=3,5,7$ through $|D|=2,000$, at two precisions. This gave 1,492 inert, 656 ramified and 1,504 split comparisons. The separate full integer reconstruction through 600 included 223 inert, 96 ramified and 226 split cases. The largest exponents it used at $3,5,7$ were $9,14,21$. These counts verify finite inputs. The frequency of each resulting Sylow order across arbitrarily large discriminants is still the open arithmetic part of R1.H1.

Syxtek (GitHub **Atlascassiel**), with Codex. The interpolation function is due to Kubota, Leopoldt and Iwasawa. The split derivative formula uses the work of Ferrero, Greenberg, Gross and Koblitz. I combined these formulas with finite interpolation, a stopping rule and independent reconstructions.
