# Two searches for a third independent class of order five

I tested two ways to add a third rational class of order five to a hyperelliptic Jacobian. In the first family every rational parameter of height at most 100,000 failed. In the second, every eligible pair from 14,897,244 elliptic parameters of height at most 3,500 failed. These are bounded exclusions for two explicit constructions. A specialized number field can have additional 5-classes of its own. [Reproduction script](check-five-cover-obstructions.py)

## Double covers of the Bartz–Levin–Thamminana curve

Start with their genus-two curve $y^2=f(x)$, where

$$f(x)=(5x+7)(128x^4+549x^3+1007x^2+936x+368).$$

Its Jacobian has two independent rational 5-classes. I tried substituting $x=r+c z^2$ with $r,c$ rational and $c\ne0$. The two involutions $(z,y)\mapsto(-z,y)$ and $(z,y)\mapsto(-z,-y)$ give the original curve and the complementary curve $w^2=c(x-r)f(x)$. The quotient maps give an isogeny of 2-power degree from the product of these Jacobians to the cover's Jacobian. For example, on the Jacobian the sums of an involution and the identity give the two pullback-after-pushforward operators. Their sum is multiplication by two because the hyperelliptic involution acts by inversion. Thus an additional rational 5-class would have to occur on a quadratic twist of the complementary curve. [Original curve and rational torsion](https://arxiv.org/pdf/2502.00845)

For each of 36 primes $7\le q\le173$, omitting 19, I examined every possible finite $r\bmod q$. I left singular reductions and primes dividing the denominator of $r$ unrestricted. At a good reduction with Frobenius polynomial $P$, a rational 5-point on an unramified quadratic twist requires $5\mid P(1)$ or $5\mid P(-1)$. A ramified quadratic twist at such a prime cannot have a rational 5-point. Inertia acts trivially on the original 5-torsion by good reduction and acts by minus one after that twist. Thus this test covers every possible rational $c$. [Good reduction and prime-to-residue-characteristic torsion](https://www.jmilne.org/math/xnotes/AV.pdf)

I computed both orders by direct point counts over $\mathbf F_q$ and $\mathbf F_{q^2}$. Writing $\#C(\mathbf F_{q^i})=q^i+1+A_i$, the two Jacobian orders are $q^2+1+(A_1^2+A_2)/2\ \pm(q+1)A_1$. PARI's Frobenius polynomial independently reproduced every residue mask. Of the **12,158,603,015** reduced rational numbers $a/b$ with $|a|,b\le100{,}000$ and $b>0$, only $-7/5$ passed all masks.

At $r=-7/5$ the square factor cancels and the complement has genus one. For a binary quartic with coefficients $a,b,c,d,e$, put $I=12ae-3bd+c^2$ and $J=72ace+9bcd-27ad^2-27b^2e-2c^3$. Its Jacobian has model $Y^2=X^3-27IX-27J$. For the displayed quartic the fifth-division polynomial is irreducible of degree 12. A point of order five on any quadratic twist would give a rational root, since a sign change preserves its $X$-coordinate. This excludes the last parameter. [PARI's elliptic and hyperelliptic algorithms](https://pari.math.u-bordeaux.fr/doc.html)

## Three elliptic quotients of a genus-three curve

I tried the smooth genus-three models

$$y^2=c(x^8+a x^6+b x^4+a d^2 x^2+d^4),\qquad cd\ne0.$$

The three involutions on the $x$-coordinate are $-x$, $d/x$ and $-d/x$, with lifts that give genus-one quotients. For the last two the variables $x\pm d/x$ and $y/x^2$ give biquadratic quartics. For the first, put $u=x^2$ and then apply $(u-d)/(u+d)$. The Jacobian of $v^2=\lambda u^4+\mu u^2+\nu$ has a model $Y^2=X(X^2-2\mu X+\mu^2-4\lambda\nu)$. Thus all three elliptic factors have rational 2-torsion. The pullbacks span the Jacobian up to isogeny of 2-power degree, as is also seen from the three nontrivial characters of the four-element involution group.

Write $E(A,B)$ for $Y^2=X(X^2+AX+B)$. The last two elliptic factors have the same $B=c^2(a^2-4b+8d^2)$ and respective coefficients $A_2=-2c(a-4d)$, $A_3=-2c(a+4d)$. The first elliptic factor is a quadratic twist of

$$E\!\left(A_2A_3-4B,\ B(A_2-A_3)^2\right).$$

Indeed its coefficients can be taken to be $c(b-6d^2)$ and $d^2B$, which equal the displayed coefficients divided by $16c$ and $(16c)^2$. Therefore two rational ten-torsion curves with a common $B$ can only give the desired triple if the third model has a rational fifth-division root.

To enumerate the first two factors, take the Tate form $y^2+(1-s)xy-sy=x^3-sx^2$ with point of order five at the origin. A rational point of order two has $x=-u^2$ and $s=-u^2(2u+1)/(u+1)^2$. In fact its $x$ satisfies $(x+1)^2s^2-2x(3x+1)s+x^2(4x+1)=0$ with discriminant $-16x^5$ in $s$. The exceptional value $x=-1$ is covered by $u=1$. Completing the square and translating the 2-point to zero gives $B=u^5(u^2+3u+1)/(u+1)^3$ and $A=-3u^2+(s^2-6s+1)/4$. [Tate normal form and rational torsion](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/66737ACC99BC2D4F70EE3A2D38FF1EB6/S1461157014000072a.pdf/computation-on-elliptic-curves-with-complex-multiplication.pdf)

For $u=i/j$ in lowest terms, the fourth-power class of $B$ is represented by $i(i+j)(i^2+3ij+j^2)$. The three factors are pairwise coprime. I grouped the parameters by the signed fourth-power-free part, used rational changes of variables to make $B$ equal within each group, and removed identical values of $A$. The 14,897,244 nonsingular parameters with $|i|,j\le3500$ gave 11,171,443 distinct fourth-power classes and 1,958 pairs of distinct normalized curves with a nonsingular third model. Each third model's fifth-division polynomial had no rational root. A separate C++ enumeration reproduced the parameter, class and pair counts. The portable Python/PARI script reproduces the complete test.

Syxtek (GitHub **Atlascassiel**), working with Codex. Bartz, Levin and Thamminana supplied the starting two-class curve. The remaining arithmetic question here is the existence and frequency of fields with an additional independent 5-class.
