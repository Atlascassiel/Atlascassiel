# The second 3-rank moment on a polynomial interval of integer twists

The [shorter comparison](ShortTwistEnergy.md) groups the twists by a greatest common divisor and brings the length below the quadratic scale. The argument here uses a different statistic and includes exclusions by squarefree part.

I reduced the first unknown elementary 3-class-group mean to a mean square of linear counts of cubic fields, evaluated at integers of size $X^2\log X$. For every fixed $\delta>0$, all twists whose squarefree part is at most $X^{2-\delta}$ can be discarded. In a slightly larger interval of size $X^{2+\eta}$, any fixed $\eta>0$, there is a test using **only squarefree twists**. The limiting coefficient remains open. [Earlier prime-splitting formulation](CubicPrimeFluctuations.md)

Let $D<0$ run over fundamental discriminants with $|D|\le X$, let $N$ count them and let $m_D$ count cubic fields of discriminant $D$. Write $q_D=|D|$, let $\chi_D$ be the primitive quadratic character of conductor $q_D$, and put $b_D=\sqrt{q_D/\varphi(q_D)}$. For each positive integer $n$ form

$$
W_X(n)=2\sum_{\text{cubic }F} b_{D_F}\chi_{D_F}(n)
       -\sum_D b_D\chi_D(n).
$$

The cubic sum uses the same fundamental discriminant range. Each summand needs just one field and its discriminant. Put $L=\lceil X^2\log(2X)\rceil$, $s=2L$, and $w(n)=(L-|n-s|)_+/L^2$. These nonnegative weights sum to one and use $L<n<3L$. Write $\operatorname{sf}(n)$ for the squarefree factor $u$ in the unique expression $n=uv^2$. For each fixed $0<\delta<2$, the desired mean number of surjections onto $C_3\times C_3$ tends to one exactly when

$$
\frac1N\sum_{\operatorname{sf}(n)>X^{2-\delta}} w(n)W_X(n)^2\ \longrightarrow\ 2.
$$

The equivalence and removal of the small squarefree factors are unconditional. The limit displayed above is open.

## Why a short finite window isolates the field count

Write $T_D=|\mathrm{Cl}(\mathbf Q(\sqrt D))[3]|$ and $f_D=T_D-2=2m_D-1$ by Hasse's correspondence. The exact energy is

$$
\mathcal E=\sum_D f_D^2
  =N+\sum_D(T_D-1)(T_D-3)
  =N+\sum_D\#\operatorname{Sur}(\mathrm{Cl}(K_D),C_3^2).
$$

In particular $\mathcal E\ge N\asymp X$. For arbitrary complex coefficients $a_D$, half-width $L$ and integer center $s$, I obtain

$$
\left|\sum_n w(n)\left|\sum_D a_D b_D\chi_D(n)\right|^2
             -\sum_D|a_D|^2\right|
 \le \frac{\pi^2X^4}{12L^2}\sum_D|a_D|^2 .
$$

Expand each primitive character by its finite Gauss sum. Its additive frequencies are the reduced fractions $h/q_D$ and its normalized coefficients have magnitude $1/\sqrt{\varphi(q_D)}$. Different discriminants give different denominators. The squared norm of the entire coefficient vector is therefore $\sum|a_D|^2$. Distinct fractions are separated modulo one by at least $\delta=X^{-2}$. The triangular average on two different frequencies a distance $t$ apart has absolute value at most

$$
\left|\frac{\sin(\pi L t)}{L\sin(\pi t)}\right|^2\le \frac{1}{4L^2\|t\|^2}.
$$

The central phase has magnitude one. On each side of a fixed frequency the $j$-th neighbor has distance at least $j\delta$ up to half a circle. Thus the absolute off-diagonal row sum is at most $2\sum_{j\ge1}(4L^2j^2\delta^2)^{-1}=\pi^2/(12L^2\delta^2)$. Applying $2|ab|\le |a|^2+|b|^2$ gives the bound. This is the separated-frequency argument behind the additive large sieve, here with an explicit triangular weight and a two-sided error. [Montgomery and Vaughan on the large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Taking $a_D=f_D$ and the stated $L$ gives relative error $O(1/\log^2(2X))$ against $\mathcal E$. For each fixed cutoff, even $L=\lceil X^2\rceil$ makes the relative bound strictly smaller than one. The rational matrix $G_{DE}=\sum_n w(n)\chi_D(n)\chi_E(n)$ is then invertible, since its diagonal normalization has all eigenvalues between $1-\pi^2/12$ and $1+\pi^2/12$. Given an aggregate $\sum_D h_D\chi_D(n)$, taking its inner products with the characters and solving this rational system recovers every $h_D$ exactly. For any odd $p$, the choices $h_D=|\mathrm{Cl}(K_D)[p^j]|$ are linear counts of cyclic quotient fields with the degree weights $\varphi(p^a)$ and the trivial term 1. Thus all finite Hom counts admit a deterministic finite recovery using integers below $3\lceil X^2\rceil$ when $s=2L$. The arithmetic limit still requires independent control of these sums. [Cyclic quotient field correspondence](CyclicPrimeCumulants.md)

## The single-field estimate

For squarefree $t,u$ define $B_t(u)=\sum_{t\mid D} f_D\chi_D(u)$ on the discriminant sample. It is zero if $(t,u)>1$. For coprime $t,u$,

$$
|B_t(u)|\ll_\epsilon (Xut)^\epsilon
       \left(X^{5/6}+X^{2/3}(ut)^{2/3}\right).
$$

To see the cancellation of the linear term, write $f_D=2m_D-1$. At each prime $\ell\mid t$ impose ramification in the quadratic resolvent. At each $\ell\mid u$ take the difference between the split and inert signs. For cubic fields with fundamental discriminant, ramification here means partial ramification. The positive sign consists of cubic types $(111)$ and $(3)$ and the negative sign of type $(21)$. All other primes have the ordinary condition excluding total ramification. Bhargava–Taniguchi–Thorne's leading masses, relative to this fundamental family, are $1/(\ell+1)$ for ramification and $\ell/(2(\ell+1))$ for each unramified sign. These agree with the elementary quadratic masses, including at 2. Globally there are asymptotically half as many such cubic fields as quadratic fields. The two linear terms cancel. The local secondary masses are nonnegative and their total over the signed choices is bounded by the unrestricted mass. Each exceptional prime costs at most $\ell^{2/3}$ in the error, and the number of choices is at most $3^{\omega(u)}\ll_\epsilon u^\epsilon$. Here $\omega$ counts distinct prime factors. [Bhargava, Taniguchi and Thorne, Theorems 1.2–1.3 and Table 1](https://arxiv.org/pdf/2107.12819#page=3)

For the quadratic count itself, split fundamental discriminants into the usual odd and two even squarefree-radicand cases. The local test on each radicand is a bounded periodic function of period at most $8ut$. Expand squarefreeness by $\sum_{d^2\mid n}\mu(d)$. For $d\le H$ the error from incomplete periods is $O(utH)$, and both tails are $O(X/H)$. Taking $H$ of order $\sqrt{X/(ut)}$ gives $O(\sqrt{Xut})$ for $ut\le X$. The trivial bound suffices at that scale for larger $ut$. The local main term follows by the Chinese remainder theorem and the squarefree Euler factors. This error is absorbed in the displayed bound.

## Removing small squarefree parts

Fix squarefree $u$ and vary $v$. The quadratic twist satisfies $\chi_D(uv^2)=\chi_D(u)1_{(D,v)=1}$. For a prime $\ell$ put $g(\ell)=(1-1/\ell)^{-1/2}-1$ and extend $g$ multiplicatively to squarefree integers. We have $0\le g(\ell)\le1/\ell$. In the expansion of $b_D1_{(D,v)=1}$ over squarefree divisors of $D$, a prime dividing $v$ has coefficient $-1$, and any other prime has coefficient $g(\ell)$. Write a divisor as $t=kl$ with $k\mid v$ and $(l,v)=1$. The absolute coefficient is at most $1/l$.

Split this expansion at $t=K$. The single-field estimate bounds the low part of $W_X(uv^2)$ by

$$
O_\epsilon\!\left(X^\epsilon[X^{5/6}+X^{2/3}(uK)^{2/3}]\right)
$$

when $u,v,K$ have fixed polynomial bounds in $X$. Indeed its total absolute coefficient is at most $\tau(v)\sum_{l\le K}1/l$, where $\tau$ counts divisors.

For the high part let $A_t=\sum_{t\mid D}|f_D|$. Cauchy–Schwarz first on $l$ with weight $1/l$ and then on the divisors of $v$ bounds its squared magnitude by

$$
\tau(v)\log(2X)\sum_{k\mid v}\sum_{l:\,K<kl\le X}\frac{A_{kl}^2}{l}.
$$

Average over $1\le v\le V$. A proportion at most $1/k$ are multiples of $k$. Each $t$ has at most $\tau(t)$ factorizations. Thus the mean square of the high part is $\ll_\epsilon X^\epsilon\sum_{t>K} A_t^2/t$. At most $X/t$ discriminants are multiples of $t$. Another application of Cauchy–Schwarz, followed by summing the divisors of each $D$, gives

$$
\sum_{t>K}\frac{A_t^2}{t}
 \le X\sum_D f_D^2\sum_{\substack{t\mid D\\t>K}}t^{-2}
 \ll_\epsilon X^{1+\epsilon}\mathcal E/K^2 .
$$

Denote the discarded weighted sum of squares for $\operatorname{sf}(n)\le U$ by $B_{\le U}$. Each weight is at most $1/L$, and for a given $u$ one may take $V=\lfloor\sqrt{3L/u}\rfloor$. Summing the last estimates yields

$$
B_{\le U}\ll_\epsilon X^\epsilon\frac{\sqrt U}{X}
 \left(X^{5/3}+X^{4/3}(UK)^{4/3}+\frac{X\mathcal E}{K^2}\right).
$$

Taking $K$ of order $X^{1/5}U^{-2/5}$ and using $\mathcal E\gg X$ proves

$$
\frac{B_{\le U}}{\mathcal E}
 \ll_\epsilon X^\epsilon
 \left(X^{-1/3}U^{1/2}+X^{-2/5}U^{13/10}\right).
$$

This gives $o(1)$ for $U=X^\alpha$, $\alpha<4/13$. For a separate **absolute** estimate, Heath-Brown–Pierce gives $\mathcal E\ll_\epsilon X^{23/18+\epsilon}$. Taking $K$ of order $X^{17/60}U^{-2/5}$ gives

$$
B_{\le U}\ll_\epsilon X^\epsilon
 \left(X^{2/3}U^{1/2}+X^{32/45}U^{13/10}\right).
$$

Consequently all perfect squares together contribute $O_\epsilon(X^{32/45+\epsilon})$, and the discarded sum is $o(X)$ for every fixed $\alpha<2/9$. The remaining high-squarefree-part mean square still has to be evaluated at scale $X$. [Heath-Brown and Pierce, Corollary 1.4](https://arxiv.org/pdf/1409.3177#page=4)

## Removing the intermediate squarefree parts

For $U<u\le2U$, hold $v$ fixed. In $W_X(uv^2)$ the coefficients $b_D f_D1_{(D,v)=1}$ are independent of $u$. Heath-Brown's quadratic large sieve bounds the sum of squares over squarefree $u$ in this interval by $O_\epsilon(X^\epsilon(U+X)\mathcal E)$ whenever $U$ is polynomial in $X$. Indeed $b_D^2\ll_\epsilon X^\epsilon$. To apply the odd-squarefree version, separate $u$ into its odd part and its possible factor 2. Separate $D$ into $-d,-4d,-8d$ with $d$ odd and squarefree. On the odd part of $u$, the fixed factor in $D$ gives a common sign or zero, while the optional factor $\chi_D(2)$ goes into the coefficient. Cauchy–Schwarz combines these finitely many cases. [Heath-Brown, Theorem 1](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/72/3/108575/a-mean-value-estimate-for-real-character-sums)

At most $\sqrt{3L/U}$ values of $v$ enter the window. Multiplication by the maximum weight $1/L$ bounds the contribution of this dyadic block relative to $\mathcal E$ by

$$
O_\epsilon\!\left(X^\epsilon
  \left[\sqrt{U/L}+\frac{X}{\sqrt{LU}}\right]\right).
$$

For $u\le X^{2/9}$ the preceding arithmetic estimate gives relative error $O_\epsilon(X^{-1/9+\epsilon})$. Sum the dyadic bound from there to $X^{2-\delta}$. The increasing and decreasing geometric sums are controlled at their respective endpoints. Altogether the discarded fraction is

$$
O_{\delta,\epsilon}(X^{-1/9+\epsilon}+X^{-\delta/2+\epsilon}).
$$

This proves the test at the beginning, even along subsequences where $\mathcal E/N$ might be unbounded. A bounded restricted mean forces the full mean to be bounded as well.

## A test using squarefree integers alone

Choose any fixed $\eta>0$, now take $L=\lceil X^{2+\eta}\rceil$, and keep the same triangular window centered at $2L$. Replace $b_D$ by

$$
c_D=\left(\zeta(2)\prod_{\ell\mid q_D}(1+1/\ell)\right)^{1/2}.
$$

Uniformly over all coefficient vectors $a_D$, the squarefree sum satisfies

$$
\sum_{n\ {\rm squarefree}}w(n)
\left|\sum_D c_D a_D\chi_D(n)\right|^2
=\left(1+O_{\eta,\epsilon}(X^{-\eta/2+\epsilon})\right)\sum_D|a_D|^2.
$$

Expand $1_{\rm squarefree}(n)=\sum_{k^2\mid n}\mu(k)$, and cut at $K$ of order $X^{\eta/2}$. For $k\le K$ put $n=k^2m$. The modified coefficients are $c_D a_D1_{(q_D,k)=1}$. The sum of the sampled weights $w(k^2m)$ is $k^{-2}+O(1/L)$ by comparison with the area of the triangle. At a nonzero frequency $t$ their Fourier sum is $O(k^2/(L^2\|t\|^2))$. Two summations by parts give this because the total variation of their first difference is at most $4k^2/L^2$, including fractional endpoints. The separated-fraction argument above now bounds the total small-$k$ error relative to $\sum|a_D|^2$ by $O_\epsilon(X^\epsilon(K/L+X^4K^3/L^2))$.

In the remaining terms $k>K$ implies $\operatorname{sf}(n)\le 3L/K^2$. The multiplicity of a given $n$ is at most $\tau(n)\ll_\epsilon X^\epsilon$. The dyadic quadratic large-sieve bound holds for the replacement coefficients because $c_D^2\ll_\epsilon X^\epsilon$. Summed over $1\le u\le3L/K^2$, including $u=1$, it gives $O_\epsilon(X^\epsilon(1/K+X/\sqrt L))$ of the total squared norm. Extending the diagonal $k$-sum to infinity costs $O_\epsilon(X^\epsilon/K)$. Its factor at $D$ is

$$
\frac{\varphi(q_D)}{q_D}
\sum_{(k,q_D)=1}\frac{\mu(k)}{k^2}
=\frac1{\zeta(2)}\prod_{\ell\mid q_D}(1+1/\ell)^{-1}
=c_D^{-2}.
$$

This proves the estimate. In particular, taking $a_D=2m_D-1$ and dividing by $N$ gives a squarefree-only test with predicted limit 2. All its summands use the two linear counts appearing in $W_X$. An independent evaluation of this squarefree-twist mean square would settle the $C_3^2$ arithmetic step.

## Checks on actual fields

I checked the rational finite-window matrix on all 16 negative fundamental discriminants through 47 and on eight named discriminants through 4,027. In the smaller sample I also summed directly over every integer in the window. The eight-field sample includes $D=-4027$, whose 48 surjections give energy $8+48=56$. The finite window with half-width $4{,}027^2=16{,}216{,}729$ gave $55.9999924$. The matrix inversion and its lower and upper spectral checks use exact rational arithmetic. I checked 172 independent matrix entries, 48 principal-minor inequalities, 216 recovered torsion coordinates and 912 comparisons of the normalized divisor expansions. The square-root evaluations in those last comparisons used tolerance $10^{-27}$. A one-point window failed the rank test as expected. [Reproduce the PARI checks](check-quadratic-twist-energy.gp)

For the separate squarefree window at $X=47$ and $L=15{,}145$, 18,417 integers survived. The direct squarefree test and the Möbius expansion both gave the exact unnormalized raw numerator 1,720,641,277 before inserting the diagonal weights. With those weights, the energy was $15.9491605$ against finite norm 16. I also verified the rational part of every one of the 16 local normalization factors. [Squarefree test in the same PARI program](check-quadratic-twist-energy.gp)

On the **full** discriminant sample through 5,000, the earlier census gives $\mathcal E/N=(1{,}524+144)/1{,}524=139/127$. The conjectural value 2 concerns the limit as the cutoff grows. [Complete cubic census](check-cubic-prime-fluctuations.gp)

The same unknown moment has an integer divisor formulation. In that formulation I proved that ideal pairs with product of least norms at most $X^{4/5-\delta}$ contribute $o(X)$ over the dyadic discriminant interval. The new bound removes a specific part of the arithmetic coefficient on the field side. [Exact divisor formula](CubicPairDivisorCount.md) · [Two-ideal estimate](CriticalTorsionNorms.md)

I used Hasse's correspondence, the primitive quadratic Gauss sum, the additive large-sieve method, and the published counting and torsion estimates credited above. My result is the finite-window test and the removal estimates for its arithmetic coefficients. — Syxtek
