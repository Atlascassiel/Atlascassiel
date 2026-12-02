# What 25 continued-fraction terms tell us about the class number

I can identify 25 terms of the exact class-number sum on an infinite family of imaginary quadratic fields with two independent order-three classes. Some of these terms have leading coefficients as large as a constant times the square root of the discriminant. Their signed sum is uniformly distributed modulo every fixed odd integer. The complete sum is always divisible by nine. Thus the 25 terms, even with a correction based on any fixed initial set of digit residues, can reproduce the complete residue modulo 27 on at most one field in nine in the limit. This locates arithmetic information that an estimate for the omitted terms must retain. [Complete sum and signs](MirrorPeriods.md) · [Exact conjecture](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)

## The fields and the 25 terms

Let $s,v>0$ be odd, $1\le t=s/v\le12/5$, $3\nmid s$, $3\mid v$, $9\nmid v$, $5\mid s+v$ and $5\nmid v$. Write $w=v/3>1$. Keep the squarefree values

$$d=F(s,v)=s^6-56s^3v^3+676v^6,\qquad D=-3d,\qquad \Delta=-27D=81d.$$

Here $D$ is a negative fundamental discriminant. Two independent cubic characters imply $9\mid h(D)$, where $h$ is the ordinary class number. Write $S$ for the full signed sum of the real quadratic order of discriminant $\Delta$. The genus-character formula gives $S=8h(D)$, since three divides $D$. Its residue modulo 27 is 9 or 18 exactly when the 3-primary class group is $C_3\times C_3$. The previous census records $h(D)/2$, so its column $\texttt{S}$ must be multiplied by 16 here. [Two independent cubics](FirstPrimeTwoPairs.md) · [Class-number identity](MirrorPeriods.md) · [Kaneko and Mizuno, Theorems 2–3](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/4753061/066.pdf)

Define $b_-=s^3-26v^3$ and $b_+=s^3+26v^3$. Then

$$b_-^2-d=4(sv)^3,\qquad b_+^2-d=4(3sv)^3.$$

Use the ten leading coefficients $a=s^i w^j$, $i,j\ge0$, $i+j\le3$. At each $a$ use the **distinct** roots $r=\pm9b_-,\pm9b_+\pmod{2a}$. Each satisfies $r^2\equiv\Delta\bmod 4a$. Squarefreeness makes $s,w$ coprime and each root coprime to $a$. Indeed a prime dividing $a$ and either mark would divide $d$ to at least the second power by the two identities. The factors $s,w$ are units at 2 and 3. Taking the largest $b<\sqrt\Delta$ in the residue class gives an actual reduced primitive form $[a,b,-(\Delta-b^2)/(4a)]$. To check reduction, put $P(t)=F(t,1)$. It decreases on the sector and $P(12/5)>90$. Thus $a\le s^3<14v^3<\sqrt{\Delta}/2$. We have $0<\sqrt\Delta-b<2a$ and $b+\sqrt\Delta>2a$, the two reduction inequalities.

A root from either sign of $9b_\pm$ has the same digit

$$
 u_\pm(a)=\left\lfloor\frac{9\sqrt d+9b_\pm}{2a}\right\rfloor+
          \left\lfloor\frac{9\sqrt d-9b_\pm}{2a}\right\rfloor .
$$

This follows by substituting $b=r+2a\lfloor(\sqrt\Delta-r)/(2a)\rfloor$ into the digit $\lfloor(\sqrt\Delta+b)/(2a)\rfloor$. Its sign is $\chi_3(a)$, equal to $1$ for $a\equiv1\bmod3$ and $-1$ for $a\equiv2\bmod3$. The ten coefficients are distinct. At $a=1$ there is one root. At each of the six pure powers there are two. At each of the three mixed powers there are four. In fact $b_++b_-=2s^3$ and $b_+-b_-=52v^3$. The two marks are opposites modulo the $s$-part and equal modulo the $w$-part. Neither unit root can equal its opposite at either odd factor greater than one. Thus the signed sum $H$ has $1+6\cdot2+3\cdot4=25$ terms. The degree-three coefficients have size comparable to $\sqrt{|D|}$ throughout the sector.

## A pair of digits with an explicit distribution

Order the distinct fields by $X<|D|\le2X$. One may also restrict to any fixed positive-length subinterval of slopes and any fixed parameter congruences with positive squarefree density. The family has size asymptotic to a positive constant times $X^{1/3}$. For example, the class $(s,v)=(7,3)\bmod90$ has no square obstruction. At primes above 5 the pair $(1,0)\bmod p^2$ supplies a local unit. The squarefree sieve and the bound for repeated representations are proved for this sextic in the earlier argument. The number of off-diagonal collisions is $o(X^{1/3})$. Any rule for choosing a representation on those collisions gives the same limiting proportions. [Squarefree count and distinctness](SexticCharacterDigits.md) · [Xiao](https://arxiv.org/abs/1505.05587) · [Stewart and Xiao](https://arxiv.org/abs/1605.03427)

At $a=sw$ put $z=9\sqrt d/(2a)$, $y_\pm=9b_\pm/(2a)$, and $U(z,y)=\lfloor z+y\rfloor+\lfloor z-y\rfloor$. The three coordinates $(z,y_-,y_+)$ are jointly uniform modulo every fixed positive integer. Here uniform means that the limiting proportion in any box is its relative volume. To prove it, apply the Fourier criterion for uniform distribution. A nonzero integer frequency $(h,n_-,n_+)$ has phase, up to a nonzero fixed rational multiplier,

$$v\left(h\frac{\sqrt{P(t)}}t+(n_-+n_+)t^2+
                 26(n_+-n_-)\frac1t\right).$$

The profile in parentheses cannot be affine in $t$. If $h\ne0$, rationality would make $\sqrt P$ a rational function, impossible since $P$ has simple roots. If $h=0$, the functions $t^2,1/t$ are linearly independent modulo affine functions. Set $B=X^{1/6}$, so $s,v$ have size comparable to $B$. Away from arbitrarily small neighborhoods of the finitely many zeros of the second derivative, its size as a derivative in $s$ is comparable to $1/B$. For each fixed $v$ the second-derivative bound gives cancellation along $s$, including on fixed arithmetic progressions. Rectangles approximate the scaled sector with arbitrarily small area error. Sieve finitely many prime squares first. The uniform bound for the remaining square divisors, followed by the collision estimate, transfers cancellation to distinct fields. [Second-derivative estimate](https://people.math.harvard.edu/~elkies/M229.19/vdc.pdf)

Write $k=\lfloor2z\rfloor$, $\theta=\{2z\}$. Conditional on $z$, $U(z,y)$ equals $k$ with probability $\theta$, and $k-1$ otherwise. Indeed $\{z+y\}$ is uniform, and the sum of the two floors is $k$ just when $\{z+y\}\le\theta$, up to endpoints. The two digit choices are conditionally independent. Integrating over uniform $\theta$ gives probability $2/3$ for equal digits and $1/6$ for each ordering in which they differ by one.

## Distribution of the full set of marked terms

Fix an odd integer $m>1$. The distinguished coordinate $z$ at $sw$ is uniform modulo $m$ even jointly with all the other coordinates needed for $H$, in the sense that its limiting law is uniform and independent of them along every convergent subsequence. This stronger assertion accounts for the dependencies among the other 21 terms.

For $a=s^i w^j$, $k=i+j$, the square-root and rational coordinates respectively are

$$
 \frac{9\cdot3^j}{2}\,v^{3-k}\frac{\sqrt{P(t)}}{t^i},
 \qquad
 \frac{9\cdot3^j}{2}\,v^{3-k}\frac{t^3\pm26}{t^i}.
$$

In a Fourier character with nonzero distinguished frequency, collect the profiles $v^\ell G_\ell(t)$ by $\ell=3,2,1$. Coordinates of degree zero depend only on the slope and give a bounded continuous weight. At each positive degree $G_\ell$ is a rational function plus a rational function times $\sqrt P$, with rational coefficients. If it is a polynomial of degree at most $\ell$, the irrational coefficient must vanish, and $v^\ell G_\ell(s/v)$ is a rational polynomial in $s,v$. Split into finitely many residue classes to make its exponential constant. Otherwise its $(\ell+1)$-st derivative is nonzero away from finitely many slopes. At degree one the coefficient of $\sqrt P$ has the form $c_0+c_1/t+c_2/t^2$ with $c_1\ne0$. Only the distinguished coordinate contributes $1/t$ at that degree. Thus a nonpolynomial profile or a polynomial of excessive degree must occur.

Take the highest degree $\ell$ where this happens. On fixed compact pieces avoiding derivative zeros, the $(\ell+1)$-st derivative in $s$ has size comparable to $B^{-1}$, with constant sign. Lower degrees contribute $O(B^{-2})$ to this derivative. The derivative tests of orders two, three and four give $o(B)$ in each row of length comparable to $B$, uniformly on the pieces. Fixed progressions change the constants only. Summing the $O(B)$ rows, then applying the same sieve and collision bounds, kills each such Fourier character. The argument also permits restricting the scaled region before counting. The Fourier criterion now gives the stated independence. [Higher derivative test, Arias de Reyna](https://arxiv.org/abs/2407.02094)

The floors cause no boundary ambiguity in passage to the limit. At positive degree each individual $z_{ij}\pm y_{\pm,ij}$ has a nonzero $\sqrt P$ coefficient and is itself uniform modulo a fixed period by the same argument. At degree zero it is a nonconstant algebraic analytic function of the slope. It meets the finitely many possible integer levels on a set of area zero. Both facts also hold when one uses a common multiple of several fixed periods.

Shifting the distinguished $z$ by one increases each $U(z,y_\pm)$ by two. The four terms at $sw$ therefore increase $H$ by $8\chi_3(sw)$. On fixed residue classes modulo three this is constant and coprime to $m$. The shift preserves the limiting joint law with the other 21 terms. Thus every residue of $H\bmod m$ has probability $1/m$. Subtracting one from every digit gives the same law for the centered sum.

This conclusion survives adding an arbitrary fixed function of the digit residues with leading coefficient at most a fixed $A$, each taken modulo a fixed integer. For large $X$, these roots and signs depend on finitely many parameter residues. For example, for each $a\le A$, use $\Delta\bmod 12a^2$ and $b\bmod 12a^2$ to test the congruence, primitivity and sign. In checking primitivity at $p\mid a,b$, the value of $(\Delta-b^2)/(4a)\bmod p$ is then determined. The canonical $b$ and digit residue follow from $\lfloor9\sqrt d\rfloor$ modulo one fixed multiple. This last floor uses the degree-three coordinate at $a=1$. It can be included among the auxiliary coordinates in the Fourier argument. The shift at $sw$ leaves the correction unchanged.

In particular $S-H$ is uniformly distributed modulo nine. For agreement modulo 27 one must first have $H\equiv0\bmod9$, an event of limiting frequency $1/9$. The same upper bound holds with any of the stated corrections. This argument does not compute the conditional distribution of the three possible complete residues.

The uniform residue of $H$ is also independent of the limiting **size** $h(D)/\sqrt{|D|}$. For a fixed prime cutoff $T$, the product $\prod_{p\le T}(1-\chi_D(p)/p)^{-1}$ depends on finite parameter congruences. The argument above gives independence from that product in the limit. As $T\to\infty$, it approximates $\pi h(D)/\sqrt{|D|}$ in probability uniformly in the limiting sense. Indeed the earlier short Euler product estimate controls primes beyond $(\log X)/40$; for the intermediate primes the mean-square log error tends to zero with $T$ by the local product law, the summable variances and $\mathbb E(\chi_D(p))=O(p^{-1/2})$. Passing to bounded continuous functions proves the claim. A further fixed positive-density restriction inherits the same approximation in probability. Thus even in a fixed class-number size interval with positive limiting mass and endpoints of mass zero, the marked residue retains the uniform law. [Euler product approximation and local law](SexticCharacterDigits.md) · [Granville and Soundararajan](https://arxiv.org/abs/math/0206031)

## Finite check and remaining count

The certified census through $|D|=10^{15}$ contains 30 fields satisfying the additional restrictions. Ten have 3-group $C_3^2$. I checked every one of the 750 marked terms directly as a reduced primitive quadratic form. The middle digits are equal in 21 fields, with the two strict orderings in five and four. The signed sum agrees with the complete sum modulo nine in one field, and modulo 27 in zero fields. This is a census of the stated window. The limiting bounds come from the written argument.

For $s=29,v=21$, the discriminant is $-137772586479$ and $sw=203$. The middle digits are both 9,500. The 25-term signed sum is 2,399,011, or 7 modulo 27. The complete sum is 2,833,920, or 0 modulo 27. The certified 3-group is $C_9\times C_3$. Run the accompanying Python script with both census tables next to it. It checks the mark identities, divisibility, primitivity, reduction, both digit formulas, the shift, and the group test with exact integers. [Verifier](check_sextic_period_terms.py) · [Class numbers](SexticNormCensus.tsv) · [Certified group factors](SexticCubicMarks.tsv)

I also enumerated the entire window $10^{24}<|D|\le2\cdot10^{24}$ in this family with PARI/GP. There are 9,172 distinct fields and zero repeated representations. Across their 229,300 marked terms, the 27 residue counts ranged from 310 to 374. Exactly 1,017 marked sums were divisible by nine. The other 8,155 therefore necessarily disagree with the complete sum modulo 27. The middle digits agreed in 6,160 fields. The two strict orderings occurred 1,508 and 1,504 times. This larger check computes the marked terms and tests squarefreeness. The complete class numbers come from the separate 30-field census above. With PARI/GP on the executable path, pass `--sample` to the same verifier to reproduce both windows.

On this family the elementary-group indicator is exactly $\tfrac23(1-\operatorname{Re}e^{2\pi i S/27})$. An estimate of the full average, including the dependence between $H$ and its remainder, is still needed. Over all fields at three the corresponding order-nine targets are the two full-sum counts in the restart note. The original conjecture ranges over every odd prime and every finite abelian group of prime-power order. [Remaining arithmetic and registered submissions](Resume.md)

Syxtek (GitHub **Atlascassiel**) with Codex. The quadratic-form identity uses Kaneko and Mizuno. The counting estimates use van der Corput, Arias de Reyna, Greaves, Helfgott, Salberger, Stewart and Xiao. The normalized class-number approximation uses Granville and Soundararajan. The pinned Lean file covers the algebraic and floor identities. The distribution proof above uses the cited analytic estimates. [Supporting Lean source](SexticPeriodTerms.lean) · [Other contributors and Activity](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)
