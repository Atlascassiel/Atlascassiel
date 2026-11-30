# How a nonzero 3-character changes the distribution of a ramified divisor

I compared two ways to mark an imaginary quadratic field of fundamental discriminant $D$ with $|D|\le X$. Write $r(D)=\prod_{p\mid D}p$. Each unordered factorization of $r(D)$ is a mark, recorded as its smaller positive factor $q$. For the first count each mark occurs once. For the second it occurs once for each nonzero homomorphism $\mathrm{Cl}(D)\to C_3$. **The distributions of the entire integer $q$ approach each other in total variation.** In particular one may select a different set of integers $q$ at every cutoff.

Genus theory gives $2^{\omega(D)-1}=|\mathrm{Cl}(D)[2]|$ marks per field. Here $\omega$ counts distinct prime divisors. Koymans, Lemke Oliver, Sofos and Thorne proved that the total numbers of marks in the two counts are asymptotic. Their level of distribution and their estimate for divisors near the square root also control the difference for each $q$ before summing. This gives the following explicit model and field-size comparison. [Their Theorem 2.1, Lemma 3.1 and §3.2](https://arxiv.org/pdf/2512.21920)

## An estimate for every mark

Put $\kappa=3/\pi^2$, $W_0(D)=1$, $W_1(D)=|\mathrm{Cl}(D)[3]|-1$, and

$$w(q)=\mu^2(q)\prod_{p\mid q}\frac1{p+1},\qquad
C_j(q,y)=\sum_{\substack{0<-D\le y\\q\mid r(D),\ q^2<r(D)}} W_j(D).$$

The sum is over fundamental discriminants. The strict inequality chooses the smaller factor. Since $r(D)>1$ is squarefree, the two factors never coincide. For either $j=0,1$ I obtain

$$\sum_{q\le\sqrt X}\ \sup_{0\le y\le X}
\left|C_j(q,y)-\kappa y\,w(q)\right|
\ll X(\log\log X)^{7/2}$$

for sufficiently large $X$. For odd $D$ alone the same estimate holds with $\kappa=2/\pi^2$, with $w(q)=0$ at even $q$. In both cases the constant on the right is absolute.

Here are the details of the uniformity in $y$. First take squarefree $q\le Q=\sqrt X/(4(\log X)^{16})$ and count all fields with $q\mid D$, temporarily allowing either factor as mark. Before imposing the smaller-factor condition, Proposition 4.2 of Bhargava, Taniguchi and Thorne gives main term $\kappa y w(q)$ for the unweighted count and error $O_\epsilon(\sqrt X q^{-1/2+\epsilon})$. A fixed condition at two gives the odd version. For nonzero 3-characters Hasse gives exactly twice the number of cubic fields of negative fundamental discriminant satisfying the conditions. Twice their leading term is the same $\kappa y w(q)$. [Quadratic count, Proposition 4.2](https://arxiv.org/pdf/2107.12819)

Theorem 2.1 of Koymans, Lemke Oliver, Sofos and Thorne bounds the **sum of the absolute errors**, also for negative fundamental cubic discriminants. Its cutoffs at neighboring moduli must be comparable. To allow arbitrary $y_q\le X$, partition $[1,X]$ into $O(\log X)$ dyadic ranges. In each range clamp every $y_q$ to that range before applying their theorem. All clamped cutoffs differ by a factor of at most two. Keep only those summands originally in that range, using positivity of absolute errors. Take their parameters $B=0$, $k=2$. Their permissible modulus reaches $\sqrt X/(\log X)^{15}$, and summing all ranges costs $O(X/\log X)$. Endpoints of strict integer counts can be placed between integers at bounded cost in the main terms. Values $y<1$ cost $O(\sum_{q\le\sqrt X}w(q))$. Choosing the cutoffs separately near each supremum gives the claimed form.

Now restore $q^2<r(D)$. A removed field has $|D|\le4q^2$ since $|D|/r(D)\in\{1,2,4\}$. For small $q$ the **total** removed mass is bounded by the preceding divisibility estimates at $y_q=4q^2$. The main terms sum to $O(Q^2)$ since $w(q)\le1/q$. The same bound applies at any smaller cutoffs with the preceding total error added. At $Q<q\le\sqrt X$, the unweighted count is at most $\sum_q X/q\ll X\log\log X$. This also bounds the model mass there. The nonzero-character count in that range is $O(X(\log\log X)^{7/2})$ by the authors' Lemma 3.1, as applied to fundamental discriminants in their equation (3.5). Restricting to odd discriminants can only decrease either positive count. These estimates prove the claim.

## Consequences for actual fields

Under either count, normalize by the total mass. The law of $q$ has total variation distance $O((\log\log X)^{7/2}/\log X)$ from the probability proportional to $w(q)$ on $q\le\sqrt X$. Indeed

$$\sum_{q\le Z}w(q)=H\log Z+O(1),\qquad
H=\prod_p(1-1/p)(1+1/(p+1))>0.$$

To check the coefficient, factor $\sum_q w(q)q^{-s}$ as $\zeta(1+s)$ times an Euler product absolutely convergent for $\Re s>-1/2$. Its value at zero is $H$, and convolution with the harmonic sum gives the formula. Omitting two removes its factor $1+1/3$ from the Dirichlet series. The total mass is consequently of order $X\log X$. Dividing the preceding error by that mass proves the total variation estimate. The supremum in $y$ also permits a different normalized discriminant cutoff $y_q/X$ for each mark.

In both samples the pair $(|D|/X,\log q/\log X)$ tends to independent uniforms on $[0,1]$ and $[0,1/2]$. For any fixed set of primes their divisibility indicators on $q$ tend to independent Bernoulli variables with probabilities $1/(p+2)$, also independent of the two real coordinates. In the odd-discriminant version the indicator at two is identically zero. These facts follow by factoring out the corresponding Euler factors and evaluating the harmonic sum through $X^v$ for $0<v<1/2$.

The number $\omega(q)$, normalized by subtracting $\log\log X$ and dividing by its square root, tends to a standard normal law in both samples, independently of those coordinates and the fixed prime indicators. For the model, weighting $w(q)$ by $z^{\omega(q)}$ changes the Dirichlet series to $\zeta(1+s)^z H(s,z)$. The Euler factors for $H$ converge absolutely near $s=0$, uniformly for $z$ in a fixed neighborhood of one. The Selberg–Delange formula for $qw(q)z^{\omega(q)}$ and partial summation give $\sum_{q\le Z}w(q)z^{\omega(q)}\sim H(0,z)(\log Z)^z/\Gamma(1+z)$ uniformly there. Set $z=\exp(iu/\sqrt{\log\log X})$ and take $Z=X^v$. The resulting centered characteristic function tends to $\exp(-u^2/2)$. Restricting finitely many Euler factors gives the claimed joint limit. Bounded tests transfer to the two actual measures by the mark estimate. [Selberg–Delange estimates](https://arxiv.org/abs/2010.12929)

For the exact group in the original question, consider any selection of marks $q$ and cutoffs $y_q\le X$ retaining a positive lower fraction of all unweighted marks. For that selection the mean size of $\mathrm{Cl}(D)[3]$ tends to two. Hence **at least half in lower limit have trivial 3-Sylow**, and the upper limiting fraction of rank at least $k$ is $1/(3^k-1)$ or less. The selection may depend on the class group of a quadratic field constructed from $q$. The original question samples unmarked fields and asks for all individual groups. For rare selections smaller than the aggregate error the relative statement above gives no estimate. [Finite bounded-test and trivial-group inequalities](GenusMarkTransfer.lean)

## An explicit lower fraction for a biquadratic subfamily

Take odd squarefree coprime $a<b$ with $a\equiv3\bmod4$, $b\equiv1\bmod4$, $ab\le X$. The pair is exactly a smaller mark $q=a\equiv3\bmod4$ on the odd discriminant $D=-ab$. The genus extension has quadratic subfields at $-a$, $b$, and $-ab$. Among these pairs the lower limiting fraction with **all three 3-Sylow groups trivial is at least $1/6$**.

For clarity, write $M$ for the number of such pairs and $M_A$ for the count with the group at $-a$ trivial. Then $M\asymp X\log X$, $M_A\ge M/2-o(X\log X)$, and among the latter the number with the group at $b$ nontrivial is at most $M_A/6+o(X\log X)$. The following elementary argument proves these assertions with the coprimality condition in place.

First require no common prime only through a fixed $z$. Partition both variables by their ramification patterns at these primes. In each compatible pair of patterns the individual squarefree counts have linear asymptotics. So do the cubic companion counts, with ratios $1/2$ at $-a$ and $1/6$ at $b$, by the local leading weights. For two nonnegative sequences with cumulative sums $\alpha x+o(x)$ and $\beta x+o(x)$, their product sum over $a<b$, $ab\le X$ is asymptotic to $(\alpha\beta/2)X\log X$ if both constants are positive. Sum over $a\le\sqrt X$ and use partial summation. The term excluded by $b\le a$ costs $O(X)$. This proves the bound on $M_A$ at fixed $z$ via the first sequence's cubic count.

For the bound on bad $b$ one may keep **any** subset of the $a$ in its pattern, in particular those with trivial 3-part. The cumulative counts of $b$ and their cubic companions up to $X/a\ge\sqrt X$ differ in ratio from $1/6$ by $o(1)$ uniformly there. The excluded contribution up to $a$ again costs $O(X)$, even after counting companions, by their linear cumulative bound. Finally, pairs that share any prime $p>z$ are at most $X(1+\log X)\sum_{p>z}p^{-2}$. This bound suffices for the indicators of bad groups and for plain pairs. Take first $X\to\infty$ and then $z\to\infty$. The leading constant for $M/(X\log X)$ is $\frac1{32}\prod_{p>2}(1-3/p^2+2/p^3)>0$, from the two residue classes and the local squarefree coprimality conditions.

Apply the marked estimate on odd $D$ with the selected factors $a$ having trivial 3-part at $-a$. It gives at most $M_A/2+o(X\log X)$ pairs in this selection with nontrivial 3-part at $-ab$. Excluding these and the bad real fields leaves at least $M_A(1-1/2-1/6)-o(X\log X)\ge M/6-o(X\log X)$. This proves the explicit fraction. A separate size-range argument counts the full order of magnitude among **all** imaginary biquadratic fields. [Field-discriminant ordering and full-family lower bound](BiquadraticTrivialThree.md)

At $X=100{,}000$ the odd-discriminant sample has 53,068 marks and 41,552 marks counted with a nonzero 3-character. The total variation distance between their empirical $q$ distributions is $5{,}194{,}247/275{,}635{,}192$. The subfamily above has 19,148 members, of which 9,849 have all three 3-parts trivial. I checked the quadratic ranks against an independent enumeration of cubic fields. [Runnable census](check-biquadratic-trivial.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex. The 6-torsion asymptotic and level of distribution are due to Koymans, Lemke Oliver, Sofos and Thorne. The conditional estimates here are written deductions. The exact fixed-group frequencies for imaginary quadratic fields remain open.
