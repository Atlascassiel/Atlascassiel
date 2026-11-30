# An order-nine test with one cubic Jacobi symbol

I expressed the first order-nine transition as a sum of ordinary cubic Jacobi symbols in the single ring $\mathbb Z[\omega]$, where $\omega^2+\omega+1=0$. Each summand has the form $((t+\omega)/a)_3$ for two rational integers $0\le t<a$. Cubic reciprocity evaluates it by Euclidean division. One can also prescribe a common test prime $q$ for all fields where $q$ splits, force $q$ to divide $a$ exactly once, and separate its reading from the cofactor. The average still needed for Cohen–Lenstra concerns the resulting field-selected residues. [Arithmetic program](check-eisenstein-class-symbol.gp) · [Independent comparisons and examples](EisensteinSymbolChecks.txt)

## One symbol for an entire ideal class

Let $K$ have negative fundamental discriminant $-D<-4$. Let $E$ be a complex cubic field of discriminant $-D$. Its normal closure gives an unramified cubic character $\chi_E:\mathrm{Cl}(K)\to\mathbb F_3$. Orient an integral basis of $E$, and label the three embeddings so its determinant is $\sqrt{-D}$. The rotation carrying the first embedding to the second and then the third has character $+1$. Choose an integral generator with polynomial $T^3-sT^2+hT-n$. Write $i$ for the signed determinant of the basis $1,\theta,\theta^2$ in the oriented integral basis. Put

$$u=s^2-3h,\qquad v=2s^3-9sh+27n.$$

The polynomial discriminant gives $v^2-27Di^2=4u^3$. In particular $u\ne0$, since $u=0$ would give $K=\mathbb Q(\sqrt{-3})$. Represent a chosen ideal class by a primitive positive form $(a,b,c)$ with $\gcd(a,3Dui)=1$, using the ideal $(a,(-b+\sqrt{-D})/2)$. Form the Eisenstein integer and its residue

$$G=g_0+g_1\omega,\quad g_0=(v+3ib)/2,\quad g_1=3ib,\qquad t=g_0/g_1\bmod a.$$

The parity follows from the two discriminants. A prime dividing $a$ and $b$ would divide $D$, so $g_1$ is invertible modulo $a$. The identities $b^2+D=4ac$ and $N(G)=u^3+27i^2ac$ ensure the symbol is defined. For this orientation the exact identity is

$$\boxed{\displaystyle \left(\frac{t+\omega}{a}\right)_3=\omega^{2\chi_E([(a,(-b+\sqrt{-D})/2)])}.}$$

The denominator denotes the full rational ideal $(a)$ in the Eisenstein ring. To prove the formula, let $x,y,z$ be the ordered roots and put $R=x+\omega^2y+\omega z$. The rotation multiplies $R$ by $\omega$. Direct expansion gives

$$2R^3=v+3(1+2\omega)(y-x)(z-x)(z-y)
       =v+3i(1+2\omega)\sqrt{-D}.$$

Fix $q^e\parallel a$. The form selects one of the two primes above $q$ in $K$. There $(\sqrt{-D}-b)/2$ vanishes modulo the prime. Consequently $R^3$ and $G$ have the same reduction even at $q=2$. For each Eisenstein prime above $q$, let $f$ be its residue degree. The base extension from $K$ to $K(\omega)$ has residue degree $f$ at the selected prime. Its relative Frobenius acts on $R$ by $\omega^{f\chi_E(\mathfrak q)}$. The finite-field Euler criterion gives exactly this value for the cubic residue symbol of $G$. Summing $f$ over the Eisenstein primes above $q$ gives two. Multiplicativity over all $q^e$ proves the formula with numerator $G$. [Kernel-checked resolvent identities](EisensteinResolvents.lean) · [M.-A. Knus on cubic resolvents](https://people.math.ethz.ch/~knus/papers/deg3.pdf) · [Class characters from the complex cubics](TraceFormClasses.md)

Every rational integer prime to $a$ has cubic symbol one over $(a)$. At a split prime its two symbols are conjugate. At an inert prime every nonzero rational residue is a cube in the quadratic residue field, since $q\equiv2\bmod3$. Scaling $G\bmod a$ by the rational inverse of $g_1$ therefore gives the stated numerator $t+\omega$. The Williams–Holte algorithm evaluates it without factoring $a$. I used the supplementary laws and the primary convention of Bach and Sandlund. [Algorithm and reciprocity, §§2–3](https://arxiv.org/pdf/1807.07719)

For a rank-one quadratic field there is exactly one complex cubic $E$ and one order-three line. Obtain its generator class by squaring the reduced primitive trace form of its real mirror cubic. The line lifts to order nine exactly when the displayed symbol equals one. If $U(X)$ counts rank-one fields through $D\le X$ and $V(X)$ counts those with an order-nine class, then

$$3V(X)-U(X)=2\operatorname{Re}\sum_{D\le X,\ r_1=1}\left(\frac{t_D+\omega}{a_D}\right)_3.$$

At higher ranks the same formula gives every entry of the character matrix. Reversing a line or a row orientation conjugates its symbols and preserves the zero test. [Proof that the trace and character matrix detects the next rank](TraceFormClasses.md)

## The exact distribution if the residue varies freely

For a prime $q\ne3$ define $n_q=q-(\frac{-3}{q})$. The admissible finite residues satisfy $t^2-t+1\ne0\bmod q$. Among them the three values $1,\omega,\omega^2$ occur respectively $n_q/3-1,\ n_q/3,\ n_q/3$ times.

Indeed, $t\mapsto (t+\omega)/(t+\omega^2)$ identifies the admissible residues, with infinity added, with a cyclic group of order $n_q$. At a split prime this is $\mathbb F_q^\times$ in either embedding. At an inert prime it is the group of elements of norm one in $\mathbb F_{q^2}^\times$. The ratio is a fractional linear map and its inverse sends each nonidentity group element to a rational residue. At a split prime the symbol is the $(q-1)/3$ power of this ratio, interpreted in the chosen embedding. At an inert prime it is the $-(q+1)/3$ power. Each is a character of order three. Removing infinity removes one occurrence of one.

In particular the complete sum of the symbol over admissible finite residues is exactly $-1$. For composite $a$ prime to three, the mean over all $t\bmod a$ coprime to the norm polynomial, meaning $\gcd(t^2-t+1,a)=1$, is

$$\prod_{\substack{q^e\parallel a\\3\nmid e}}\frac{-1}{n_q-1}.$$

The Chinese remainder theorem separates the primes. At $q^e$ the reading only depends on $t\bmod q$ and is raised to the power $e$. Exponents divisible by three give mean one.

There is also an exact local description of the residues that a cubic generator can produce. Suppose $q>3$ splits in $K$. Orient the cubic residue algebra by the chosen square root of its discriminant and write its Frobenius rotation as $j\in\mathbb F_3$. Up to rational translation and nonzero rational scaling, cubic elements form a projective line of directions. Among directions with $ui\ne0\bmod q$ each admissible $t$ of symbol $\omega^{2j}$ occurs **three times**, and no other $t$ occurs.

To verify the count, set $R'=x+\omega y+\omega^2z$. On directions the ratio $z_0=R/R'$ is a fractional linear coordinate over the algebraic closure. Its two linear forms are independent modulo constants in characteristic greater than three. At split Eisenstein primes the rational directions with $RR'\ne0$ correspond to $z_0^{q-1}=\omega^{2j}$. At inert Eisenstein primes they correspond to $z_0^{q+1}=\omega^{-2j}$ because the $q$th power interchanges $\omega$ and $\omega^2$. These descriptions follow by applying Frobenius to the ordered roots and the two linear forms. Cubing $z_0$ gives $(t+\omega)/(t+\omega^2)$ by the resolvent identity. Cubing has fibers of size three on each of the stated sets. The value $z_0^3=1$ corresponds to a zero discriminant of the generator and to the omitted infinite slope. For every $q>3$ all three character classes have an admissible finite slope. Thus a good local generator at a specified split prime always exists.

## Testing many fields at the same prime

Let $\mathcal P$ consist of the $J$ primes in $(Y,2Y]$, with $Y\to\infty$ and $Y=o(\sqrt X)$. For any weights $|g_D|\le2$ on negative fundamental discriminants through $X$, set $S=\sum_D g_D$. Then

$$\frac1J\sum_{q\in\mathcal P}
\left|2\sum_{D:\,q\ {\rm splits}}g_D-S\right|
\ll X\left(J^{-1/2}+Y/\sqrt X+1/Y\right).$$

In fact $2\,1_{\rm split}=1+(\frac{-D}{q})-1_{q\mid D}$. The ramified term costs $O(X/Y)$ per prime. For the character sums choose coefficients of modulus one to align their signs. Cauchy–Schwarz bounds the square of their sum by $4X$ times $\sum_{1\le D\le X}|\sum_q c_q(\frac{-D}{q})|^2$, after extending the original weights by zero. The diagonal contributes at most $JX$. For two different primes the product of their characters has a complete sum of zero over a period $qr$, so its incomplete sum has absolute value at most $4Y^2$. Dividing by $J$ after taking square roots gives the estimate. It works for any selected subfamily, including rank one, without a lower bound on its size.

At a split test prime choose a generator of $E$ with $ui\ne0\bmod q$, and choose the representing form with $q\parallel a$. Write $a=qm$. For $g_D=3\,1_{\rm order\ nine}-1$ on rank one and zero elsewhere, the estimate and the symbol identity give, for all but a vanishing fraction of the test primes,

$$3V(X)-U(X)=4\operatorname{Re}
\sum_{\substack{D\le X,\ r_1=1\\q\ {\rm splits}}}
       \left(\frac{t_D+\omega}{q}\right)_3
       \left(\frac{t_D+\omega}{m_D}\right)_3+o(X).$$

Here $t_D,m_D$ may depend on the selected $q$. One can subtract the complete admissible-residue mean $-1/(n_q-1)$ from the first factor at a further cost $O(X/Y)$. This gives a precise remaining question at a common test prime. One must bound the correlation of this centered local value with the cofactor value on the field-selected slopes. Changing the cubic generator within the same fixed field only samples slopes of the **same** local character, as the three-to-one formula proves.

### Size and existence of the representing form

Take a reduced form $(A,B,C)$ in the order-three class. Its Hessian identity gives $4A^3\ge D$ and reduction gives $A\le\sqrt{D/3}$ and $C\ll D/A$. The cubic coefficient count gives $A\ge\sqrt D/\log(2D)$ for all but $o(X)$ marked lines through $D\le X$. This follows by summing its dyadic bound $O(Z\log(2T)/T)$ at $T$ proportional to $\log Z$. [Hessian identity and small-norm count](LeastNormPrimeFactors.md)

Write $M=|3Dui|$. It suffices to take a generator for which $M$ is polynomially bounded in $X$ and $q$. Lemma 4.2 of Lemke Oliver and Thorne gives an integral basis of a cubic field whose conjugates are $O(D^{1/3})$. Lifting the three coordinates of a good residue modulo $q$ therefore gives an integral element whose conjugates are $O(qD^{1/3})$. Any lift of a generating residue generates this cubic field. Its polynomial coefficients and index have the required bound. Without a test prime, any nonrational vector of a reduced integral basis suffices. [Bounds for number-field integral bases](https://lemkeoliver.github.io/papers/25-NumberFieldBounds.pdf)

Use the vector $(x,y)$ with $y=1$, except when $Q(x,1)=Ax^2+Bx+C$ vanishes at both residues modulo two. In that case use $y=2$ and odd $x$, since primitivity then forces $A,B$ odd. At every odd prime dividing $M$ at most two residue classes of $x$ are forbidden. If the norm is to contain a prescribed split $q>3$, solve $Q(x,y)=0\bmod q$. Its nonzero square discriminant gives a simple finite root $r$, including the linear case $q\mid A$. Set $x=r+qk$. Exactly one residue of $k\bmod q$ makes $q^2$ divide the norm. At primes dividing $M$ the change from $x$ to $k$ is invertible. When $y=1$ the rule at two forbids at most one residue. When $y=2$ the parity condition does the same.

For $s$ sieving primes, inclusion–exclusion on an interval of $H$ consecutive $k$ gives the allowed residue density times $H$ with absolute error at most $3^s$. Each local density is at least $1/3$. Taking $H>9^s$ gives an allowed vector. For $q=X^{o(1)}$ the prime product divides $2Mq=X^{O(1)}$, so $9^s=X^{o(1)}$ by the elementary bound $s!\le\prod_{\ell\mid 2Mq}\ell$. Thus $|x|\le X^{o(1)}$. Without forcing a prime use $x=k$ in the sieve. Complete the primitive vector to a determinant-one integral basis. Its new leading coefficient is $a=Q(x,y)$. Uniformly $a\le D^{2/3}X^{o(1)}$. Outside $o(X)$ marked lines the bound improves to $D^{1/2}X^{o(1)}$. The construction retains both the original class and $q\parallel a$ in the prescribed-prime case. The common prime may grow as slowly as $\log\log X$.

Either prime of $K$ above $q$ can be prescribed. The two isotropic directions of $Q\bmod q$ give the two square roots of $-D$ as reduced middle coefficient. At a finite root $r$ the new middle coefficient modulo $q$ is $-(2Ar+By)/y$, by the determinant-one condition. If the desired direction is at infinity, first replace $(A,B,C)$ by $(C,-B,A)$ by a determinant-one basis change. This makes that direction finite and keeps the same coefficient size bounds.

## The two readings separately have uniform frequencies

There is an unconditional estimate on the actual fields. Take any fixed $\delta>0$ and $Y\to\infty$ with $Y\le X^{1/4-\delta}$. At a split prime $q$, use both orientations of the generator of the order-three line and both primes above $q$ independently. Give each of the four choices weight $1/4$. Let $C_{ij}(q)$ count rank-one fields with these weights when the symbol at $q$ is $\omega^i$ and the cofactor symbol is $\omega^j$. Here $i,j=0,1,2$. For all but a vanishing fraction of $q\in(Y,2Y]$,

$$
C_{ij}(q)=
\begin{cases}
 V(X)/6+o(X), & i+j=0\bmod3,\\
 (U(X)-V(X))/12+o(X), & i+j\ne0\bmod3 .
\end{cases}
$$

Every row and every column therefore sums to $U(X)/6+o(X)$. The two separate readings are uniform on the scale of the original field count. Independence on that scale would give $U(X)/18+o(X)$ in every cell. For **any one cell** this last assertion is equivalent to the missing order-nine balance $3V(X)-U(X)=o(X)$. These absolute errors also apply if rank-one fields have zero density.

Here is the counting argument for the uniform marginals. On any complex cubic field $E$ put $F_q(E)=2$ when $q$ splits completely, $-1$ when $q$ is inert, and zero otherwise. Allow arbitrary weights $|w_E|\le1$, selected before $q$, on all complex cubic fields through absolute discriminant $X$. Then for every $\eta>0$,

$$\frac1J\sum_{q\in\mathcal P}\left|\sum_E w_E F_q(E)\right|
\ll_\eta X\left(J^{-1/2}+X^{-1/12}Y^{-1/3}
                      +X^{-1/6+\eta}Y^{2/3}\right).$$

To prove this, apply the same sign alignment and Cauchy–Schwarz argument over the $O(X)$ complex cubic fields. The diagonal is $O(JX)$. For different $q,r$, expand $\sum_E F_q(E)F_r(E)$ into four cubic-field counts with local splitting conditions. In Bhargava, Taniguchi and Thorne's Table 1 the complete-splitting and inert main densities have ratio $1:2$, so the main term vanishes. The corresponding weighted secondary factor is $O(q^{-1/3})$. Indeed, after extracting a common bounded factor its numerator is $((1+q^{-1/3})^3-(1+q^{-1}))/3$. The four error terms are $O_\epsilon(X^{2/3+\epsilon}(qr)^{2/3})$. The two-prime sum is consequently $O_\epsilon(X^{5/6}Y^{-2/3}+X^{2/3+\epsilon}Y^{4/3})$. Taking square roots proves the estimate. Evaluate the published strict cutoff at $X+1/2$ for integer $X$. [Bhargava, Taniguchi and Thorne, Theorem 1.3 and Table 1](https://arxiv.org/pdf/2107.12819)

Apply the estimate twice. First give weight one to the unique complex cubic of every rank-one field with an order-nine class. Then use the complementary rank-one fields. For a set of $H$ fields in either application the elementary quadratic estimate gives $H/2+o(X)$ split quadratic fields at a typical common prime. On those fields the cubic is completely split or inert. The weighted cubic estimate gives twice the first count minus the second equal to $o(X)$. The counts are therefore $H/6+o(X)$ and $H/3+o(X)$. Averaging the two primes above $q$ gives each nonzero local exponent half the inert count. If the class lifts, the two exponents sum to zero. If it fails to lift, averaging the two orientations of the global line gives each nonzero sum with weight $1/2$, independently of the local orientation. This proves the cell formula. The exponent of a cofactor is determined by the chosen class and the chosen prime above $q$, so further choices of form representative leave these counts invariant.

## Testing several primes simultaneously

Fix $k\ge1$. Take an ordered tuple of distinct primes $q_1,\ldots,q_k$ in $(Y,2Y]$, where $Y\to\infty$ and $Y\le X^{1/(4k)-\delta}$ for some $\delta>0$. Use the fields of rank one where every $q_j$ splits. Average the $2^k$ local orientations and the two global line orientations with equal weight per field. Force each $q_j$ exactly once into $a$ and put $m=a/\prod_jq_j$. Read the $k$ prime factors and the cofactor as powers of $\omega$. For almost all such tuples, the total weight of any cell $(s_1,\ldots,s_{k+1})$ is

$$
\begin{cases}
V(X)/6^k+o(X),&\sum_j s_j=0\bmod3,\\
(U(X)-V(X))/(2\cdot6^k)+o(X),&\sum_j s_j\ne0\bmod3 .
\end{cases}
$$

Omitting **any one** reading leaves every cell of the remaining $k$ readings with weight $U(X)/6^k+o(X)$. All these projections hold unconditionally. The sum of half the absolute differences between the full table and the constant $U(X)/(3\cdot6^k)$ per cell is

$$\frac{|3V(X)-U(X)|}{3\cdot2^k}+o(X).$$

This follows by counting the $3^k$ cells with zero sum and the $2\cdot3^k$ with nonzero sum. It expresses the error in the order-nine transition as the joint error left after all proper projections have become uniform. [Finite projection identities](ClassSymbolProjection.lean)

For existence of one norm, lift a good generator simultaneously at the $k$ primes by the Chinese remainder theorem. To impose any chosen prime above each $q_j$, choose coordinates in which all the requested isotropic directions are finite. The determinant-one shear whose first column is $(1,h)$ misses them all for some $0\le h\le k$ when $Y>k$. Each prime prohibits at most one of these $k+1$ integers. In the new coordinates solve for the desired finite root simultaneously modulo $P=\prod_jq_j$. Set $x=r+Pl$ at the resulting root. For each $q_j$ just one residue of $l$ gives exponent greater than one. The earlier sieve applies with $k$ extra primes. For $Y=X^{o(1)}$ the same bound $D^{1/2}X^{o(1)}$ holds outside $o(X)$ marked lines, for fixed $k$.

For the counting proof define $f_0(q,E)$ as the indicator of complete splitting and $f_1(q,E)=f_2(q,E)$ as half the indicator that the prime is inert. These are the three local readings averaged over orientations, with zero weight when the quadratic field does not split. All have the same leading cubic-field density $c(q)=q^2/(6(q^2+q+1))$. For a prescribed list $s_1,\ldots,s_k$ center the product $\prod_j f_{s_j}(q_j,E)$ by subtracting $\prod_jc(q_j)$. Apply sign alignment and Cauchy–Schwarz over the complex cubic fields to these centered tests, indexed by prime tuples.

Two tuples sharing a prime account for $O_k(J^{2k-1})$ pairs, each of size $O(X)$. For disjoint tuples the leading term of the centered product cancels by the factorization of cubic local densities. The secondary term is $O_k(X^{5/6})$ because the fixed number of local densities is bounded. The error for at most $2k$ primes is $O_{k,\epsilon}(X^{2/3+\epsilon}Y^{4k/3})$ by Theorem 1.3. Thus the mean absolute discrepancy for any predetermined cubic weights of magnitude at most one is at most

$$O_{k,\eta}\!\left(X\left[J^{-1/2}+X^{-1/12}
                                  +X^{-1/6+\eta}Y^{2k/3}\right]\right).$$

Take $\eta$ sufficiently small for the stated range. As $c(q)=1/6+O(1/Y)$, each of the two rank-one subfamilies, of size $H$, contributes $H/6^k+o(X)$ to each set of prescribed prime readings for typical tuples. There are finitely many prescriptions for fixed $k$, so the exceptional sets can be combined. The global line orientation specifies the total exponent as before. Subtracting the chosen prime readings from that total gives the cofactor exponent and proves the full table. [Uniform cubic-field counts](https://arxiv.org/pdf/2107.12819)

## Examples and attribution

At $D=335$ a coprime form is $(14,1,6)$. The calculation gives $G=-29+3\omega$ and $t=9\bmod14$. The symbol of $9+\omega$ over $14$ is one, so the order-three class lifts. At $D=671$ the form $(20,-17,12)$ gives $t=3\bmod20$ and symbol $\omega$. Its class fails the same lift. Both class groups were independently certified. [Commands, census and kernel audits](EisensteinSymbolChecks.txt)

For $4<D\le120{,}000$ the Euclidean symbol, the factored Euler criterion and the separately computed Artin readings agreed on all 17,999 cubic pairs, with two distinct ideal norms tested per pair. All 36,472 certified quadratic class groups agreed with the resulting ranks. Ten fixed primes gave 63,528 split prime–field pairs at rank one, and all four orientations gave the required total in each pair. The exhaustive local checks included 252,214 admissible residues over 600 denominators and all 3,099 good projective generator directions in the 69 oriented cubic algebras tested. The finite rank-one signed sum was $-776$. The asymptotic marginal estimates above come from the published cubic-field counts.

For an independent simultaneous-prime check I divided the chosen quadratic class by the prescribed oriented prime ideals. I represented the remaining class at a norm coprime to all the test primes, reconstructed a single form by the Chinese remainder theorem, and verified its exact class by reduction. At primes $(5,7)$ I checked 19,896 orientations across 2,487 rank-one fields where both primes split. The 6,336 zero-sum choices were the eight orientations of the 792 fields with an order-nine class. At $(5,7,11)$ the 18,336 choices gave 5,536 zero sums, the sixteen orientations of 346 fields. These fixed small tuples illustrate the exact identities at a finite cutoff. The density estimates concern growing prime intervals.

I wrote the class formula, its slope distribution, the common-prime comparisons and the checks as Syxtek (Atlascassiel), working with Codex. The Lagrange resolvent, Artin reciprocity and the cubic Jacobi algorithm are classical. Berwick's correspondence supplies the real mirror fields. The Lean declarations cover the polynomial and finite-projection identities. The class-field interpretation, counting bounds and the passage to typical prime tuples are paper proofs. The full joint correlation estimate and the original odd-prime Cohen–Lenstra conjecture remain open.
