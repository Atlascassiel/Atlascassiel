# The full 3-Sylow group after a change at one prime

Fix an imaginary quadratic field $K$ of fundamental discriminant $D<-4$. Choose a rational prime $q$ split in $K$ with $q\equiv4$ or $7\bmod9$. Write $q=P\bar P$ and form the ray class group of modulus $P$, then quotient by the class of $\bar P$. Call its 3-Sylow group $B_q$ and write $A=\mathrm{Cl}(K)_3$ for the original group. Conjugation interchanges the two orientations and gives isomorphic groups.

I obtained the exact limiting distribution of $B_q$ over these primes for **every fixed $K$**. First choose an extension of $A$ by a cyclic group of order three uniformly from the extension classes with fixed endpoints. Then quotient the extension by one uniformly chosen element. The resulting finite group has the law of $B_q$. This includes the part of the prime's ray class that depends on the prime itself. Cubic spin cancellation controls that part. [Koymans and Vang Uttenthal, Theorem 1.4 and Propositions 3.2–3.3](https://doi.org/10.1017/S0305004125000428) · [Computation](check-one-cubic-kernel.gp)

## Recovering the original group from orders alone

Let $t=v_3(|A|)$. Take $x$ uniform in $A$ and independently take $\epsilon=1$ with probability $1/3$ and $\epsilon=0$ with probability $2/3$. Then

\[
 v_3(|B_q|)\ \stackrel{\mathrm{law}}=\ t-\log_3\operatorname{ord}(x)+\epsilon .
\]

For $x$ of order $3^k>1$, the $3^k$th power of a lift is uniform in the new kernel as the extension varies. Indeed one coordinate of $x$ attains order $3^k$, so its coefficient in that power is a unit modulo three. For $x=0$ the uniform lift is a uniform element of the kernel. The lifted order equals $\operatorname{ord}(x)$ if its final power is trivial and $3\operatorname{ord}(x)$ otherwise. This proves the formula.

The maximum valuation is $t+1$ and has probability $1/(3|A|)$. In the polynomial $\mathbb E[z^{v_3(|B_q|)}]$, divide by $(2+z)/3$. The coefficient of $z^{t-k}$ in the quotient is the exact fraction of elements of $A$ of order $3^k$. Adding the fractions through $k$ and multiplying by $|A|$ gives $|A[3^k]|$. These counts determine every cyclic factor. Thus the distribution of the **order** of the changed group determines the entire original Sylow group. All eligible primes have just one factor of three in $q-1$.

| Original group | Probabilities of valuations $0,1,2,3$ of the changed group |
|:---|:---|
| $C_9$ | $(12,10,4,1)/27$ |
| $C_3\times C_3$ | $(0,16,10,1)/27$ |

At $D=-419$, I found the four valuation counts $(160,143,43,14)$ in 360 eligible primes through 20,000. At $D=-4027$, they were $(0,224,132,13)$ in 369 primes. The two starting groups have the same order, nine. The full run checked 3,354 field–prime pairs, including original groups $C_{27}$ and $C_9\times C_3$. An independent enumeration checked the exact finite mass formula below through original order 243, covering 19 original and 30 resulting group types at that cutoff. Lean proved that equality of the order probabilities forces isomorphism even when the two original orders are initially unknown. [Order recognition in Lean](CubicKernelOrders.lean) · [PARI tests](check-one-cubic-kernel.gp)

## Why the extension and the quotient are random

Use a full cyclic basis $I_j$ for the ordinary ideal class group with orders $n_j$ and $(\alpha_j)=I_j^{n_j}$. Choose the ideals away from a fixed finite exceptional set. In the ray group the new local 3-primary generator $e$ has order exactly three. The relations become $n_j I_j=y_j e$, with $y_j$ the cubic logarithm of $\alpha_j\bmod P$, up to a common sign convention. The units of $K$ are $\{\pm1\}$ and are cubes. The ordinary factors prime to three can be eliminated since their diagonal entries are units over the 3-adic integers.

For the $3$-primary cyclic factors the $y_j$ are independent and uniform. The defining elements for those factors are independent in $K^\times/K^{\times3}$. If a product $\prod\alpha_j^{a_j}$ is a cube, take its ideal and extract its cube root. The result is a principal ideal with class coordinates $a_j n_j/3$, so $3\mid a_j$ for every such $j$. The independence persists in $M=K(\zeta_3)$ because $[M:K]=2$. Evaluate conjugate radicands at a degree-one prime $\mathfrak l$ of $M$ over $\bar P$. This computes the cubic symbols at the opposite place $P$, using the automorphism of $M$ fixing $\zeta_3$ and conjugating $K$.

The involution of $M/K$ acts by inversion on the cubic Kummer group and trivially on the elementary 3-part of the ordinary Hilbert class field after base change. It also acts trivially on $M(\zeta_9)/M$. The Hilbert 3-class field is unramified over $K$ and the cyclotomic cubic layer is totally ramified at three after base change to $M$. Indeed $M$ has local 3-adic degree dividing four, which cannot remove a factor of ramification index three. These observations and Chebotarev give joint uniformity of the $y_j$ and the ordinary 3-class of $\bar P$, including after the congruence condition on $q$. The full ordinary class can be restricted to one of its admissible classes to handle its prime-to-three component. Varying the vector $y_j$ on the 3-primary factors parametrizes $\operatorname{Ext}^1(A,C_3)$ once. Each choice of the original generators and of $e$ gives the same law of isomorphism types.

The remaining coordinate is the lift of $\bar P$ to the ray group. Fix its full ordinary class and the residue symbols of all $\alpha_j$. Write $J_x=\prod I_j^{-x_j}$ where $(x_j)$ represents this ordinary class. The missing coordinate is the cubic symbol of a generator of $\bar P J_x$ at $P$. It is **uniform among all three values**, conditional on the data just fixed.

Here is the translation needed for this assertion. Choose a fixed degree-one $M$-prime $\mathfrak b$ for which $J=N_{M/K}\mathfrak b$ has the class of $J_x$. Such an ideal exists because $\bar P$ is already a norm. Apply Chebotarev to the inverse class of a place over $\bar P$ and avoid the finite supports of the data. In particular $J$ is coprime to $\bar J$ and to the $I_j$. Let $(\gamma)=J_x/J$ and $(\pi)=\bar P J$. The desired generator is $\gamma\pi$. On omitting finitely many primes its cubic logarithm at $P$ differs from the logarithm of the spin $[\mathfrak b\mathfrak l]$ by two factors that can be fixed by ray classes of $\mathfrak l$:

- The cubic residue of $\bar\gamma$ at $\mathfrak l$ comes from a fixed abelian Kummer extension of $M$. Its conductor is coprime to $\mathfrak b$, since $\bar\gamma$ is a unit there and the residue characteristic is different from three.
- The factor $(\bar\pi/\mathfrak b)_3$ is fixed by the ray class of $N\mathfrak l$ modulo $\bar J$. Indeed two such norm ideals in the same ray class differ by a principal element congruent to one modulo $\bar J$. The remaining choice of generator is a cube unit. The pulled-back ray character has conductor coprime to $\mathfrak b$.

Refine to the resulting finite set of ray classes in $M$. Each modulus is coprime to $\mathfrak b$, which can also be chosen away from the fixed auxiliary primes in the spin estimates. Multiplication by $\mathfrak b$ sends each class to a ray class. In the Type I estimate change ideals $\mathfrak a$ to $\mathfrak b\mathfrak a$ and divisors $\mathfrak m$ to $\mathfrak b\mathfrak m$. In the Type II estimate absorb $\mathfrak b$ in one index and extend its coefficients by zero. Propositions 3.2 and 3.3 of Koymans and Vang Uttenthal are uniform in these divisors and coefficients. Their sieve then gives mean zero for the translated spin at primes. The conjugate sum also has mean zero, so each of the three values has frequency $1/3$ in each class. Each relevant rational prime has four degree-one places in $M$. Changing places preserves the isomorphism type used in the theorem. [Published estimates and sieve deduction](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F8836B62AE3A482557F83E5E40F671/S0305004125000428a.pdf/elliptic-curves-and-spin.pdf) · [Earlier cube-ideal translation](CubicTameSpin.md)

Thus, given the extension, the ordinary projection of $\bar P$ is uniform in $A$ and the lift is uniform in its three-element fiber. Eliminating the prime-to-three generators adds a fixed correction conditional on their residue data, which preserves this uniformity. This proves the full group law.

## A lower-degree change for the open quotient counts

Write $s_H(A)$ for the number of surjections onto a finite abelian 3-group $H$. The new prime law implies

\[
 \mathbb E_q\,s_H(B_q)=\frac1{|H|}\sum_{b\in H[3]}s_{H/\langle b\rangle}(A).
\]

For a surjection out of the extension, let $b$ be the image of its kernel generator. If $b=0$, one counts surjections from $A$. If $b\ne0$, first fix a surjection $A\to H/\langle b\rangle$. Each basis image has three lifts. Exactly one of the three equally likely relation coefficients matches any chosen lift at each basis factor. These counts cancel. Each resulting map onto $H$ descends across the randomly chosen quotient element with probability $1/|H|$. This proves the formula for each fixed $K$.

In particular $\mathbb E_q s_{C_9}(B_q)=(s_{C_9}(A)+2s_{C_3}(A))/9$. The known quadratic mean of $s_{C_3}(A)$ tends to one. The missing ordinary $C_9$ mean tends to one if and only if the new nonic mean tends to **$1/3$**. More generally, the limiting ordinary surjection means are one for all $H$ if and only if the corresponding changed means tend to $|H[3]|/|H|$ for all $H$. Induct on $|H|$ in the displayed identity. These prime averages are taken for each field before increasing the field cutoff. The changed nonic mean and the full conjecture are still open. [Ordinary quotient criterion for the exact target](ExactOrdinaryCriterion.lean)

## What distribution the conjecture predicts after the change

Write $\mu(B)=c/|\operatorname{Aut} B|$ for the original Cohen–Lenstra mass at three, with $c=\prod_{i\ge1}(1-3^{-i})$. If the original conjecture holds at three, the limiting mass of each changed group is

\[
 \nu(B)=\frac{3|B[3]|-1}{2|B|}\,\mu(B).
\]

There is an exact finite count behind the limit. Let $P(A,B)$ be the transition probability proved above, $|B|=3^b$, $T=|B[3]|$ and $L\ge\max(0,b-1)$. Then

\[
 \sum_{|A|\le3^L}\frac{P(A,B)}{|\operatorname{Aut} A|}
 =\frac{T-1+(T+1)\sum_{n=1}^{L+1-b}3^{-n}}
 {|B|\,|\operatorname{Aut}B|}.
\]

To count, mark the embedded $C_3$ in an intermediate group $E$. For fixed endpoints the number of extension classes is $|\operatorname{Hom}(A,C_3)|$. The automorphisms of an exact sequence fixing both endpoints have this same order. Orbit–stabilizer therefore gives intermediate weight $(|E[3]|-1)/|\operatorname{Aut}E|$ after summing over $A$, since the embedding is determined by the image of a generator. Next mark the chosen element to be removed. Its order is $3^n$, so $|A|=|B|3^{n-1}$. For each such $n$, the same endpoint count for $0\to C_{3^n}\to E\to B\to0$ cancels the number of generators and gives weight $3^{-n}\mathbb E(|E[3]|-1)/(|B|\,|\operatorname{Aut}B|)$. For $n=0$, the expected numerator is $T-1$. For $n\ge1$, the 3-rank rises by one precisely when all relation coefficients in a uniform extension are zero modulo three. Their probability is $1/T$. Thus $\mathbb E |E[3]|=T+2$. Summing proves the finite count and letting $L$ grow proves the multiplier. Passing from original field frequencies to bounded transition probabilities uses that $\mu$ has mass one. [Extension stabilizer calculation](ExtensionAutomorphisms.lean) · [Cohen–Lenstra measure and elementary divisor processes, Fulman and Kaplan](https://arxiv.org/abs/1803.03722)

Syxtek (GitHub **Atlascassiel**), with Codex. The analytic spin estimates are due to Peter Koymans and Peter Vang Uttenthal. I used them to control the ray lift on every admissible ordinary class and combined that lift with finite group counts to obtain the changed distribution.
