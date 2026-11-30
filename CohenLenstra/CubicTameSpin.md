# Three cubic ranks from a factorial test

For an imaginary quadratic field of discriminant $D<-4$, take primes $\ell\equiv1\bmod9$ that split in the field. I proved that a factorial test at $\ell$ succeeds with one of exactly three limiting frequencies.

| Original 3-Sylow group | Success rate over the eligible primes |
|:---|---:|
| Trivial | $2/3$ |
| Nontrivial and cyclic | $4/9$ |
| Noncyclic | $0$ |

Define $d=|D|$, $\chi(a)=(D/a)$, and let $u_a$ be the representative of $a/d\bmod\ell$ in $\{1,\ldots,\ell\}$. The test asks whether
\[
 V_\ell=\prod_{\substack{1\le a\le d\\(a,d)=1}}
                 ((u_a-1)!)^{-\chi(a)}
\]
is a **noncube in $\mathbf F_\ell^\times$**. It uses only the fundamental discriminant and the rational prime. Each limit in the table is taken first for one fixed field. The limiting proportion of fields in each row remains open. [Tame derivative and the two nontrivial rows](TameClassDerivatives.md) · [Exact factorial and norm calculations](check-cubic-spin.gp)

## The trivial group, including nonprincipal primes

The factorial identity for the tame derivative identifies its cubic character with that of $u^{-2h/n}$, where $h=h(K)$, $n$ is the class order of a prime over $\ell$, and $u$ is the unit residue of a generator of its $n$th power at the other place. Assume now $3\nmid h$. Peter Koymans and Peter Vang Uttenthal proved cubic spin cancellation over the primes with principal norm ideal in $K$. Their spin at a degree-one prime $\mathfrak P$ of $M=K(\mu_3)$ is the cubic residue of $\bar\pi$ modulo $\mathfrak P$ when $(\pi)=N_{M/K}\mathfrak P$. On principal primes the claimed proportion follows directly. The following translation of their sieve handles every ideal class. [Koymans and Vang Uttenthal, Theorem 1.2, §2.3 and Propositions 3.2–3.3](https://doi.org/10.1017/S0305004125000428)

Fix an ideal class of $M$ for $\mathfrak P$. Write $P=N_{M/K}\mathfrak P$. The image of the norm on class groups has order coprime to three. Choose a fixed $M$-ideal $\mathfrak c$ with $[N\mathfrak c]^3=[P]^{-1}$. It can be a degree-one prime away from the fixed modulus and discriminants. Indeed degree-one primes represent each ideal class by Chebotarev. At such a completely split rational prime its norm to $K$ is prime to the conjugate norm. Put $\mathfrak b=\mathfrak c^3$ and choose a generator $(\pi)=P(N\mathfrak c)^3$. The source spin $[\mathfrak b\mathfrak P]$ is defined, since this norm ideal is principal. Its numerator is $\bar\pi$. The fixed cube in the denominator contributes one to the cubic symbol, as $\bar\pi$ is coprime to $\mathfrak c$. Omit the finitely many primes with the same rational support.

Let $(\gamma)=(N\mathfrak c)^h$. A generator of $P^h$ is $\pi^h/\gamma^3$. Its conjugate at $\mathfrak P$ therefore has cubic character $[\mathfrak b\mathfrak P]^h$. Multiplication by $-2h$ is invertible modulo three. Consequently the factorial test fails precisely when this translated spin is one.

Here are the bounds needed for translation. Restrict $\mathfrak P$ to a fixed ray class which implements its ordinary ideal class and the congruence $\ell\equiv1\bmod9$. The extension $M(\mu_9)/M$ is abelian, so this takes a finite union of ray classes. Multiplication by $\mathfrak b$ sends each of these to a fixed ray class. Write $r$ for the indicator of the latter, using the notation of §3.2 of the source. In the Type I sum for the sequence $r(\mathfrak b\mathfrak a)[\mathfrak b\mathfrak a]$, change variables to $\mathfrak d=\mathfrak b\mathfrak a$. A condition $\mathfrak m\mid\mathfrak a$ becomes $\mathfrak b\mathfrak m\mid\mathfrak d$ and the norm cutoff is multiplied by $N\mathfrak b$. Proposition 3.2 is uniform in this divisor. In the Type II sum replace $\mathfrak m$ by $\mathfrak b\mathfrak m$ and give coefficient zero to ideals not divisible by $\mathfrak b$. These coefficients remain bounded by one, so Proposition 3.3 applies with the first norm cutoff multiplied by the fixed $N\mathfrak b$. The same Vinogradov sieve used for their Theorem 3.4 gives a power saving for the translated spin prime sum, with a constant allowed to depend on this field, class and modulus. A complex conjugate of a spin sum has the same bound. [Type I, Type II, and the sieve deduction in Theorem 3.4](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F8836B62AE3A482557F83E5E40F671/S0305004125000428a.pdf/elliptic-curves-and-spin.pdf)

Summing over the finitely many classes gives mean spin with real part tending to zero. Its real part is one when the residue is a cube and $-1/2$ otherwise. Degree greater than one contributes only $O_M(\sqrt Y)$ prime ideals up to norm $Y$. Each eligible rational prime has the same number of degree-one places, and the cube test is invariant under changing the place. Hence exactly one third of the eligible primes are cubes in the limit. This proves the first row. The argument also works with an additional fixed compatible abelian splitting condition over $M$ by the same ray indicators. No uniform spin error over varying imaginary fields is used.

## The missing two-prime average

Let $S_D$ denote the success rate in the table and $r$ the 3-rank. The three possible values give the exact indicator identities
\[
 \mathbf1_{r=0}=\frac{27}{4}S_D^2-3S_D,\qquad
 \mathbf1_{r=1}=\frac{27}{4}S_D-\frac{81}{8}S_D^2 .
\]
The square is the probability that two **independently chosen eligible primes in the same field** both pass. If averages are over imaginary fields through discriminant $X$, the first missing stationarity equation $P_1-\tfrac34P_0\to0$ is equivalent to
\[
 \frac{\mathbb E_X S_D^2}{\mathbb E_X S_D}\ \longrightarrow\ \frac{16}{27}.
\]
Here $\mathbb E_X S_D\ge(7-\mathbb E_X3^r)/9$ since this inequality holds at every rank. The Davenport–Heilbronn mean tends to two, giving a lower limit of at least $5/9$ for the denominator. The finitely many fields with extra units can be omitted in every limit. The first boundary alone does not fix the entire rank distribution. The exact count for a trivial 3-Sylow is the first displayed polynomial summed over the fields. [Lean indicator and first-boundary identities](CubicTameFrequencies.lean) · [Original rank boundary and conditional bounds](RingPrimeChanges.md)

I tested 1,059 eligible field–prime pairs through prime 12,000. I independently solved 267 principal-power norm equations. At $D=-47$ the class number is five. Of 23 principal primes, 16 passed. Of 89 nonprincipal primes, 62 passed. At $D=-87$ the class number is six. All 34 principal primes failed and 55 of 86 nonprincipal primes passed. At $D=-4027$ all 128 primes failed, as the noncyclic case requires. These numerical frequencies are finite observations. [Reproduce all nine fields](check-cubic-spin.gp)

Syxtek (GitHub **Atlascassiel**), with Codex. The spin cancellation estimates are due to Koymans and Vang Uttenthal. I applied their Type I and Type II bounds to the translated spin, connected it to the factorial test, and derived the three-rank and two-prime identities.
