# One list of rational primes for every field in the sample

Fix an odd prime $p$ and $0<\eta<1$. For every sufficiently large $X$ there is a **single list of at most $\lceil12\log(2X)\rceil$ rational primes** that generates the whole $p$-Sylow subgroup in all but $O_{p,\eta}(X^\eta)$ imaginary quadratic fields of absolute discriminant at most $X$. In each field, take the classes of prime ideals above the listed primes and then take the $p$-primary part of the subgroup they generate. The list works simultaneously for all group orders and shapes.

The primes can be chosen from $[Y,2Y]$, where $Y=\lceil(p\log(2X))^{2+2p^2/\eta}\rceil$. Sampling that many primes independently and uniformly from the interval succeeds with probability $1-O_p(X^{-1})$. Repetitions can be discarded. Using that list to compute the frequencies gives a simultaneous error $O_{p,\eta}(X^{-1+\eta})$ relative to the actual quadratic-field frequencies. Their limits for individual $p$-groups are still unknown. [Full subgroup criterion](SmallPrimeSubgroups.lean) · [Earlier result using every prime below a cutoff](SmallPrimeGenerators.md)

## Why one list works

If the listed prime classes fail to generate the full $p$-part, an index-$p$ subgroup of the class group contains them all. This gives an unramified cyclic extension of degree $p$ of the quadratic field $K$. Over $\mathbf Q$ it is a dihedral extension $L$ of degree $2p$, with unique quadratic subfield $K$. Complex conjugation acts by inversion. Prime ideals at inert rational primes are principal, and those at ramified rational primes have order dividing two. Thus the quotient is detected precisely when some listed prime has nonidentity rotation Frobenius in $L/\mathbf Q$. That subset has $(p-1)/(2p)$ of the group elements.

The absolute discriminant of $L$ is $|D_K|^p\le X^p$. Every nontrivial subextension Galois over $\mathbf Q$ contains $K$, since a normal subgroup containing a reflection also contains every square in the odd rotation group. Apply Lemke Oliver and Smith's Theorem 1.9 with exceptional parameter $\eta/(2p)$. The bad fields of bounded degree and discriminant up to $X^p$ number $O_{p,\eta}(X^\eta)$. Each bad subfield occurring here determines $K$. Discard those quadratic fields. For every quotient in every remaining field their Proposition 1.10 applies, uniformly across the nonidentity rotations. Subtract the prime counts at $Y$ from those at $2Y$ and use the prime number theorem. The fraction of primes in the interval detecting a given quotient is $(p-1)/(2p)+o(1)$, hence at least $1/4$ for all sufficiently large $X$. [Lemke Oliver and Smith, Theorem 1.9 and Proposition 1.10](https://arxiv.org/html/2405.08383v1)

For each field there are at most $h(D_K)$ cyclic quotients counted up to their kernel. The imaginary quadratic class number bound $h(D)\ll\sqrt{|D|}\log(2|D|)$ shows that the total number of possible kernels below $X$ is at most $X^2$ for sufficiently large $X$. One quotient has probability at most $(3/4)^m$ of escaping $m$ independent trials. A union bound over all kernels in all remaining fields gives a failure probability at most $X^2(3/4)^m$. At $m=\lceil12\log(2X)\rceil$ this is $O(X^{-1})$. The field sample has size asymptotic to $3X/\pi^2$. This proves both the simultaneous generation and the frequency error. [Finite common-list argument in Lean](CommonPrimeLists.lean) · [Quadratic class groups and the field sample](SmallPrimeGenerators.md)

## How short can a shared list be?

For $p=3$ there is also a lower bound. Fix $B>0$ and suppose all listed primes are at most $(\log X)^B$. To miss at most $O(X^\eta)$ fields for a fixed $\eta<5/6$, the list length $m(X)$ must satisfy
$$
 \liminf_{X\to\infty}\frac{m(X)\log\log X}{\log X}\ \ge\ \frac1B .
$$

Indeed if $m\le(\theta/B)\log X/\log\log X$ for some $\theta<1$, the product of the distinct primes is at most $X^\theta$. Prescribe type $(111)$ at every one. The growing-prescription theorem gives at least $c_{\theta,\epsilon}X^{\min(9/10,7/6-\theta/3)-\epsilon}$ different fields with a nontrivial unramified cubic character killing **every one** of the listed prime classes. The exponent can be chosen greater than $\eta$. Every listed prime actually splits in these quadratic fields. Their failure is caused by the proper subgroup containing its classes. For the smaller product range $Q\le X^{4/5}$ the lower count is $c_\epsilon X^{9/10-\epsilon}$. [Growing prescriptions, proof and explicit field certificates](GrowingCubicPrescriptions.md)

## A check on 9,125 fields

I used one fixed ordering of primes between 401 and 800 for every field of absolute discriminant through 30,000. I computed class coordinates and reduced them modulo $p$. At 3 I independently tested every associated cubic field for an inert prime in each prefix of the list. The two tests agreed for every field and prefix.

| $p$ | Fields with nontrivial Sylow | Missed after 4 primes | After 8 | After 16 | After 32 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 3,290 | 626 | 118 | 6 | 0 |
| 5 | 1,942 | 197 | 25 | 1 | 0 |
| 7 | 1,236 | 119 | 7 | 1 | 0 |

The first 20 primes already sufficed for all three Sylows throughout this sample. I obtained unconditional PARI certificates for all 5,469 class groups whose class number had a factor 3, 5 or 7. The finite cutoff and prime list illustrate the criterion. The asymptotic proof gives its guarantee for sufficiently large $X$. [Full list and independent computations](check-common-split-generators.gp)

Syxtek (GitHub **Atlascassiel**), working with Codex. Lemke Oliver and Smith prove the Chebotarev estimate for almost all extensions. I applied it simultaneously to the cyclic quotients of the quadratic fields and compared the resulting list length with the prescribed-cubic lower bound.
