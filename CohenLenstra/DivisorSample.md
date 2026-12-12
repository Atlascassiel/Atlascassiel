# Two actual divisors with opposite signs

I next [bounded the weighted sum at one prime](PrimeProjections.md) and [shortened the period](ShortPeriods.md) by separating the terms with a square factor in the discriminant.

Syxtek (GitHub **Atlascassiel**), with Codex. December 12, 2026.

**The five last digits cancel exactly, but just two of them give divisors in the example below.** Those two have opposite signs and leave a nonzero sum. Even replacing a divisor by its complementary divisor can leave a bias. This rules out exact cancellation within each such pair. It leaves open the average over all inputs.

I use [the local formula at primes above 3](ExtraDigit.md), [the divisor parametrization](DivisorCharacters.md) and the coordinates of [Carlo Pagano, Part II, with Cogentic and Aletheia 2](https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/cohen_lenstra/second_moment_3_torsion.pdf). The algebra below gives a further restriction before enumeration and an exact way to state the remaining discrepancy. The local formula is a written proof for review. The finite example also uses direct counts independent of that formula.

## A pair that does not cancel

Take the prime cutoff $H=5$, the signed small-prime part $s=1$, coefficients $(v,a,b)=(1,1,2)$ and shortened frequency $w=(x,y,z)=(-19,21,9)$. Set
$$
\begin{aligned}
M&=ab=2,\qquad c=(sr+v^3)/M,\qquad m=abc-v^3=sr,\\
C(w)&=ax^3+by^3+cz^3-3vxyz,\\
F_1&=M(ax^3+by^3-3vxyz)+v^3z^3=45601=31\cdot1471 .
\end{aligned}
$$
The five lifts of $31\bmod360$ to modulus $1800$ give the following raw Fourier values. At 2, 3 and 5 the periods are 4, 3 and 25 respectively. These are sums before division by the cubes of the periods.

| $r$ | $c$ | $C(w)$ | $V_2$ | $V_3$ | $V_5$ | Divides $F_1$ |
|---:|---:|---:|---:|---:|---:|:---:|
| 31 | 16 | 34,100 | −4 | 3 | −100 | Yes |
| 391 | 196 | 165,320 | −4 | 3 | 25 | No |
| 751 | 376 | 296,540 | −4 | 3 | 25 | No |
| 1,111 | 556 | 427,760 | −4 | 3 | 25 | No |
| 1,471 | 736 | 558,980 | −4 | 3 | 25 | Yes |

The full set sums to zero after multiplying the three local factors. The positive divisors of $F_1$ are $1,31,1471,45601$. Exactly 31 and 1471 lie in the displayed class. Both are squarefree and prime to $30vM$. In each case there is exactly one [allowed line perpendicular to the frequency](DivisorCharacters.md#a-local-product-independent-of-the-recovered-coefficient). The cubic quotients $d=C(w)/m$ are 1100 and 380 respectively. Both are multiples of 5. Only the first is divisible by 25.

The two retained products with the line counts give $1200-300=900$. Retaining also the inverse squares of the divisors gives
$$
\frac{1200}{31^2}-\frac{300}{1471^2}
=\frac{2596320900}{2079451201}>0 .
$$
This is a test of the arithmetic factors. It omits the real transform and the large-height cutoffs. It makes no assertion that these two terms survive those cutoffs together or that their bias persists in a limit.

## A restriction before searching the divisors

Return to general $H\ge5$, $M=ab\ne0$ and $F_1\ne0$ as in [the shortened sum](NormSupport.md#the-remaining-sum). Let $P_H$ be the product of primes from 5 to $H$. Write
$$
g=\gcd(P_H,x,y,z),\qquad P=P_H/g .
$$
We may assume $s\mid F_1$ and $r>0$ has only prime factors above $H$. For a nonzero contribution,
$$
\boxed{\gcd(P_H,x)=\gcd(P_H,y)=\gcd(P_H,z)=g=\gcd(P_H,F_1/s).}
\tag{1}
$$
Indeed [the primitive sign formula](ExtraDigit.md#result-and-example) forces each prime in $P$ to divide none of the coordinates. The extra factor of every prime above 3 up to $H$ forces $P_H\mid d$ with $d=C(w)/(sr)$. The complementary integer
$$
h=F_1/(sr)=M d-z^3
$$
therefore satisfies $h\equiv-z^3\bmod P_H$. Now use $F_1/s=r h$ and $(P_H,r)=1$. In particular at every prime in $P$ the required exponent in $s$ is **exactly** the exponent in $F_1$, known before enumerating $r$.

## What to average

For fixed $v,a,b,x,y,z,s$ use the same candidate divisors as in [the divided search](NormSupport.md#the-remaining-sum), imposing (1) and retaining the original integrality and sign tests. Use $A_L$ for the sum over candidates with
$$
h\equiv-z^3\pmod {|M|P_H L},\qquad L\mid P .
$$
This one congruence imposes $P_H L\mid d$ as well as integrality of $d$. Keep every weight except the factors $1-p\,\mathbf1_{p^2\mid d}$ for $p\mid P$. In particular include the fixed powers in [the normalized factors](ExtraDigit.md#which-last-digits-cancel), all the local sums at primes of $g$, the factors at 2 and 3, the real transform, the inverse squares and the actual line counts. Use identical cutoffs for each $L$.

The signed contribution is exactly
$$
\sum_{L\mid P}\mu(L)L A_L.
$$
Here $\mu(L)=(-1)^{\#\{p:p\mid L\}}$ since $L$ is squarefree. Expand the product of the omitted factors and use $P_H\mid d$. For $P>1$ this equals
$$
\boxed{\displaystyle\sum_{L\mid P}\mu(L)L\left(A_L-\frac{A_1}{L}\right).}
\tag{2}
$$
The subtraction costs zero because $\sum_{L\mid P}\mu(L)=0$. The fraction $1/L$ is also the ratio of counts for complete lifts of the congruence. At each prime of $L$ exactly one of the next $p$ digits is prescribed and all such lifts are units there. For $P=1$ retain $A_1$ separately.

Thus the missing estimate concerns how the **weighted, permitted divisors** fill those classes on average over the other inputs. Even for $P=5$ the first table gives two divisors in the starting class and one in the distinguished lift, instead of the complete-lift proportion $1/5$. In the raw arithmetic example $A_1=-600$ and $A_5=-300$ including the common factor $25$, giving $A_1-5A_5=900$. No bound for the full average in [the required order of limits](HesseFrequencies.md#the-remaining-signed-count) follows from (2) alone. The second moment 6 at 3 and [the original distribution](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) are open.

## Reproduce the finite checks

[Program](check-divisor-sample.py) · [Exact output](DivisorSampleCheck.json)

Run **python -I -B check-divisor-sample.py** with assertions enabled and [check-ternary-mark.py](check-ternary-mark.py) and [check-divisor-characters.py](check-divisor-characters.py) alongside it. The program verifies both dependency hashes. For all five rows it counts the original accepted residues and sums their phases by averaging over scalar units. For the two divisors it enumerates the lines at each prime and compares the count with the multiplicity formula.

A separate finite box takes $v=1,3,5,7$, $1\le |a|,|b|\le3$, $|x|,|y|,z\le7$, $z>0$, $5\nmid xyz$ and $s=\pm1$. The program visits 123,512 choices of the six inputs with $F_1\ne0$. It retains $r>1$, $c,d\ne0$ and nonzero arithmetic weights. The enumeration uses the formula at 5 and direct local counts at 2 and 3. Of 2,904 surviving rows, 2,560 had the positive factor at 5 and 344 had the negative factor. Every group at fixed inputs, $s$ and $r\bmod180|M|$ contained just one retained divisor. The wider example above was found separately. Neither sample estimates the limiting frequencies.
