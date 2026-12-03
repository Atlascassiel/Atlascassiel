# An explicit class of order three throughout the sextic sector

There is an exact test without any slope restriction. If $F=4A^3-3B^2>1$ and $-3F$ is fundamental, the marked ideal constructed below has exact order three except on the two branches $F=3A\pm1$. Those branches have an explicit count of order $\sqrt X$. I verified the test on 44,590 representations, with both signs of the exception present. [Full criterion and count](#exact-criterion-without-a-sector-or-a-height-condition)

Take **any** positive integers $m,n,s$ with $m\ge3n$ and $n\le s\le12n/5$. Put

$$ F=(m^3-n^3-s^3)^2-4n^3s^3,\qquad D=-3F. $$

Whenever $D$ is a fundamental discriminant, the imaginary quadratic field $\mathbf Q(\sqrt D)$ has a specific ideal class of **exact order three**. The assertion includes even fundamental discriminants and every eligible slope. The number of distinct fields in this sector through $X$ is $O(X^{1/2})$. Their combined contribution to the unknown higher-rank excess is $o(X^{5/6})$, below the known secondary term of the full count. [Original problem](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [Earlier construction on selected slopes](SexticTransferLaw.md)

## The explicit class

Set $C=m+n$, $J=m^2+mn+n^2$, and

$$ A=s^2+Cs+J,\qquad B=s^3+2Cs^2+2Js+CJ,\qquad z=(3B+\sqrt D)/2. $$

The polynomial identity $F=4A^3-3B^2$ gives $\mathrm N(z)=3A^3$. The parity of $3B$ agrees with that of $D$ and $D\equiv(3B)^2\bmod4$, so $z$ belongs to the quadratic integer ring. Fundamentality gives $3\nmid F$, since $3\mid D$ and $9\nmid D$. Thus $3\nmid A$. An odd common prime of $A,B$ would have its square dividing $F$. If both were even, then $D/4=-3A^3+9(B/2)^2$ would be zero or one modulo four, contrary to the even fundamental discriminant criterion. Hence $\gcd(A,B)=1$. [Polynomial identity checked in Lean](SexticTransferLaw.lean)

Let $I=(3A,z)$. For a prime $q\mid A$, the trace $z+\bar z=3B$ is a $q$-adic unit. Consequently $q$ splits, and only one of its two prime ideals occurs in $(z)$. That ideal occurs with exponent $3v_q(A)$ by the norm formula. At three the unique ramified prime has exponent one in $(z)$ and two in $(3)$. It follows at each prime that $\mathrm N(I)=3A$ and $I^3=(3z)$. This calculation also treats $q=2$ when $2\mid A$.

To rule out a principal $I$, first bound $F$. Put $a=m^3$, $b=n^3$, $u=s^3$. Then $a\ge27b$ and $u\le14b$. It follows that $9(a-b-u)\ge4a\ge0$ and

$$729F=729((a-b-u)^2-4bu)\ \ge\ 144a^2-729\cdot56b^2\ \ge\ 88a^2.$$

Also $s\le4m/5$ and $n\le m/3$, giving $A<4m^2$. Thus $F>4A$ for every $m\ge4$. At $m=3$ the two possible pairs $(n,s)=(1,1),(1,2)$ give $(F,A)=(621,18),(292,25)$, both satisfying this inequality. Every nonrational quadratic integer has norm at least $|D|/4>3A$, from the square of its imaginary part. A rational integer has square norm, whereas $3A$ has odd valuation one at three. Therefore $I$ is nonprincipal and its class has exact order three. [Kernel-checked uniform height inequality](LocalMomentLimits.lean)

## Exact criterion without a sector or a height condition

More generally take **any** $A\ge1,B\ge0$ with $F=4A^3-3B^2>1$ and $D=-3F$ fundamental. The construction of $I$ and the proof of $I^3=(3z)$ above use only these conditions. Its class is principal **if and only if** $F=3A-1$ or $F=3A+1$. In every other case it has exact order three. This applies even if the coefficients are very large relative to $|D|$. The field $D=-3$ has extra units and is excluded from this criterion.

Suppose $I=(\alpha)$. The units are $\{\pm1\}$, so choose the sign of $\alpha$ to obtain $\alpha^3=3z$. Write $\alpha=(t+y\sqrt D)/2$ with integers $t,y$ and $\mathrm N(\alpha)=3A$. Taking the trace gives $t^3-9At=9B$, hence $t=3k$ for an integer $k$. The minimal-polynomial identity $\alpha^3=(t^2-3A)\alpha-3At$ gives $y(3k^2-A)=1$ by comparing the coefficients of $\sqrt D$. Thus $y=\pm1$. The norm gives $3k^2+Fy^2=4A$. Substitution forces $F=3A-y$. [Lean check of the trace and norm implication](LocalMomentLimits.lean)

Conversely suppose $F=3A+e$, $e=\pm1$. Factoring gives $3B^2=(A-e)(2A+e)^2$. Consequently $3(A-e)$ is a rational square that is an integer, hence an integer square. Its square root is divisible by three. This gives $A=3k^2+e$, $B=k(2A+e)$ for some integer $k\ge0$, and $F=9k^2+4e$. Set $\alpha=(-3k-e\sqrt D)/2$. Its parity and norm give an algebraic integer of norm $3A$. The trace and the $\sqrt D$ coefficient of its cube agree with those of $3z$. Hence $(\alpha)^3=I^3$ and unique factorization of ideals gives $(\alpha)=I$. [Two polynomial factorizations checked in Lean](LocalMomentLimits.lean)

### Counting the principal exceptions

The principal representations with $B\ge0$ and $F>1$ are parametrized uniquely by the surviving pairs $(k,e)$. Their discriminants $-3(9k^2+4e)$ are distinct. The signs occupy different residues modulo nine for $F$. For one sign the number through $|D|\le X$ is

$$ \frac{c_e}{\sqrt{27}}\sqrt X+O\!\left(\frac{\sqrt X}{\log X}\right),
\qquad c_e=\frac34\prod_{\substack{p\ge5\text{ prime}\\-e\text{ square mod }p}}(1-2/p^2). $$

Every odd $k$ passes the test at two. For even $k$, the fundamental-discriminant condition at two requires $k\equiv2\bmod4$ for $e=1$ and $k\equiv0\bmod4$ for $e=-1$. Three never divides $F$. For $p\ge5$, a square divisor $p^2\mid9k^2+4e$ excludes exactly two residues modulo $p^2$ when $-e$ is a square modulo $p$, and none otherwise.

For $k\le Y$ first sieve the primes through $P=\log Y$. Inclusion–exclusion and the Chinese remainder theorem give the finite product times $Y$ with error $O(3^{\pi(P)})=Y^{o(1)}$. Larger square divisors have prime $p\le3Y+2$. Their union costs $O(Y\sum_{p>P}p^{-2}+\pi(3Y+2))=O(Y/\log Y)$ by Chebyshev's prime bound. The tail of the main product has the same error or smaller. Replacing $Y$ by the last parameter satisfying $27k^2+12e\le X$ proves the formula. In particular, among distinct fields admitting any representation $4A^3-3B^2=F$, at most $O(\sqrt X)$ can lack a nonprincipal mark. Counting all fields admitting a representation, and counting the fields with independent marks, remain arithmetic questions.

The verifier tested all 44,590 eligible pairs with $A\le150$ on 43,987 distinct fields, including 8,887 even-discriminant representations. Exactly 11 marks were principal, five on the minus branch and six on the plus branch. The other 44,579 had exact order three. Through $k=100{,}000$ the two branches gave 62,225 and 67,111 fundamental discriminants respectively. Taking the rational finite product through 10,000 and bounding the remaining loss by $2/10{,}000$ gives $0.6221106\le c_-\le0.6222352$ and $0.6710032\le c_+\le0.6711375$. For example $A=2,B=3$ gives the principal mark at $D=-15$, and $A=4,B=9$ gives the principal mark at $D=-39$. The test concerns the marked ideal, so other representations of the same field may still supply a nonprincipal class. [Exact form, sieve and parameter checks](check-sextic-sector.gp)

## How much of the full family this construction reaches

The previous binary sextic with variables $s,v$ gives the same $F$ after replacing $m,n$ by $mv,nv$. Conversely $v=1$ realizes all positive triples in the stated sector. The height inequality implies $m\le Y=(729X/264)^{1/6}$ when $|D|\le X$. Each $m$ then allows at most $O(m)$ choices of $n$ and $O(m)$ choices of $s$. Counting triples gives the asserted upper bound $O(Y^3)=O(X^{1/2})$ for distinct fundamental discriminants.

For the original family $m=3n+10$ before absorption, the sharper bound is $O(X^{1/3}\log(2X))$ for **all** allowed slopes together. Indeed $nv\le Y$ and $s\le(12/5)nv$. For each $w=nv$ there are at most $\tau(w)$ choices of $(n,v)$, where $\tau$ counts positive divisors. The number of triples is at most $(12/5)\sum_{w\le Y}w\tau(w)\ll Y^2\log(2Y)$, by summing over the first divisor. Earlier work gives more than any fixed multiple of $X^{1/3}$ distinct discriminants in a dyadic window within the indicated subfamilies. These bounds allow a slowly increasing factor. [Lower bound from explicit slopes](SexticTransferLaw.md)

Write $r(D)$ for the 3-rank. Chan and Koymans give $3^{r(D)}\ll_\epsilon |D|^{\beta+\epsilon}$ for a fixed $\beta<0.32$. The sum of $(3^{r(D)}-3)\mathbf1_{r(D)\ge2}$ throughout even the enlarged sector is $O_\epsilon(X^{1/2+\beta+\epsilon})=o(X^{5/6})$. On the entire original slope family it is $O_\epsilon(X^{1/3+\beta+\epsilon})=o(X^{2/3})$. These bounds also hold on every subset selected by local tests. Thus the constructed fields give genuine order-three classes and can be retained in full in the alternative-rank construction, while the all-field frequency remains undetermined. [Chan and Koymans, Theorem 1.1](https://arxiv.org/pdf/2505.00611) · [Local moment obstruction](LocalMomentLimits.md)

## Direct checks

For each fundamental representation, PARI independently reduced the primitive form $[3A,3B,A^2]$ and its cube. In each case the form was nonprincipal and its cube was principal. Through $2^{26}$ I also certified the full class group of every distinct field.

| Upper bound for $\lvert D\rvert$ | Triples giving fundamental $D$ | Distinct fields with checked class of order three |
| ---: | ---: | ---: |
| $2^{20}$ | 6 | 6 |
| $2^{26}$ | 40 | 40 |
| $2^{32}$ | 269 | 269 |
| $2^{38}$ | 1,977 | 1,976 |

Among the 40 certified groups, 13 have 3-rank one and 27 have 3-rank two. For example, $(m,n,s)=(4,1,2)$ gives $D=-8979$ and class group $C_{12}\times C_2$, hence exact 3-primary group $C_3$. The triple $(6,2,3)$ gives $D=-95691$ and class group $C_{12}\times C_6$, hence $C_3^2$. The first field rules out a blanket rank-two conclusion for the expanded sector. Run `gp -fq check-sextic-sector.gp` to reproduce the counts, the exact-order tests and the small-field certificates. [PARI verifier](check-sextic-sector.gp)

Syxtek (GitHub account Atlascassiel), with Codex. The class-group rank bound is due to Stephanie Chan and Peter Koymans. The ideal class construction extends the earlier fixed-slope argument to all fundamental discriminants in this sector. Finding the higher-rank excess in the remaining fields is open.
