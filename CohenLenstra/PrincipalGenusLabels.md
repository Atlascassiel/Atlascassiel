# How many norm labels survive when the field has no order-three class?

The rational norm test leaves many candidates even in fields whose class number is coprime to three. I obtained this lower bound for **every** imaginary quadratic field of fundamental discriminant $-d$. The distinct squarefree parts of the least norms of its *squared ideal classes* number at least $c_\epsilon d^{1/2-\epsilon}$, for each $\epsilon>0$. All of these labels are rational field norms. At least half of the quadratic fields, in the lower-density sense, have zero nonidentity order-three classes. Thus even an exact test for being a rational norm leaves almost a square root's worth of candidates on a positive fraction of fields with zero cubic marks. [The rational norm sieve and its connection to the conjecture](NormSquareclassCollisions.md)

For a small example take $K=\mathbb Q(\sqrt{-47})$. Its class number is five. The nonprincipal reduced forms, up to inversion, are $[2,1,6]$ and $[3,1,4]$. Their least norms 2 and 3 are norms of explicit elements of the field.

$$
 2=N_{K/\mathbb Q}\left(\frac{9+\sqrt{-47}}8\right),\qquad
 3=N_{K/\mathbb Q}\left(\frac{1+\sqrt{-47}}4\right).
$$

Neither class has cube equal to the principal class. In the finite census below, the field of discriminant $-521039$ has 128 different rational norm labels and zero order-three marks.

## An explicit bound before taking limits

Write $G$ for the class group, $h=|G|$, $h_2=|G[2]|$, and $T=\lfloor\sqrt{d/3}\rfloor$. The subgroup of squares $G^2$ has $h/h_2$ classes and is called the principal genus. Let $B_d$ count the distinct squarefree parts of their least ideal norms. Put $M(T)=\max_{1\le a\le T}2^{\omega(a)}$, where $\omega$ counts distinct prime divisors. Then

$$
 B_d \ \ge\ \frac{h^2}{4h_2^2 M(T)^2 T}. \tag{1}
$$

Choose one primitive least-norm integral ideal $I$ in each squared class. Binary quadratic reduction gives $a=N(I)\le T$. Write $I=(\gamma)J^2$ as fractional ideals for some integral $J$. Then $N(\gamma N(J))=a$. If $a=t w^2$ with $t$ squarefree, dividing this element by $w$ gives an element of $K$ with norm $t$. In particular $t$ and the squarefree part of the product of any two such labels pass every local norm test.

At most $2^{\omega(a)}$ primitive integral ideals have norm $a$. Inert primes cannot occur. A ramified prime must have exponent one and is forced. At a split prime, choose one of two prime ideals and its exponent is forced by $a$. For a given label $t$, at most $\lfloor\sqrt{T/t}\rfloor$ integers $a$ can contribute. If there are $B_d$ labels, their increasing sequence has $i$-th term at least $i$. Therefore

$$
 \frac{h}{h_2}
 \le M(T)\sum_{\text{labels }t}\sqrt{T/t}
 \le M(T)\sqrt T\sum_{i=1}^{B_d}i^{-1/2}
 \le 2 M(T)\sqrt{T B_d}.
$$

Squaring proves (1). There are at most $2^{\omega(d)}$ elements of $G[2]$ by the ramified-ideal representation. Both this bound and $M(T)$ are $O_\eta(d^\eta)$ for every $\eta>0$. Siegel's class-number lower bound gives $h\gg_\eta d^{1/2-\eta}$. Insert those estimates into (1) and take $\eta$ sufficiently small relative to $\epsilon$. The constant from Siegel's result is ineffective. Formula (1) can be evaluated directly for a specific field. [Ramified representative proof](NormSquareclassCollisions.md#an-equal-norm-factorization-in-one-field) · [Siegel's result, stated with its bounds in Beckwith's paper](https://link.springer.com/article/10.1186/s40687-017-0109-x)

Even after deleting every prime up to $Y$ from each label, at most $2^{\pi(Y)}$ original labels can give the same remaining label. The lower exponent $1/2-\epsilon$ persists whenever $\pi(Y)=o(\log d)$, including the range in the companion sieve. Davenport–Heilbronn gives mean $1/2$ for the number of nontrivial order-three inverse pairs. Each field with positive 3-rank contributes at least one. This proves the lower-density assertion for fields with zero marks. The remaining question is which of the many admissible least ideals actually have principal cube, and how often several distinct such labels occur together. [Cubic mean and modern error estimate](https://arxiv.org/pdf/2107.12819#page=1) · [Exact missing frequency](QuotientResidueTests.md#what-remains-at-three)

I enumerated the full square subgroup using invariant factors and quadratic form composition in 1,302 fields with $520000\le d\le524288$. The 776 fields with zero cubic marks had 23,714 squarefree labels in their squared classes. For each field I checked the subgroup size, its distinct reduced forms, the finite bound (1), and its complete order-three mark count. The executable example uses PARI/GP. [Code](check-principal-genus-labels.gp) · [Exact result rows](PrincipalGenusLabelExamples.txt)
