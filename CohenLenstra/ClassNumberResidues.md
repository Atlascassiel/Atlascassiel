# Computing the trivial 3-Sylow event from integers

I expressed the class number modulo 3 using divisor sums and a quadratic character. The Sylow subgroup at 3 is trivial exactly when this residue is nonzero. I checked every fundamental discriminant $D<0$ with $|D|\le100{,}000$. This gives an arithmetic average one can try to estimate without computing a class group. The limit of that average is open here.

## The residue formula

For a positive integer $m$, set

$$K(m)=(-1)^m\sum_{\substack{d\mid m\\d\ {\rm odd}}}\chi_{-3}(d),\qquad
 B(n)=\sum_{\substack{x\in\mathbb Z\\3x^2<n}} K(n-3x^2).$$

The character $\chi_{-3}(d)$ takes the values $0,1,-1$ on residues $0,1,2$ modulo 3. Let $h(D)$ denote the class number and let $\chi_D(a)=(D/a)$ be the Kronecker symbol. The entries in the last column give $h(D)$ modulo 3.

| Discriminant | Input | Residue |
| --- | --- | --- |
| $D=-3,-4$ | Both class numbers are 1 | $1$ |
| Even fundamental $D<-4$ | $n=|D|/4$ | $B(n)$ |
| $D\equiv5\bmod 8$, $D<-3$ | $n=|D|$ | $-B(n)$ |
| $D\equiv1\bmod 8$ | $F=|D|$ | $\sum_{1\le a<F/2}\chi_D(a)$ |

For example, $D=-23$ gives $\sum_{a=1}^{11}\chi_{-23}(a)=3$. Its class number is divisible by 3. For $D=-11$, the three terms in $B(11)$ come from $x=0,\pm1$. They give $B(11)=K(11)+2K(8)=0+2=2$. Thus $-B(11)\equiv1$, which agrees with $h(-11)=1$.

## Why the theta formula works

Let $\theta(q)=\sum_{x\in\mathbb Z}q^{x^2}$, so $\theta(q)^3$ counts ordered representations by three squares, including their signs. Jacobi's product for $\theta$ has factors $(1-q^{2j})(1+q^{2j-1})^2$. To expand its cube modulo 9, use

$$L(z)=\frac{z-z^2}{1-z^3}=\sum_{d\ge1}\chi_{-3}(d)z^d,\qquad
V(z)=\frac{z+z^2}{1+z^3}=-L(-z).$$

Dividing the cube of $1-z$ by $1-z^3$ gives $1-3L(z)$. Dividing the cube of $1+z$ by $1+z^3$ gives $1+3V(z)$. Products of two corrections divisible by 3 vanish modulo 9. Consequently

$$\theta(q)^3\equiv\theta(q^3)\left[1+3\left(-\sum_{j\ge1}L(q^{2j})+
 2\sum_{\substack{u\ge1\\u\ {\rm odd}}}V(q^u)\right)\right]\pmod 9.$$

Each coefficient uses finitely many factors. I formalized the finite product identity over an arbitrary commutative ring of characteristic nine. [Lean proof](ThetaModNine.lean) · [Jacobi's theta product, DLMF 20.5.3](https://dlmf.nist.gov/20.5.E3)

Write $m=2^e v$ with $v$ odd and set $s(v)=\sum_{d\mid v}\chi_{-3}(d)$. In the parentheses, the coefficient of $q^m$ is $2s(v)$ for $e=0$, $s(v)$ for odd $e$, and $-2s(v)$ for positive even $e$. In each case it equals $K(m)$ modulo 3. Multiplication by $\theta(q^3)$ now gives

$$[q^n]\theta(q)^3\equiv [q^n]\theta(q^3)+3B(n)\pmod 9.$$

For squarefree $n>1$ with $n\ne3$, the first term on the right vanishes. Gauss's three-square formula gives $[q^n]\theta^3=12h(-4n)$ when $n\equiv1,2\bmod4$ and $24h(-n)$ when $n\equiv3\bmod8$. Dividing by 3 gives the two rows using $B(n)$. For the last row, apply Dirichlet's class number formula and pair residues under multiplication by 2. For odd $F=|D|$ this gives $(2-\chi_D(2))h(D)=\sum_{1\le a<F/2}\chi_D(a)$ for $D<-4$. Here $\chi_D(2)=1$. [Mosunov and Jacobson, Theorems 3.1 and 3.4](https://arxiv.org/pdf/1502.07953) · [Dirichlet's finite class number formula, Theorem 3.4.9](https://kimballmartin.github.io/ntii/chap3.pdf)

## What this leaves to estimate

Write $b_D$ for the residue from the table and $N(X)$ for the number of negative fundamental discriminants of absolute value at most $X$. The cosine of $2\pi b_D/3$ is 1 when $b_D=0$ and $-1/2$ otherwise. Thus the predicted trivial-group frequency $C_3=\prod_{j\ge1}(1-3^{-j})$ is equivalent to the single bounded average

$$\frac1{N(X)}\sum_{|D|\le X}\cos(2\pi b_D/3)\ \longrightarrow\ 1-\tfrac32 C_3.$$

The target is approximately $0.159811$. It requires a particular bias in the residues. At $X=100{,}000$ the exact average was $(11{,}500-18{,}892/2)/30{,}392=2{,}054/30{,}392$. I checked the three-square congruence at every positive index through the cutoff and tested each field against a quadratic-form class number. These computations leave the limiting bias undetermined. [Reproducible PARI computation](check-class-residues.gp)
