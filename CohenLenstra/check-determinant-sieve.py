"""Finite tests of the prime weights, cosets and inclusion-exclusion formula.

This checks the local identities away from the asymptotic size cuts. It does
not estimate the error of imposing the remaining primes.
"""
from fractions import Fraction as F
from math import comb, gcd, prod
from random import Random
import json


def valuation(t,p):
    n = abs(t.numerator)
    d = t.denominator
    if not n:
        return float("inf")
    k = 0
    while n%p == 0:
        n //= p
        k += 1
    while d%p == 0:
        d //= p
        k -= 1
    return k


def divisible(t,p,e):
    return t.denominator%p != 0 and t.numerator % p**e == 0


def recover(t):
    v,a,b,c,x,y,z = t
    m = a*b*c-v**3
    if not m:
        return None
    Y = [F(g,m) for g in (a*y*z-v*x*x,b*x*z-v*y*y,c*x*y-v*z*z)]
    if min(Y)<=1 or max(Y)>120:
        return None
    u = F(v*(x**3*b*c+y**3*a*c+z**3*a*b)-x*y*z*(2*a*b*c+v**3),m*m)
    D = (u*u-4*prod(Y))/(v*v)
    if -D<=3*max(Y)**2 or -D>2**17:
        return None
    rows = [(r,q,(2*r*n+u*q)/v) for r,q,n in zip(Y,(a,b,c),(x,y,z))]
    return m,D,rows


def prime(rows,D,p):
    """Core local tests, independent of the middle coefficients."""
    if D.denominator%p==0:
        return False
    if p==2:
        r = D.numerator*pow(D.denominator,-1,16)%16
        if r%4!=1 and r not in (8,12):
            return False
    elif divisible(D,p,2):
        return False
    for Y,q,w in rows:
        if Y.denominator%p==0:
            return False
        if divisible(Y,p,1):
            ram = divisible(D,p,1)
            if (q%p==0)!=ram or (ram and divisible(Y,p,2)):
                return False
    return True


def row_count(row,D,primes):
    Y,q,w = row
    def passes(ell,p):
        e = valuation(Y,p)
        return (divisible(ell*ell-D,p,e+2*(p==2)) and
                divisible(q*ell-w,p,e+(p==2)))
    N,r = 1,0
    for p in primes:
        M = p**valuation(2*Y,p)
        if M == 1:
            continue
        roots = [a for a in range(M) if passes(a,p)]
        assert len(roots)==1, (Y,q,w,D,p,roots)
        r += N*((roots[0]-r)*pow(N,-1,M)%M)
        N *= M
    def allowed(a):
        return 0<abs(a)<Y and 4*Y*Y<a*a-D
    candidates = [a for a in range(-int(Y),int(Y)+1) if allowed(a)]
    direct = [a for a in candidates if all(passes(a,p) for p in primes)]
    via_crt = [a for a in candidates if a%N==r]
    assert direct==via_crt
    # The continuous allowed set consists of at most two intervals.
    # Check the two-unit error for the count without floating point.
    length_error = F(len(direct)*N)-2*Y
    gap = max(F(0),4*Y*Y+D)
    assert 2*N-length_error>=0 and (2*N-length_error)**2>=4*gap
    assert (-2*N-length_error<=0 or (-2*N-length_error)**2<=4*gap)
    return N,direct


def sample():
    values = (6,5,1,7,47,-51,-3)
    m,D,rows = recover(values)
    assert D==-45131 and m==-181
    small = (2,3,5)
    assert all(prime(rows,D,p) for p in (*small,23,29,31,181))
    data = [row_count(row,D,small) for row in rows]
    raw = prod(len(lst) for _,lst in data)
    weight = F(1,m*m)*prod(F(N,1)/(2*r[0]) for (N,_),r in zip(data,rows))
    assert raw==20677 and weight==F(1,677399197)
    assert 37 in data[0][1] and 31 in data[0][1]
    survival = {}
    for p in (23,29,31,181):
        small += (p,)
        data = [row_count(row,D,small) for row in rows]
        multiplicity = prod(len(lst) for _,lst in data)
        d = prod(q**valuation(m,q) for q in small)
        current = F(d*d,m*m)*prod(F(N,1)/(2*r[0]) for (N,_),r in zip(data,rows))
        survival[p]=dict(triples=multiplicity, weight=str(current),total=str(current*multiplicity))
    assert [e for _,e in data]==[[31],[-43],[-37]]
    assert current==1 and survival[23]["triples"]==29*31
    # Mixed corrections on all subsets, independent of the order of the primes.
    extra = (23,29,31,181)
    def subsets(n):
        return [i for i in range(1<<len(extra)) if i & n == i]
    def added(n):
        return tuple(p for i,p in enumerate(extra) if (n>>i)&1)
    def mixed(S,n):
        return sum((-1)**i.bit_count()*S[n^i] for i in subsets(n))
    totals = {}
    local = {}
    for n in range(16):
        primes = (2,3,5)+added(n)
        data = [row_count(row,D,primes) for row in rows]
        d = prod(p**valuation(m,p) for p in primes)
        totals[n] = F(d*d,m*m)*prod(F(N*len(lst),1)/(2*r[0]) for (N,lst),r in zip(data,rows))
        local[n] = prod(((1-F(1,p*p))**4 for p in added(n)),start=F(1))
        assert mixed(local,n) == prod(((1-F(1,p*p))**4-1 for p in added(n)), start=F(1))
        assert sum(mixed(totals,i) for i in subsets(n))==totals[n]
    corrections = {str(added(n)):str(mixed(totals,n)) for n in range(16) if mixed(totals,n)}
    assert corrections == {"()":"1/32761","(181,)":"32760/32761"}
    return dict(tuple=values, D=int(D), primes=[2,3,5], triples=raw,
                weight=str(weight), total=str(weight*raw), added_primes=survival, subsets=16, nonzero_corrections=corrections)


def main():
    rng = Random(45131)
    prime_list = (2,3,5,7,11,13)
    examined = checked = fractional = nonunit = failures = accepted = 0
    for _ in range(1000000):
        t = (rng.randint(1,12),*(rng.choice((-1,1))*rng.randint(1,9) for _ in range(3)),
             *(rng.choice((-1,1))*rng.randint(1,65) for _ in range(3)))
        data = recover(t)
        if not data:
            continue
        m,D,rows = data
        examined += 1
        # First fix the primes dividing m. Other primes form the sieve.
        if any(m%p==0 and not prime(rows,D,p) for p in prime_list):
            continue
        bad = sum(not prime(rows,D,p) for p in prime_list if m%p)
        exact = int(bad==0)
        partial = 0
        for j in range(len(prime_list)+1):
            partial += (-1)**j*comb(bad,j)
            assert (-1)**j*(partial-exact)>=0
        assert partial==exact
        checked += 1
        if not exact:
            failures += 1
            continue
        for r in rows:
            row_count(r,D,prime_list)
        accepted += 1
        fractional += int(any(Y.denominator>1 for Y,q,w in rows))
        nonunit += int(gcd(m,2*3*5*7*11*13)>1)
    assert fractional>0 and nonunit>0 and failures>0
    print(json.dumps(dict(sample=sample(),seed=45131,draws=1000000,real_candidates=examined,
      inclusion_exclusion_checks=checked,sieve_rejections=failures,
      successful_local_tests=accepted,successful_rows=3*accepted,
      with_fractional_norms=fractional,with_tested_prime_dividing_m=nonunit),indent=2))


if __name__=="__main__":
    main()
