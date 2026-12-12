"""Exact tests for QuarticPolar.md. Run with Python 3. No external dependencies."""
import json
from collections import Counter
from functools import lru_cache
from math import isqrt

from itertools import product,combinations
from math import gcd,prod


def other(A,i):
    return prod(A[:i]+A[i+1:])


def polar(A,W):
    return (tuple(other(A,i)-W[i]**3 for i in range(4)),
            tuple(A[i]*W[i]**2-other(W,i) for i in range(4)))


def invariants(A,W):
    d,u = prod(A),prod(W)
    t = [a*x**3 for a,x in zip(A,W)]
    q = d+3*u-sum(t)
    c = sum(x*y for x,y in combinations(t,2))-3*u*(d+u)
    return q,c,d,u,t


def polynomial_test(A,W):
    q,c,d,u,t = invariants(A,W)
    P,U = polar(A,W)
    p2,u2 = polar(P,U)
    image,c2,*_ = invariants(P,U)
    assert image == q*(3*c+2*(d+3*u)*q-q*q)
    X = [x*y for x,y in zip(U,W)]
    assert sum(a*b for a,b in combinations(X,2)) == c+3*u*q
    for i in range(4):
        assert p2[i] == A[i]*(c+q*(d+t[i]))
        assert u2[i] == W[i]*(c+q*(u+t[i]))
        assert P[i]*A[i] == sum(X)-X[i]+q
    if q==0 and prod(P):
        g = gcd(*P,*U)
        if c:
            assert c2 == c**3 and (c*gcd(*A,*W))%g**3 == 0
            target = tuple(t//g for t in P+U)
            inverse = polar(target[:4],target[4:])
            prim = tuple(t//gcd(*A,*W) for t in A+W)
            out = inverse[0]+inverse[1]
            assert tuple(t//gcd(*out) for t in out) == tuple(
                (1 if c>0 else -1)*t for t in prim)
        else:
            assert prod(U)
            i,j,l,m = X
            assert (l+i+j)*(m+i+j)==i*i+i*j+j*j
    return q,c


def cone():
    count = 0
    for i,j,l in product(range(-15,16),repeat=3):
        if not i*j*l or not i+j+l:
            continue
        n,r = divmod(-i*j-i*l-j*l,i+j+l)
        if r or not n:
            continue
        W = (i,j,l,n)
        A = tuple(sum(W)-w for w in W)
        P,U = polar(A,W)
        if not prod(A)*prod(P):
            continue
        assert len(set(P+U))==1 and polynomial_test(A,W)==(0,0)
        count += 1
    return count


@lru_cache(None)
def split(m):
    r = abs(m)
    for p in (2,3,5):
        while r%p==0:
            r //= p
    ps = tuple(p for p in range(7,r+1) if r%p==0
               and all(p%i for i in range(2,isqrt(p)+1)))
    if prod(ps)!=r:
        return None
    return r,m//r,ps


@lru_cache(None)
def norm_count(n):
    t = isqrt(2*n)+1
    return sum(i*i+i*j+j*j==n for i,j in product(range(-t,t+1),repeat=2))


@lru_cache(None)
def lines(q,p):
    v,a,b,c = q
    return [(l,k) for l,k in product(range(1,p),repeat=2)
            if (a*l**3-b)%p==(a*k**3-c)%p==(a*l*k-v)%p==0]


def check_case(q,w,stats):
    v,a,b,c = q
    x,y,z = w
    m = a*b*c-v**3
    if not m:
        return
    f = split(m)
    if not f or f[0]==1 or gcd(f[0],v)!=1:
        return
    r,s,ps = f
    G = a*x**3+b*y**3+c*z**3-3*v*x*y*z
    j,rem = divmod(G,r)
    if rem or not j:
        return
    A = (s*a,s*b,s*c,j)
    W = (s*x,s*y,s*z,s*v)
    P,U = polar(A,W)
    D = (j*b*c-s*x**3,j*a*c-s*y**3,j*a*b-s*z**3)
    assert P == tuple(s*s*t for t in D)+(s**3*m,)
    g = gcd(r,*D)
    g0 = gcd(g,j)
    g1 = g//g0
    assert g == gcd(r,*P,*U) and g0 == gcd(r,x,y,z)
    assert j%(g0*g0)==0
    direct = 1
    grad = (a*x*x-v*y*z,b*y*y-v*x*z,c*z*z-v*x*y)
    for p in ps:
        hits = [(l,k) for l,k in lines(q,p) if (x+l*y+k*z)%p==0]
        direct *= len(hits)
        assert (g%p==0)==all(t%p==0 for t in grad)
        if g%p:
            assert len(hits)==1 and grad[0]%p
            assert hits[0]==tuple((t*pow(grad[0],-1,p))%p for t in grad[1:])
            stats['unique_primes'] += 1
        elif g0%p==0:
            stats['origin_primes'] += 1
            assert len(hits)==len(lines(q,p))
        else:
            assert len(hits)==(2 if p%3==1 else 0)
            stats['split_crossings' if len(hits) else 'inert_crossings'] += 1
    origins = sum((a*l**3-b)%g0==0 for l in range(g0))
    predicted = norm_count(g1)*origins
    assert predicted==6*direct
    stats['tuples'] += 1
    stats['lines_with_multiplicity'] += direct
    if g>1:
        stats['shared'] += 1
    if len(ps)>1:
        stats['composite_modulus'] += 1
    if not m%2 or not all(i%2 for i in w) or sum(i%2 for i in q[1:])!=1:
        return g,direct
    assert j%2==0
    odd = next(i for i in range(3) if q[i+1]%2)
    constant = 1-v*q[1+odd]-a-b-c+q[1+odd]
    h = (constant-2+x+y+z-w[odd])//2
    assert (-1)**(h%2) == -(-1)**((j//2)%2)
    stats['odd_signs'] += 1
    stats['odd_signs_with_lines'] += direct
    return g,direct


@lru_cache(None)
def even_mark(q,h):
    # 64 times the true period-four coefficient at 2*h. Here m is odd.
    v,a,b,c = q
    total = 0
    for x,y,z in product(range(4),repeat=3):
        m = a*b*c-v**3
        P = x*y*z
        S = x**3*b*c+y**3*a*c+z**3*a*b
        T = x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
        D = (S*S-6*v*v*P*S-4*m*T+3*v*P*P*(4*a*b*c-v**3))%16
        if D%4!=1 and D not in (8,12):
            continue
        tests = [(a,a*y*z-v*x*x),(b,b*x*z-v*y*y),(c,c*x*y-v*z*z)]
        if any(A%2==0 and (i%2!=D%2 or (D%2==0 and A%4==0)) for i,A in tests):
            continue
        total += (-1)**((h[0]*x+h[1]*y+h[2]*z)%2)
    return total


def parity_check(q,w,hits,counts):
    v,a,b,c = q
    m = a*b*c-v**3
    if m%2==0 or not hits:
        return
    x,y,z = w
    r,s,_ = split(m)
    j = (a*x**3+b*y**3+c*z**3-3*v*x*y*z)//r
    shifts = (j*b*c-s*x**3,j*a*c-s*y**3,j*a*b-s*z**3)
    h = tuple(i%2 for i in w)
    assert h==tuple((j*k-d)%2 for k,d in zip((b*c,a*c,a*b),shifts))
    coeff = even_mark(tuple(i%4 for i in q),h)
    if v%2==0:
        assert coeff == (32*(-1)**(j%2) if not any(d%2 for d in shifts) else 0)
    key = str((sum(h),j%2))
    counts[key]['patterns'] += hits
    counts[key]['coefficient_times_64'] += hits*coeff


def main():
    poly = Counter()
    for z in product(range(-2,3),repeat=8):
        q,c = polynomial_test(z[:4],z[4:])
        poly['total'] += 1
        if not q:
            poly['solutions'] += 1
            if prod(polar(z[:4],z[4:])[0]):
                poly['zero_multiplier' if not c else 'recovered'] += 1
    stats = Counter()
    parities = {str(k):Counter() for k in product(range(4),range(2))}
    values = [i for i in range(-4,5) if i]
    for v in range(1,5):
        for a,b,c in product(values,repeat=3):
            q = (v,a,b,c)
            m = a*b*c-v**3
            if not m or not split(m) or split(m)[0]==1 or gcd(v,split(m)[0])!=1:
                continue
            for w in product(range(-4,5),repeat=3):
                outcome = check_case(q,w,stats)
                if outcome is not None:
                    parity_check(q,w,outcome[1],parities)
    extra = Counter()
    tests = []
    for q,w in [((2,12,7,1),(-3,2,8)),((3,7,7,1),(-1,-1,5)),
                ((1,1,1,92),(1,1,92)),((1,1,1,92),(7,7,644)),
                ((1,1,1,92),(91,91,91))]:
        g,hits = check_case(q,w,extra)
        v,a,b,c = q
        x,y,z = w
        m = a*b*c-v**3
        j = (a*x**3+b*y**3+c*z**3-3*v*x*y*z)//split(m)[0]
        s = split(m)[1]
        assert polynomial_test((s*a,s*b,s*c,j),(s*x,s*y,s*z,s*v))[0]==0
        tests.append({'q':q,'w':w,'g':g,'patterns':hits})
    print(json.dumps({'polynomials':poly,'cone_family':cone(),
                      'integer_box':stats,'even_mark_groups':parities,'extra_cases':tests,'extra_stats':extra},
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
