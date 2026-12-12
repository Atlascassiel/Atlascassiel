"""Finite tests for SlopePencils.md. Only the last experiment uses floating point."""
from collections import Counter
from itertools import product
import json
from math import ceil, cos, exp, fsum, gcd, isqrt, pi, sin

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))

def residue(x, p):
    return (x + p//2) % p - p//2

def a(h):
    return (0, 1, 0, -2, 0, 1)[h % 6]

def b(g):
    assert g > 0
    while g % 2 == 0:
        g //= 2
    t = 1
    while g % 3 == 0:
        g //= 3
        t *= 3
    return t if g == 1 else 0

def divisors(limit):
    acc = [0] * (limit+1)
    for d in range(1, limit+1):
        if b(d):
            for k in range(1, limit//d+1):
                acc[k*d] += b(d)*a(k)
    assert acc[1:] == [1]*limit
    return {'integers': limit, 'gcd_6': [[d,b(d),a(6//d)] for d in [1,2,3,6]]}

def planes():
    stats = Counter()
    for p in [5, 11, 17, 23, 29, 41, 47, 53]:
        assert prime(p) and p % 3 == 2
        for l in [1, 2, p-1]:
            k = pow(l,-1,p)
            # v=a=1, b,c are 1 mod 7 and the required cubes mod p.
            B, C = (1+7*((pow(t,3,p)-1)*pow(7,-1,p) % p) for t in [l,k])
            assert (B*C-1) % (7*p) == 0
            u = (6+l)*pow(7,-1,p) % p
            v = (k-8)*pow(7,-1,p) % p
            f = Counter()
            for x,y,z in product(range(-8,9), range(-5,6), range(-5,6)):
                n = (x,x+7*y,x+7*z)
                X,Y,Z = 7*x, 6*x+n[1], n[2]-8*x
                scale = pow(7, -1, p)
                r,s = scale*(Y-u*X) % p, scale*(Z-v*X) % p
                ok = (n[1]-l*x) % p == (n[2]-k*x) % p == 0
                assert ok == (r == s == 0)
                if ok:
                    assert (B*x*n[2]-n[1]**2) % (7*p) == 0
                    assert (C*x*n[1]-n[2]**2) % (7*p) == 0
                    stats['on_line'] += 1
                f[r,s] += 1 + (x*y+z+9)**2 % 13
                stats['weighted_points'] += 1
            for i,j in [(0,1),(1,0),(-2,1),(1,3),(1,-1)]:
                T = Counter()
                for (r,s),weight in f.items():
                    T[(i*r+j*s) % p] += weight
                assert T[0] >= f[0,0] > 0
                for h in [1,2,p-2]:
                    k2 = (h+1) % p
                    coeff = [0]*p
                    check = [0]*p
                    for t in range(1,p):
                        coeff[h*t%p] += T[t]
                        coeff[k2*t%p] -= T[t]
                    for (r,s),weight in f.items():
                        check[h*(i*r+j*s)%p] += weight
                        check[k2*(i*r+j*s)%p] -= weight
                    assert coeff == check
                    stats['exact_phase_differences'] += 1
    return dict(stats)

def spectra():
    stats = Counter()
    for p in [10007, 10037, 10061]:
        assert prime(p)
        for u0,v0 in [(0,0), (2,-6), (p//3,p//4), (152,925)]:
            u,v = u0+1, v0-2
            H = 41
            assert H*80 < p//2
            triples = {}
            for y,z in product(range(-20,21), range(-14,15)):
                x0 = residue(-u0*y-v0*z,p)
                if abs(x0)>80 or not (y or z):
                    continue
                x = residue(-u*y-v*z,p)
                assert x == x0-y+2*z
                g = gcd(x0,y,z)
                assert g == gcd(x,y,z) and g < H
                triples[y,z] = (x0,g)
                stats['vectors'] += 1
            coeff = Counter()
            for (y,z),(x0,g) in triples.items():
                for h in range(1,H+1):
                    key = residue(h*y,p),residue(h*z,p)
                    if key not in triples:
                        continue
                    x1,g1 = triples[key]
                    assert key == (h*y,h*z) and (x1,g1) == (h*x0,h*g)
                    coeff[key] += b(g)*a(h)
                    stats['retained_multiples'] += 1
            assert all(coeff[t]==1 for t in triples)
    return dict(stats)

def remainder(poly, divisor):
    res = list(poly)
    assert divisor[-1] == 1
    while len(res) >= len(divisor):
        n = len(res)-len(divisor)
        t = res[-1]
        for i,k in enumerate(divisor):
            res[i+n] -= t*k
        assert res.pop() == 0
    return res

def phi_two_primes(d,p):
    # Phi_(2dp)(X)=Phi_(dp)(-X), d,p distinct odd primes.
    a = [int(i%p == 0) for i in range((d-1)*p+1)]
    den = [1]*d
    q = [0]*((p-1)*(d-1)+1)
    for j in reversed(range(len(q))):
        q[j] = a[j+d-1]
        for i in range(d):
            a[j+i] -= q[j]*den[i]
    assert not any(a)
    return [c*(-1)**i for i,c in enumerate(q)]

def marked():
    total = unscaled_failures = 0
    d,K = 7,2
    for p in (5,11):
        r,L = p*d,p*d*K
        cyclo = phi_two_primes(d,p)
        assert not any(remainder([-1]+[0]*(L-1)+[1],cyclo))
        # W columns (7,0,0),(6,1,0),(-8,0,1), actual line (1,2,1/2).
        u,v = 8*pow(d,-1,p)%p,(pow(2,-1,p)-8)*pow(d,-1,p)%p
        samples = [(0,0,0),(1,1,1),(3,-4,10),(-1,6,13),(5,12,-2),(1,2,3),(6,3,9)]
        for y,z in product(range(p),repeat=2):
            x = (-u*y-v*z)%p
            S = (d*x+6*y-8*z,y,z)
            roots = [(i,j,k) for i,j,k in product(
                *(range(s%p,L,p) for s in S)) if (i+j+k)%d==0]
            assert len(roots)==K**3*d*d
            # Group the mark transform by the residue of w modulo K.
            weights = {}
            for i,j,k in product(range(K),repeat=3):
                weights[i,j,k] = sum((1+2*a+b+3*c)*(-1)**(i*a+j*b+k*c)
                                     for a,b,c in product(range(K),repeat=3))
            for a,b,c in samples:
                rhs = [0]*L
                for i,j,k in roots:
                    rhs[(-i*a-j*b-k*c)%L] += weights[i%K,j%K,k%K]
                lhs = [0]*L
                if (a-b)%d == (a-c)%d == 0:
                    mark = 1+2*(a%K)+b%K+3*(c%K)
                    phase = -(S[0]*a+S[1]*b+S[2]*c)
                    lhs[phase*pow(K*d,-1,p)%p*K*d] = K**3*d*d*mark
                    bad = [0]*L
                    bad[phase%p*K*d] = K**3*d*d*mark
                    if remainder(bad,cyclo) != remainder(rhs,cyclo):
                        unscaled_failures += 1
                assert remainder(lhs,cyclo)==remainder(rhs,cyclo)
                total += 1
    assert unscaled_failures > 0
    return {'identities':total, 'failed_without_scale':unscaled_failures}

def wrap():
    p = 10007
    m = isqrt(p)+1
    r = residue(-m*m,p)
    assert m == 101 and r == -194 and abs(r) < 2*m
    assert r != -m*m and gcd(r,m) == 1
    return {'p':p,'multiplier':m,'before':[-m,1,0],'after':[r,m,0]}

def sections():
    # A shifted Gaussian has an independently computable planar integral.
    r, K, N = 5, 2, 4.5
    center = (0.15,-0.21,0.33)
    marks = list(product(range(K),repeat=3))
    def P(x,y,z):
        a1,a2,a3 = x%K,y%K,z%K
        return 1+2*a1+a2+3*a3+4*a1*a2*a3
    direct = fsum(P(x,y,z)*exp(-pi*sum((i/N-t)**2 for i,t in zip((x,y,z),center)))
                  for x,y,z in product(range(-24,25),repeat=3)
                  if (y-2*x)%r == (z-3*x)%r == 0)
    M = N**3/r**2 * sum(P(*m) for m in marks)/K**3
    def one(w):
        norm = sum(i*i for i in w)**0.5
        alpha = N*norm/(K*r)
        mu = sum(i*t for i,t in zip(w,center))/norm
        def G(t):
            def marked_slice(m):
                phase = sum(i*j for i,j in zip(w,m))%K/K
                return P(*m)/alpha*fsum(exp(-pi*((t+phase+j)/alpha-mu)**2)
                                       for j in range(-26,27))
            return N**3/(r**2*K**3)*fsum(marked_slice(m) for m in marks)
        x,y,z = w
        g = gcd((x+2*y+3*z)//r,y,z)
        return b(g)*(G(1/6)-G(1/3))/2
    rows = [w for w in product(range(-9,10),repeat=3)
            if 0<sum(x*x for x in w)<=81 and (w[0]+2*w[1]+3*w[2])%r==0]
    recovered = fsum(one(w) for w in rows)
    assert abs(recovered-(direct-M))<1e-10 and abs(recovered)>0.01
    return {'vectors':len(rows),'direct_gap':round(direct-M,9),
            'real_section_sum':round(recovered,9)}

def windows(p):
    # Nonnegative artificial density in two variables depending only on the first.
    # The second variable cancels. Reverse each nonzero modular multiplier.
    assert prime(p)
    delta = p**(-0.4)
    amps = {1:2, 3:3, 6:5, 10:4}
    def density(t):
        angle = 2*pi*t/p
        return 20+sum(c*cos(i*angle) for i,c in amps.items())+sin(3*angle)
    def bump(t):
        return exp(-1/(1-t*t)) if abs(t)<1 else 0.0
    size = 12000
    points = [(-1+(2*i+1)/size) for i in range(size)]
    norm = 2*fsum(bump(x) for x in points)/size
    def transform(freq):
        return 2*fsum(bump(x)*cos(2*pi*freq*delta*x) for x in points)/(size*norm)
    phi = {h:transform(h) for h in range(1,11)}
    weights = []
    for center,sgn in [(1/6,1),(1/3,-1)]:
        for j in range(ceil((center-delta)*p),ceil((center+delta)*p)):
            assert 0<j<p
            weights.append((j,sgn*bump((j/p-center)/delta)/(2*norm*delta*p)))
    direct = []
    for m in range(1,11):
        if not b(m):
            continue
        inv = pow(m,-1,p)
        direct.append(b(m)*fsum(w*(density(j*inv%p)+density(-j*inv%p)) for j,w in weights))
    value = fsum(direct)
    predicted = fsum(c*b(m)*a(i//m)*phi[i//m] for i,c in amps.items()
                     for m in range(1,i+1) if i%m==0)
    # Include every modular alias up to 256 in the scaled transform.
    # For the first prime, omitting them changes the answer by about 7.7e-6.
    cutoff = int(256/delta)
    def full(i,m):
        start = (i*pow(m,-1,p)+cutoff) % p - cutoff
        return fsum(a(h)*transform(abs(h)) for h in range(start,cutoff+1,p) if a(h))
    corrected = fsum(c*b(m)*full(i,m) for i,c in {0:20,**amps}.items()
                     for m in range(1,11) if b(m))
    assert abs(value-corrected)<1e-9
    if p==10007:
        assert 7e-6<abs(value-predicted)<8e-6
    target = sum(amps.values())
    assert abs(value-target) < 1200*delta**2
    return {'prime':p,'residues':len(weights),'estimate':round(value,7),
            'alias_shift':round(corrected-predicted,10),'density_gap':target,'absolute_error':round(abs(value-target),7)}

if __name__ == '__main__':
    print(json.dumps({'exact':{'divisors':divisors(100000),'planes':planes(),
                               'spectra':spectra(),'wrap':wrap(),'marks':marked()},
                      'numerical_sections':sections(),
                      'numerical_windows':[windows(p) for p in [10007,1000037,10000019]]},
                     indent=2,sort_keys=True))
