"""Exhaust local residue boxes for generators of cubes of primitive ideals."""

from fractions import Fraction as F
from collections import defaultdict
from math import gcd, isqrt, prod


def local_state(p, y, a, x):
    delta = x*x - 4*a**3
    if delta % (y*y):
        return None
    disc = delta // (y*y)
    if p == 2:
        if disc % 4 != 1 and disc % 16 not in (8, 12):
            return None
    elif disc % (p*p) == 0:
        return None

    # Divide the generator by the common rational content at this prime.
    r = p if a % p == disc % p == 0 else 1
    if (r == p and a % (p*p) == 0) or x % r or y % r:
        return None
    u, v = x // r, y // r
    if v % p == 0:
        if a % p == 0:
            return None
        if p == 2:
            if (u - (disc % 2)*v) % 4 != 2:
                return None
        elif u % p == 0:
            return None
    if disc % p == 0:
        return 3 if p == 2 and disc % 16 == 8 else 2
    if p == 2:
        return 0 if disc % 8 == 1 else 1
    return 0 if pow(disc, (p-1)//2, p) == 1 else 1


def check_box(p, h):
    y = p**h
    period = y*y*(16 if p == 2 else p*p)
    counts = [0] * (4 if p == 2 else 3)
    for a in range(period):
        for x in range(period):
            state = local_state(p, y, a, x)
            if state is not None:
                counts[state] += 1
    base = 1 - F(2, p*p) + F(1, p**3)
    denom = p*p + p - 1
    weight = F(p*p - 1, denom) if h >= 2 else F(1)
    ram = (F(p-1, denom), F(2*p-1, denom), F(1, p+1))[min(h, 2)]
    expected = [(1-ram)/2, (1-ram)/2]
    expected += [ram/2, ram/2] if p == 2 else [ram]
    assert counts == [period**2 * base * weight * v / (y*y) for v in expected]
    print(f"p={p} h={h} cells={period**2} split/inert/ramified={counts}")
    return period**2


def check_averages():
    for p in (2, 3, 5, 7, 11, 13, 19, 31, 67, 101):
        denom = p*p + p - 1
        weight = F(p*p - 1, denom)
        base = 1 - F(2, p*p) + F(1, p**3)
        mass = (1-F(1,p), (1-F(1,p))/p, weight/(p*p))
        ram = (F(p-1, denom), F(2*p-1, denom), F(1, p+1))
        assert base * sum(mass) == (1-F(1,p*p))**2
        assert sum(t*r for t, r in zip(mass, ram)) == sum(mass)/(p+1)


def factor(n):
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def check_square_sieve(X, Y):
    # Keep large square divisors. They exercise the norm representation bound.
    mobius = []
    for j in range(1, isqrt(2*X)+1, 2):
        factors = factor(j)
        if all(v == 1 for v in factors.values()):
            mobius.append((j, (-1)**len(factors), len(factors)))
    candidates = fundamental = common = composite = large = 0
    representations = defaultdict(set)
    pooled = defaultdict(lambda: defaultdict(set))
    for y in range(1, Y+1):
        two_part = 2**factor(y).get(2, 0)
        for a in range(2, isqrt(2*X//3)+1):
            r = gcd(a, y)
            if any(v > 1 for v in factor(r).values()) or gcd((a//r)*(y//r), r) != 1:
                continue
            H = 4*a**3
            if H <= X*y*y:
                continue
            lo = 1 + isqrt(max(0, H-2*X*y*y-1))
            hi = isqrt(H-X*y*y-1)
            for x in range(lo, hi+1):
                if (H-x*x) % (y*y) or x % (r*r):
                    continue
                d = (H-x*x)//(y*y)
                if local_state(2, two_part, a, x) is None:
                    continue
                total = 0
                candidates += 1
                for j, mu, omega in mobius:
                    if d % (j*j):
                        continue
                    total += mu
                    common += gcd(j,y) > 1
                    composite += omega >= 2
                    assert gcd(gcd(j,a),y) == 1
                    if j**3 > X:
                        t = d//(j*j)
                        assert x*x + t*(y*j)**2 == H
                        representations[y,a,t].add((x,j))
                        large += 1
                    if Y*j**3 > X:
                        t = d//(j*j)
                        pooled[a,t][x,y*j].add((y,j))
                expected = all(p == 2 or v == 1 for p,v in factor(d).items())
                assert total == expected
                fundamental += total
    for (_,a,_), solutions in representations.items():
        assert len(solutions) <= 6*prod(v+1 for v in factor(4*a**3).values())
    reused = 0
    for (a,t), generators in pooled.items():
        assert len(generators) <= 6*prod(v+1 for v in factor(4*a**3).values())
        for (x,v), decompositions in generators.items():
            assert x*x + t*v*v == 4*a**3
            assert len(decompositions) <= prod(e+1 for e in factor(v).values())
            reused += len(decompositions) > 1
    assert min(common, composite, large) > 0
    print("square sieve X/Y/candidates/fundamental/shared modulus/composite/large",
          (X, Y, candidates, fundamental, common, composite, large))
    print("pooled large-square groups/generators used with multiple conductors",
          len(pooled), reused)
    return reused


if __name__ == "__main__":
    cases = [(2,h) for h in range(4)] + [(3,h) for h in range(3)]
    cases += [(5,0), (5,1), (7,0), (7,1)]
    cells = sum(check_box(p,h) for p,h in cases)
    check_averages()
    print(f"PASS {len(cases)} residue boxes, {cells} cells, 10 exact Euler averages")
    check_square_sieve(4000, 8)
    check_square_sieve(12000, 12)
    assert check_square_sieve(30000, 24) > 0
    print("PASS composite square-divisor sieve")
