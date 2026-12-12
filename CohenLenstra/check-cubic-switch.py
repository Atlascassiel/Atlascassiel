"""Direct arithmetic checks for CubicSwitch.md. Use python -I -B."""
from collections import Counter
from itertools import product
import json


def norm(x, y):
    return x*x-x*y+y*y


def mult(a, b, p):
    x, y = a
    u, v = b
    return ((x*u-y*v) % p, (x*v+y*u-y*v) % p)


def power(a, n, p):
    result = (1, 0)
    while n:
        if n % 2:
            result = mult(result, a, p)
        a = mult(a, a, p)
        n //= 2
    return result


def encode(counts):
    return (counts[0]-counts[2], counts[1]-counts[2])


def local(p):
    unit = range(1, p)
    split = p % 3 == 1
    if split:
        zeta = next(k for k in unit if (k*k+k+1) % p == 0)
        def char(x):
            return [1, zeta, zeta*zeta % p].index(pow(x, (p-1)//3, p))

        def spin(x, y, h):
            a, b = (x+zeta*y) % p, (x+zeta*zeta*y) % p
            if a and b:
                return (char(a)-char(b)) % 3
            if h and a:
                return (char(h)-char(a)) % 3
            if h and b:
                return (char(b)-char(h)) % 3
            return None
    else:
        def spin(x, y, h):
            if x or y:
                return [(1, 0), (0, 1), (p-1, p-1)].index(
                    power((x, y), (p*p-1)//3, p))
            return None

    def weight(v, x, y, h):
        if (v**3+h*norm(x, y)) % p == 0:
            return spin(x, y, h)
        return None

    # Test the trace fibers against a direct cubic root count.
    traces = Counter()
    for x, y in product(range(p), repeat=2):
        n = norm(x, y) % p
        if n:
            traces[n, (2*x-y) % p, spin(x, y, 1)] += 1
    for n, t in product(unit, range(p)):
        roots = sum((z**3-3*n*z+n*t) % p == 0 for z in range(p))
        assert encode([traces[n, t, i] for i in range(3)]) == (roots-1, 0)

    def projective():
        for i in range(4):
            for rest in product(range(p), repeat=3-i):
                yield (0,)*i+(1,)+rest

    # Sum the nonzero multiples of every projective point exactly.
    support = []
    for v, x, y, h in projective():
        j = weight(v, x, y, h)
        if j is not None:
            support.append((v, 2*x-y, -x-y, h, j))
    totals = Counter(row[-1] for row in support)
    counts = Counter()
    for t, r, k, s in [(0, 0, 0, 0), *projective()]:
        count = [-totals[i] for i in range(3)]
        for v, m, n, h, j in support:
            if (t*v+r*m+k*n+s*h) % p == 0:
                count[j] += p
        expected = [0, 0, 0]
        j = weight(-t*pow(3, -1, p) % p, r, k, s)
        if j is not None:
            expected[-j % 3] = p*p
        assert encode(count) == encode(expected), (p, t, r, k, s, count, expected)
        if j is None:
            counts['zero'] += 1
        elif norm(r, k) % p:
            counts['unit'] += 1
        else:
            counts['axis'] += 1
    return dict(p=p, split=split, tested_trace_fibers=p*(p-1),
                projective_support=len(support), frequencies_including_origin=sum(counts.values()),
                nonzero_at_unit=counts['unit'], nonzero_at_axis=counts['axis'],
                zero=counts['zero'])


def rational_prime_symbol(x, y, p):
    if p % 3 == 2:
        return [(1, 0), (0, 1), (p-1, p-1)].index(
            power((x % p, y % p), (p*p-1)//3, p))
    root = next(k for k in range(1, p) if (k*k+k+1) % p == 0)
    def char(n):
        return [1, root, root*root % p].index(pow(n, (p-1)//3, p))

    return (char(x+root*y)-char(x+root*root*y)) % 3


def check_reciprocity():
    # Enumerate all signed primary generators of squarefree norm up to 500.
    from math import gcd, isqrt
    primes = [n for n in range(2, 501)
              if all(n % k for k in range(2, isqrt(n)+1))]
    tested = generators = ratios = 0
    example = []
    for g in range(7, 501):
        ps = [p for p in primes if g % p == 0]
        if any(p % 3 != 1 or g % (p*p) == 0 for p in ps):
            continue
        bound = 2*isqrt(g)+1
        pi = [(x, y) for x, y in product(range(-bound, bound+1), repeat=2)
              if x % 3 == 1 and y % 3 == 0 and norm(x, y) == g]
        assert len(pi) == 2**len(ps)
        generators += len(pi)
        for x, y in pi:
            for q in primes[:20]:
                if g % q == 0:
                    continue
                left = 0
                for p in ps:
                    zeta = -x*pow(y, -1, p) % p
                    left += [1, zeta, zeta*zeta % p].index(pow(q, (p-1)//3, p))
                right = (2*((g-1)//3+(x-1)//3) if q == 3
                         else rational_prime_symbol(x, y, q))
                assert (left-right) % 3 == 0, (x, y, q, left, right)
                tested += 1
        for a, b in product((1, 2, 3, 5, 7, 11, 13), repeat=2):
            if gcd(g, a*b) > 1:
                continue
            factors = [sum((a*z**3-b) % p == 0 for z in range(1, p))-1 for p in ps]
            expected = 1
            for t in factors:
                expected *= t
            count = [0, 0, 0]
            for x, y in pi:
                def symbol(q):
                    if q == 1:
                        return 0
                    if q == 3:
                        return 2*((g-1)//3+(x-1)//3)
                    return rational_prime_symbol(x, y, q)
                count[(symbol(b)-symbol(a)) % 3] += 1
            assert encode(count) == (expected, 0)
            ratios += 1
            if g == 91 and (a, b) in ((2, 5), (1, 3), (1, 1)):
                example.append(dict(a=a, b=b, local_factors=factors,
                                    phase_counts=count, value=expected))
    return dict(upper_norm=500, primary_generators=generators,
                prime_comparisons=tested, ratios=ratios, examples_at_91=example)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    tests = [local(p) for p in (5, 7, 11, 13, 17, 19, 23, 31)]
    print(json.dumps(dict(local=tests, reciprocity=check_reciprocity(),
                          trace_fibers=sum(r['tested_trace_fibers'] for r in tests),
                          frequencies=sum(r['frequencies_including_origin'] for r in tests)), indent=2))
