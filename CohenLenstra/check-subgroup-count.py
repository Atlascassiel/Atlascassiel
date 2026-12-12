"""Count cyclic subgroups satisfying the three norm congruences. Standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
import json


def valuation(p, x):
    assert x
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def units(p, t):
    return (p-1)*p**(t-1) if t else 1


@lru_cache(None)
def roots(p, t, a):
    """Number of unit cube roots using the image of the cube map."""
    if not t:
        return 1
    assert a % p
    order = units(p, t)
    if order % 3:
        return 1
    return 3 if pow(a, order//3, p**t) == 1 else 0


def local(p, e, j, v, q):
    h, l = e-j, max(0, e-2*j)
    if not l:
        return 1 if not h else p**(2*h-2)*(p*p+p+1)
    b = valuation(p, v)
    a = [valuation(p, y) for y in q]
    V = v//p**b
    A = [y//p**r for y, r in zip(q, a)]
    total = 0
    for n in product(range(l+1), repeat=3):
        if min(n):
            continue
        data = []
        for i in range(3):
            left = min(l, a[i]+sum(n)-n[i])
            right = min(l, b+2*n[i])
            if left != right:
                break
            t = l-left
            target = (V*pow(A[i], -1, p**t)) % p**t if t else 1
            data.append((t, target))
        if len(data) < 3:
            continue
        (T, D), (U, E), (W, F) = sorted(data, reverse=True)
        if (D*E*F-1) % p**W:
            continue
        k = roots(p, U, D*pow(E, -1, p**U) % p**U) if U else 1
        mass = prod(units(p, l-r) for r in n)
        val, rem = divmod(mass*k, units(p, l)*units(p, T)*units(p, U))
        assert not rem
        total += val
    return p**(2*(h-l))*total


def direct(p, e, j, v, q):
    """One generator per cyclic subgroup. Normalize the first unit coordinate."""
    M = p**e
    h = e-j
    m = p**h
    a, b, c = q
    accepted, seen = 0, 0
    for first in (range(3) if h else [3]):
        axes = [range(0, m, p) if i < first else [1] if i == first else range(m)
                for i in range(3)]
        for u in product(*axes):
            x, y, z = (w*p**j for w in u)
            seen += 1
            accepted += int((a*y*z-v*x*x) % M == 0 and
                            (b*x*z-v*y*y) % M == 0 and
                            (c*x*y-v*z*z) % M == 0)
    assert seen == (1 if not h else p**(2*h-2)*(p*p+p+1))
    return seen, accepted


def compare(p, e, v, q, counts):
    assert valuation(p, prod(q)-v**3) == e
    row = []
    for j in range(e+1):
        seen, hits = direct(p, e, j, v, q)
        estimate = local(p, e, j, v, q)
        assert hits == estimate, (p, e, v, q, j, hits, estimate)
        if v % p and e > 2*j:
            mod = p**(e-2*j)
            assert hits == p**(2*j)*sum((q[0]*r**3-q[1]) % mod == 0 for r in range(mod))
        counts["cases"] += 1
        counts["subgroups"] += seen
        counts["admitted"] += hits
        counts["empty_cases"] += int(not hits)
        row.append(hits)
    return row


def verify():
    unit, shared = Counter(), Counter()
    tests = [(2, e) for e in range(1, 7)]+[(3, e) for e in range(1, 5)]
    tests += [(5, 1), (5, 2), (7, 1), (7, 2), (11, 1), (13, 1)]
    for p, e in tests:
        M = p**e
        for a, b, v in [(1,1,1),(1,2,3),(1,5,2),(5,3,7),(7,1,2),(3,4,1)]:
            if a*b*v % p == 0:
                continue
            c = (pow(a*b, -1, M)*v**3) % M
            if (a*b*c-v**3) % (M*p) == 0:
                c += M
            compare(p, e, v, (a,b,c), unit)
    for p in (2, 3, 5, 7):
        for a, b, c, r in product(range(4), range(3), range(3), range(1, 4)):
            if not a+b+c:
                continue
            for s, t in [(1,1),(-1,1),(p+1,1),(1,p+1)]:
                q = (p**a, p**b, p**c*s)
                v = p**r*t
                m = prod(q)-v**3
                if not m or p**valuation(p, m) > 100:
                    continue
                compare(p, valuation(p, m), v, q, shared)
    cubics = 0
    for p, e in tests+[(3, 5), (7, 3), (13, 2)]:
        M = p**e
        table = Counter(pow(k, 3, M) for k in range(M) if k % p)
        for k in range(M):
            if k % p:
                assert roots(p, e, k) == table[k]
                cubics += 1
    examples = []
    for p, v, q in [(2, 2, (4, 2, 3)), (3, 3, (3, 3, 6)), (7, 7, (7, 1, 7)), (3, 1, (1, 1, 82))]:
        e = valuation(p, prod(q)-v**3)
        row = compare(p, e, v, q, Counter())
        examples.append(dict(p=p, e=e, Q=[v,*q], by_content=row))
    return dict(unit=unit, shared=shared, cubic_unit_tests=cubics, examples=examples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print(json.dumps(verify(), sort_keys=True, indent=2))
