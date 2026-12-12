"""Exact checks for FrequencyNorm.md. Run python -I -B check-frequency-norm.py."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd
import json


def valuation(n, p):
    if not n:
        return 1000  # All thresholds in this finite test are less than 100.
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def split_root(p):
    # A root of r^2+r+1 in Z/p^12 for the split case.
    q = 1
    r = 0
    for _ in range(12):
        r = next(r+i*q for i in range(p) if ((r+i*q)**2+r+i*q+1) % (p*q) == 0)
        q *= p
    return r


def test_cover(p, j, t, a, b, z, A):
    P = j*a*b-t*z**3
    k = valuation(P, p)
    assert P and 0 < k < 10 and valuation(a, p) <= valuation(b, p)
    mod = p**k
    va = valuation(a, p)
    m = min(6*valuation(j, p), 2*valuation(j*j*t*a, p),
            2*valuation(j*t*t*z**3, p)-2*va)
    # Six times the minimum coefficient valuation and the amount left to allocate.
    need = max(0, 6*k-6*va-3*m)
    assert 0 <= need <= 6*k and need < 100
    g = gcd(a, b)
    if A is not None:
        assert A**3 == j*j*t*a
        den = valuation(A, p)
        assert k+den < 12
        root = split_root(p) if p % 3 == 1 else None

        def linear_values(v, x, y):
            # Multiply by A to use integers. Work in the basis 1,r for r^2+r+1=0.
            V, X, Y = A*j*v, A*A*x, j*t*z*y

            def order(u, w):
                if p == 3:
                    val = 3*valuation(u*u-u*w+w*w, p)
                elif p % 3 == 2:
                    val = 6*min(valuation(u, p), valuation(w, p))
                else:
                    val = 6*valuation(u+root*w, p)
                return val-6*den
            return order(V+X+Y, 0), order(V-Y, X-Y), order(V-X, Y-X)
    else:
        # A^3=2. At 2 the three terms have distinct fractional valuations.
        # At 7 the three unit parts are independent over F_7 since 2 is a noncube.
        assert a == 2 and j == t == 1 and p in (2, 7)
        assert p != 7 or all(i**3 % 7 != 2 for i in range(7))

        def linear_values(v, x, y):
            shift = 2*valuation(2, p)
            val = min(6*valuation(v, p), 6*valuation(x, p)+shift,
                      6*valuation(z*y, p)-shift)
            return (val,)*3

    covered = solutions = 0
    hist = Counter()
    for v, x, y in product(range(mod), repeat=3):
        G = j*v**3+t*a*x**3+t*b*y**3-3*t*v*x*y*z
        vals = tuple(min(need, h-m) for h in linear_values(v, x, y))
        assert min(vals) >= 0
        if G % mod == 0:
            solutions += 1
            assert sum(vals) >= need
        if sum(vals) >= need:
            assert g*j*j*G % mod == 0
            hist[vals] += 1
            covered += 1
    indices = []
    for i in range(need+1):
        for l in range(need+1-i):
            s = need-i-l
            size = sum(n for (u, v, w), n in hist.items() if u >= i and v >= l and w >= s)
            assert size and mod**3 % size == 0
            index = mod**3//size
            assert 9*g*j*j*t*z*index % mod == 0
            indices.append(index)
    return dict(p=p, modulus=mod, parameters=[j, t, a, b, z], P=P, alpha=A or "cube_root_2",
                min_coefficient_sixths=m, triples=mod**3, solutions=solutions,
                cover_size=covered, lists=len(indices), min_index=min(indices))


def verify_exponents():
    H, t, j, joint = map(Q, (".502", ".522", ".018", ".530"))
    gcd_cap = Q(".060")
    cut = Q("1.750")
    raw = 2+3*H+joint
    root = (cut+max(2+j, t+3*H)-Q(".94"))/3
    assert raw-1+root == Q("3.982")
    level = cut-gcd_cap-2*j
    index = level-j-4*gcd_cap
    full = 1+2*H-index
    ray = (max(j+3, t+1+3*H)-level)/3
    plane = Q(".963")
    minor0, minor1 = 2*H-plane, 1+H-plane
    normal = max(j+3*minor1, t+1+3*minor0)
    assert normal < level and max(full, ray) < plane
    total = 2+H+joint+plane
    assert total == Q("3.995") and total < Q("3.999")
    return {name: str(n) for name, n in
            (("raw", raw), ("small_factor", raw-1+root), ("level", level), ("index", index), ("full", full),
             ("ray", ray), ("normal", normal), ("plane", plane), ("total", total))}


def main():
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    # p,j,t,a,b,z,alpha. The modulus is the exact p-part of j*a*b-t*z^3.
    cases = [(2, 1, 1, 1, 17, 1, 1), (3, 1, 1, 1, 28, 1, 1),
             (5, 1, 1, 1, 26, 1, 1), (7, 1, 1, 1, 50, 1, 1),
             (2, 2, 1, 2, 4, 2, 2), (2, 1, 1, 64, 64, 2, 4),
             (2, 1, 1, 2, 8, 2, None), (7, 1, 1, 2, 25, 1, None)]
    results = [test_cover(*case) for case in cases]
    totals = {key: sum(t[key] for t in results)
              for key in ("triples", "solutions", "cover_size", "lists")}
    print(json.dumps(dict(totals=totals, cases=results, exponents=verify_exponents()),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
