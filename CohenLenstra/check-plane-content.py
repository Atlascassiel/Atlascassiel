"""Exact plane, conductor and transfer tests for PlaneContent.md."""
from collections import Counter
from itertools import product
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path
import json

prev = run_path(str(Path(__file__).with_name("check-tight-lattice.py")))
primary, lines, values = (prev[n] for n in ("primary", "lines", "values"))
dual, ratios_ok, field = (prev[n] for n in ("dual", "ratios_ok", "field"))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def scale(a, k):
    return tuple(k*x for x in a)


def cross(a, b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def bezout(x, y):
    if not y:
        return abs(x), 1 if x >= 0 else -1, 0
    d, h, k = bezout(y, x % y)
    return d, k, h-(x//y)*k


def plane_basis(r, l, t, u, a, b):
    L = dot((1, l, t), u)
    A, B, C = L//b, a*u[1], a*u[2]
    assert gcd(A, B, C) == 1
    d, h, k = bezout(A, B)
    assert h*A+k*B == d
    if d:
        i, j = (B//d, -A//d, 0), (-C*h, -C*k, d)
    else:
        i, j = (1, 0, 0), (0, 1, 0)

    def embed(row):
        x, y, z = row
        return x, l*x+r*y, t*x+r*z

    i, j = embed(i), embed(j)
    assert cross(i, j) in (scale(u, r*a), scale(u, -r*a))
    # Gauss reduction of a two-dimensional lattice in Euclidean three-space.
    while True:
        if dot(j, j) < dot(i, i):
            i, j = j, i
        if 2*abs(dot(i, j)) <= dot(i, i):
            break
        coeff = (2*dot(i, j)+dot(i, i))//(2*dot(i, i))
        j = tuple(y-coeff*x for x, y in zip(i, j))
    assert cross(i, j) in (scale(u, r*a), scale(u, -r*a))
    for x, y, z in (i, j):
        assert (y-l*x) % r == (z-t*x) % r == 0
        assert dot((x, y, z), u) == 0 and gcd(x, y, z) % a == 0
    assert dot(i, i) ** 2 <= 4*(r*a)**2*dot(u, u)
    return i, j


def cases():
    for v in range(1, 6):
        for x in range(1, 5):
            for y in range(x+1, 7):
                for z in range(y+1, 9):
                    for eps in (-1, 1):
                        Q = v, x, y, eps*z
                        if x*y*eps*z == v**3 or not ratios_ok(Q):
                            continue
                        m, s, r = primary(Q)
                        if 5 <= r <= 95 and s <= 16:
                            for l, t in lines(Q, r):
                                yield Q, m, s, r, l, t


def plane_tests():
    stats = Counter()
    example = None
    for Q, m, s, r, l, t in cases():
        stats["patterns"] += 1
        for u in product(range(-3, 4), repeat=3):
            if gcd(*u) != 1:
                continue
            L = dot((1, l, t), u)
            b = gcd(r, L)
            a = r//b
            assert gcd(L, a) == gcd(a, m//a) == 1
            stats["directions"] += 1
            if a > 1:
                stats["shared"] += 1
                if a < r:
                    stats["proper_shared"] += 1
            for q in range(1, 2*r+1):
                assert (L*q % r == 0) == (q % a == 0)
                stats["multipliers"] += 1
            i, j = plane_basis(r, l, t, u, a, b)
            for n in (i, j):
                D, Y, U, W = values(Q, scale(n, (6*s)**2), m)
                assert D % (a*a) == 0
                stats["basis_vectors"] += 1
                if D:
                    D0, f = field(D)
                    assert f % a == 0
                    stats["nonzero"] += 1
                    if (example is None and s == 1 and 1 < a < r and
                            n == i and all(n) and u[0] > 0 and all(Y)):
                        D1 = values(Q, n, m)[0]
                        assert D1 % (a*a) == 0
                        example = dict(Q=Q, m=m, r=r, line=(1,l,t), u=u, L=L,
                                       a=a, b=b, w=scale(u,a), n=n,
                                       D_unscaled=D1, field_unscaled=field(D1))
    assert example
    return dict(counts=dict(stats), example=example)


def physical(r, l, t, radius):
    for x in range(-radius, radius+1):
        for y in range((l*x+radius) % r-radius, radius+1, r):
            for z in range((t*x+radius) % r-radius, radius+1, r):
                if x or y or z:
                    yield (x, y, z)


def transfer_tests():
    stats = Counter()
    tests = {(r,l,t) for Q,m,s,r,l,t in cases()}
    for r in (35, 55, 77, 91, 143, 385, 455, 715, 1001, 5005):
        for l, t in ((1,1), (2,3), (r-1,r-2), (r//2,7), (5,19)):
            if gcd(l*t,r) == 1:
                tests.add((r,l,t))
    for r, l, t in sorted(tests):
        stats["lattices"] += 1
        for H in (1, 2, 3, 5, 7, 10, 14):
            R = isqrt(4*r*H)
            pts = list(physical(r,l,t,R))
            close = [n for n in pts if max(map(abs,n))*4*H <= r]
            if 64*H**3 <= r:
                stats["small_radius"] += 1
            else:
                stats["large_radius"] += 1
            incidence = Counter()
            for w in dual(r,l,t,H):
                q = gcd(*w)
                if not q:
                    continue
                u = tuple(z//q for z in w)
                b = gcd(r,dot((1,l,t),u))
                a = r//b
                assert q % a == 0
                assert all(dot(w,n) == 0 and gcd(*n) % a == 0 for n in close)
                assert any(dot(w,n) == 0 and gcd(*n) % a == 0 for n in pts)
                stats["witnesses"] += 1
                if a > 1:
                    stats["shared"] += 1
                if q > a:
                    stats["proper_multiples"] += 1
                incidence[a] += 1
            for A in {0, 1, 3, 5, 7, 10, 14}:
                bad = sum(z for a,z in incidence.items() if a > A)
                good = sum(gcd(r,*n) > A for n in pts)
                assert r*bad <= 128*max(r,64*H**3)*good
                stats["inequalities"] += 1
                if bad:
                    stats["nonempty"] += 1
                    if A:
                        stats["nontrivial"] += 1
    return dict(stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    print(json.dumps(dict(planes=plane_tests(), transfer=transfer_tests()), indent=2))
