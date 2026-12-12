"""Finite checks on the relaxed determinant test. Run with python -I -B."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, prod
import json


@lru_cache(maxsize=None)
def factors(n):
    assert n > 0
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0)+1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        result[n] = 1
    return result


def order(n, p):
    assert n != 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def field(d):
    # D = -d = f^2 D0. The 2-adic rule is for a negative discriminant.
    assert (-d) % 4 in (0, 1)
    f = prod(p**(e//2) for p, e in factors(d).items())
    d0 = d//(f*f)
    if (-d0) % 4 != 1:
        assert f % 2 == 0
        f //= 2
        d0 *= 4
    assert d0*f*f == d
    return d0, f


def core_row(y, q, d, p):
    if y % p:
        return True
    if d % p:
        return q % p != 0
    return q % p == 0 and y % (p*p) != 0


def full_row(y, q, d):
    g = gcd(y, q)
    return d % g == 0 and gcd(y//g, d) == 1 and g % 4 != 0


def repeated(d, y, w, q):
    h = (q[0]*w[1]-q[1]*w[0])//2
    n = y[0]*y[1]
    return any(n != d*s*s and h == s*(3*n-d*s*s) for s in range(-3, 4))


@lru_cache(maxsize=None)
def lines(v, a, b, p):
    return [(l, v*pow(a*l, -1, p) % p) for l in range(1, p)
            if (a*l**3-b) % p == 0]


def point(data, counts, bound=None):
    v, a, b, c, x, y, z = data
    m = a*b*c-v**3
    if not m:
        return
    aa = (a*y*z-v*x*x, b*x*z-v*y*y, c*x*y-v*z*z)
    if any(t % m or t//m <= 1 for t in aa):
        return
    ys = tuple(t//m for t in aa)
    ns, qs = (x, y, z), (a, b, c)
    S = x**3*b*c+y**3*a*c+z**3*a*b
    T = c*(x*y)**3+b*(x*z)**3+a*(y*z)**3
    n = x*y*z
    F = S*S-6*v*v*n*S-4*m*T+3*v*n*n*(4*a*b*c-v**3)
    d, rem = divmod(-F, m**4)
    if not (d > 4 and (bound is None or d <= bound) and 4*max(ys)**2 <= 9*d):
        return
    counts["norm_and_real_window"] += 1
    if rem or (-d) % 4 not in (0, 1):
        return
    d0, f = field(d)
    U = v*S-n*(2*a*b*c+v**3)
    u, rem = divmod(U, m*m)
    assert not rem and u*u+d*v*v == 4*prod(ys)
    ws = tuple((2*t*r+u*q)//v for t, r, q in zip(ys, ns, qs))
    for t, q, r, w in zip(ys, qs, ns, ws):
        assert v*w == 2*t*r+u*q and w*w+d*q*q == 4*t**3
    if repeated(d, ys, ws, qs):
        return
    counts["integral_distinct_test"] += 1
    full = f == 1 and all(full_row(t, q, d) for t, q in zip(ys, qs))
    exact = {2, 3}
    multiplicity = 1
    for p, e in factors(abs(m)).items():
        if p <= 3 or e > 1:
            exact.add(p)
            if p > 3:
                counts["repeated_determinant_prime"] += 1
            continue
        if v % p == 0:
            i = next(j for j in range(3) if qs[j] % p == 0)
            j, k = (i+1) % 3, (i+2) % 3
            assert ns[i] % p == 0
            mult = sum((ns[k]-l*ns[j]) % p == 0 for l in range(1, p)
                       if (qs[j]*l**3-qs[k]) % p == 0)
            if ns[j] % p:
                assert mult == 1 and ys[i] % p
            else:
                assert ns[k] % p == f % p == 0
            multiplicity *= mult
            counts["shared_simple_prime"] += 1
            continue
        choices = lines(v, a, b, p)
        mult = sum((y-l*x) % p == (z-k*x) % p == 0 for l, k in choices)
        if x % p == 0:
            assert y % p == z % p == f % p == 0
            assert mult == len(choices)
        else:
            assert mult == 1
        multiplicity *= mult
        counts["simple_determinant_prime"] += 1
    loose = bool(multiplicity) and all(f % p and all(core_row(t, q, d, p)
                       for t, q in zip(ys, qs)) for p in exact)
    if f == 1:
        assert full == loose
        if loose:
            assert multiplicity == 1
            counts["fundamental_both_accept"] += 1
        else:
            counts["fundamental_both_reject"] += 1
    if not loose or f == 1:
        return
    counts["extra_tuples"] += 1
    counts["extra_with_line_multiplicity"] += multiplicity
    row_data = []
    for p, s in factors(f).items():
        assert p > 3 and m % (p*p)
        for t, q, w in zip(ys, qs, ws):
            r = order(t, p)
            h = order(gcd(w, f*q), p)
            assert h <= 3*s+1 and 2*h <= 3*r
            if h < s:
                assert 3*r == 2*h
            k = (2*h+2)//3
            assert s <= k+max(0, s-h)+s//3
            row_data.append([p, s, r, h, k])
            counts["conductor_rows"] += 1
    return dict(input=data, D=-d, D0=-d0, conductor=f,
                line_multiplicity=multiplicity, rows_p_s_r_c_k=row_data)


def directions():
    counts = Counter()
    for p, e in [(5,1), (5,2), (5,3), (7,1), (7,2), (11,2), (13,2)]:
        m = p**e
        for d in range(p):
            # d is the coefficient in the quadratic algebra, including d=0 mod p.
            roots = set()
            for x, y in product(range(m), repeat=2):
                if (x*x-d*y*y) % p == 0:
                    continue
                counts["units"] += 1
                # Multiply twice in the quadratic algebra independently of the slope formula.
                a, b = x*x+d*y*y, 2*x*y
                if (a*y+b*x) % m:
                    continue
                counts["scalar_cubes"] += 1
                if y % p:
                    slope = x*pow(y, -1, m) % m
                    assert d % p and (3*slope*slope+d) % m == 0
                    roots.add(slope)
                else:
                    assert y == 0
            expect = {t for t in range(m) if d % p and (3*t*t+d) % m == 0}
            assert roots == expect and len(roots) <= 2
            counts["charts"] += 1
            counts["three_directions" if roots else "one_direction"] += 1
    for a in range(90):
        for b in range(a, 150):
            if (a+b) % 3:
                continue
            k = (2*a+(b-a)%3)//3
            assert 3*k == 2*a+(b-a)%3 and (a+b)//3 == k+(b-a)//3
            counts["split_pairs"] += 1
    for s in range(1, 81):
        for h in range(3*s+2):
            k = (2*h+2)//3
            assert s <= k+max(0, s-h)+s//3
            counts["loss_tests"] += 1
    return counts


def lift_cases():
    counts = Counter()
    for p in (5, 7, 11, 13):
        for shared in (False, True):
            for r, t in product(range(1, p), repeat=2):
                if shared:
                    v, a, b, c = p*r, p, r, t
                    slopes = [(0, 1, l) for l in range(1, p) if (b*l**3-c) % p == 0]
                else:
                    v, a, b, c = 1, r, t, pow(r*t, -1, p)
                    if (a*b*c-v**3) % (p*p) == 0:
                        c += p
                    slopes = [(1, l, k) for l, k in lines(v, a, b, p)]
                m = a*b*c-v**3
                assert m % p == 0 and m % (p*p) != 0
                # Geometric lines miss the origin only when the list of slopes is empty.
                residues = {(h*i % p, h*j % p, h*k % p)
                            for i, j, k in slopes for h in range(p)}
                for i, j, k in product(range(p), repeat=3):
                    x, y, z = i+p*t, j-p*r, k+p*(r+t)
                    S = x**3*b*c+y**3*a*c+z**3*a*b
                    T = c*(x*y)**3+b*(x*z)**3+a*(y*z)**3
                    n = x*y*z
                    F = S*S-6*v*v*n*S-4*m*T+3*v*n*n*(4*a*b*c-v**3)
                    aa = a*y*z-v*x*x, b*x*z-v*y*y, c*x*y-v*z*z
                    passes = all(u % p == 0 for u in aa) and F % (p**4) == 0
                    assert passes == ((i, j, k) in residues or i == j == k == 0)
                    if shared and i == 0:
                        assert (F-p*p*(c*y**3-b*z**3)**2) % p**4 == 0
                        if passes and j:
                            assert aa[0] % (p*p)
                    if passes and i == j == k == 0:
                        assert F % (p**6) == 0
                        counts["origins"] += 1
                        if not slopes:
                            counts["origins_without_a_line"] += 1
                    counts["shared" if shared else "unit"] += 1
                    counts["integral"] += passes
    return counts


def census():
    counts, examples = Counter(), {}
    ts = tuple(range(1, 5))
    ns = tuple(range(1, 14))
    for v, a, b, c in product(ts, ts, ts, ts+tuple(-i for i in ts)):
        for x, y, z in product(ns, ns+tuple(-i for i in ns), ns+tuple(-i for i in ns)):
            counts["box"] += 1
            row = point((v, a, b, c, x, y, z), counts, 2_000_000)
            if row and "first" not in examples:
                examples["first"] = row
    extra = Counter()
    for p in (5, 181):
        row = point((6, 5, 1, 7, 47*p, -51*p, -3*p), extra)
        assert row and row["D0"] == -45131 and row["conductor"] == p**3
        assert row["line_multiplicity"] == (1 if p == 5 else 3)
        examples[str(p)] = row
    return dict(directions=directions(), lifts=lift_cases(), box=counts, scaled=extra, examples=examples)


if __name__ == "__main__":
    print(json.dumps(census(), indent=2, sort_keys=True))
