"""Exact checks for ConicDirections.md. Run with python -I -B."""
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
from math import prod
import json

if not __debug__:
    raise SystemExit("Use Python without -O")


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def cross(v, w):
    a, b, c = v
    x, y, z = w
    return b*z-c*y, c*x-a*z, a*y-b*x


def directions(p):
    return ([(1, y, z) for y, z in product(range(p), repeat=2)]
            + [(0, 1, z) for z in range(p)] + [(0, 0, 1)])


def cycle(t, i):
    return t[i:] + t[:i]


def row(n, h, p):
    x, y, z = n
    return (y*z-h*x*x) % p == 0


def coef_test():
    cnt = checks = 0
    for p in [5, 11, 17]:
        units = range(1, p)
        projs = directions(p)
        points = {h: {n for n in projs if row(n, h, p)} for h in units}
        for a, b, v in product(units, repeat=3):
            c = pow(a*b, -1, p)*v**3 % p
            h = [v*pow(k, -1, p) % p for k in (a, b, c)]
            both = [n for n in points[h[0]]
                    if row(cycle(n, 1), h[1], p) and row(cycle(n, 2), h[2], p)]
            e = (2*p-1)//3
            assert both == [(1, pow(b*pow(a, -1, p), e, p),
                             pow(c*pow(a, -1, p), e, p))]
            cnt += len(projs)
            seen = set()
            for l in units:
                k = h[0]*pow(l, -1, p) % p
                parameter = a*l**3*pow(b, -1, p) % p
                assert (b*k-v*l*l)*pow(b*k, -1, p) % p == (1-parameter) % p
                assert (c*l-v*k*k)*pow(c*l, -1, p) % p == (1-pow(parameter, -1, p)) % p
                seen.add(parameter)
                checks += 1
            assert len(seen) == p-1
    return dict(projective_points=cnt, unit_defects=checks)


def form(u, h):
    a, b, c = u
    return a*a-4*h*b*c


def pairing(u, w, h):
    a, b, c = u
    x, y, z = w
    return a*x - 2*h*(b*z+c*y)


def delta(u, w, h, p):
    return (pairing(u, w, h)**2-form(u, h)*form(w, h)) % p


def tangent_test():
    good = bad = 0
    for p in [5, 7, 11]:
        for h in range(1, p):
            for u, w in product(directions(p), repeat=2):
                if u == w:
                    continue
                D = delta(u, w, h, p)
                n = cross(u, w)
                assert (D == 0) == row(n, h, p)
                # Count common slopes, including the two projective endpoints.
                x, y, z = [a % p for a in n]
                if x:
                    l = y*pow(x, -1, p) % p
                    same = all((b*l*l+a*l+h*c) % p == 0 for a, b, c in [u, w])
                else:
                    same = (y == 0 or z == 0)
                assert same == (D == 0)
                good += int(D != 0)
                bad += int(D == 0)
    return dict(simple=good, tangent=bad)


def parity_test():
    count = Counter()
    for p in [11, 13, 17, 19, 23]:
        # Work in F_p[sqrt(g)], with a nonsquare g. Include nonsplit roots.
        g = next(n for n in range(2, p) if pow(n, (p-1)//2, p) == p-1)
        for kind, roots in [('linear', {(0, 0)}), ('split', {(0, 0), (1, 0)}),
                            ('nonsplit', {(0, 1), (0, p-1)})]:
            if kind == 'nonsplit':
                assert all((x*x+g*y*y-g) % p == 0 and 2*x*y % p == 0
                           for x, y in roots)
            for size in range(1, 9):
                for offsets in combinations(range(p), size):
                    odd = set()
                    for i in offsets:
                        odd ^= {((x-i) % p, y) for x, y in roots}
                    assert odd
                    count[kind] += 1
        odd = set()
        for i in range(p):
            odd ^= {i, (i+1) % p}
        assert not odd  # All p translates would break the split-root test.
    return dict(count)


def shifts_test():
    P, D, K = 503, 4, 12
    current = [{0}]
    for p in (431, 443, 461):
        new = []
        for old in current:
            avoid = {(x-y) % P for x, y in product(old, repeat=2)}
            pool = []
            for j in range(1, 100*D+1):
                if all((j-i)*p % P not in avoid for i in pool):
                    pool.append(j)
                if len(pool) == D:
                    break
            assert len(pool) == D
            for i, j in product(pool, repeat=2):
                if i != j:
                    combined = old | {(x+(i-j)*p) % P for x in old}
                    assert len({K*x % P for x in combined}) == 2*len(old)
                    new.append(combined)
        current = new
    return len(current)


def rootsum(p, h, window, w):
    x, y, z = w
    return sum((y*l*l+x*l+h*z) % p == 0 for l in window)


def complete_test():
    checked = 0
    values = {}
    for p in [11, 17, 23, 53, 107]:
        for h in [1, 3]:
            for u, w in [((1, 0, 0), (0, 1, 0)), ((1, 0, 0), (0, 1, 1)),
                         ((0, 1, 0), (2, 1, 1)), ((1, 2, 3), (4, 6, 2)),
                         ((0, 1, -1), (-1, 1, 0)), ((0, 1, -1), (1, 0, 0))]:
                for size in [(p-1)//2, p-1]:
                    window = [i*3 % p for i in range(1, size+1)]
                    seq = []
                    for j in range(p):
                        a = tuple((x+j*y) % p for x, y in zip(w, u))
                        assert any(a)
                        lcount = rootsum(p, h, window, a)
                        seq.append(p*lcount-size)
                        assert lcount == sum(dot(a, (1, l, h*pow(l, -1, p))) % p == 0
                                             for l in window)
                        poly = (form(u, h)*j**2 + 2*j*pairing(u, w, h) + form(w, h))
                        assert (poly-form(a, h)) % p == 0
                        if a[1] and a[2] and size == p-1:
                            symbol = pow(poly, (p-1)//2, p)
                            assert lcount == 1+(-1 if symbol == p-1 else symbol)
                    for offsets in [(0,), (0, 1), (0, 1, 2, 3), tuple(range(8))]:
                        # Direct correlation and independent expansion over subsets.
                        m = len(offsets)
                        direct = sum(prod(seq[(j+i) % p] for i in offsets) for j in range(p))
                        subset = sum((-size)**(m-k)*sum(
                            prod(seq[(j+i) % p]+size for i in sub) for j in range(p))
                            for k in range(m+1) for sub in combinations(offsets, k))
                        assert subset == direct
                        checked += 1
                        if size == p-1 and h == 1 and m == 1 and u == (0, 1, -1):
                            tag = 'tangent' if not delta(u, w, h, p) else 'simple'
                            assert Fr(direct, p*size) == Fr(p-2 if tag == 'tangent' else -2, p-1)
                            values[str(p)+'_'+tag] = str(Fr(direct, p*size))
    return dict(complete_correlations=checked, examples=values)


def local_test(p, i):
    h = 1
    window = [(j+1) % p for j in range((p-1)//2)]
    conic = [(1, l, pow(l, -1, p)) for l in window]
    dirs = directions(p)
    mult = {w: rootsum(p, h, window, w) for w in dirs}
    assert all(mult[w] == sum(dot(w, x) % p == 0 for x in conic) for w in dirs)
    cache = {}
    for v in dirs + [(0, 0, 0)]:
        n = cycle(v, i)
        direct = Fr(sum(all(c % p == 0 for c in cross(n, x)) for x in conic),
                    len(window))
        # Group frequencies by scalar multiples. A perpendicular orbit
        # contributes p-1, any other orbit -1.
        fft = sum(m*((p-1) if dot(w, n) % p == 0 else -1) for w, m in mult.items())
        exact = (1+Fr(fft, len(window)))/(p*p)
        assert exact == direct
        adj = Fr(p-1, p**3)
        empty = Fr(int(not any(n)))
        centered = Fr(sum((p*m-len(window))*((p-1) if dot(w, n) % p == 0 else -1)
                          for w, m in mult.items()), len(window)*p**3)
        assert exact == adj + empty + centered
        cache[v] = (direct, empty, centered, adj)
    return cache


def crt_test():
    primes = (5, 11, 17, 23)
    t = prod(primes)
    tables = [local_test(p, i % 3) for i, p in enumerate(primes)]
    atoms = [(0, 0, 0), (1, 1, 1), (0, 0, 1), (1, 2, 3)]
    nchecks = 0
    for v in product(atoms, repeat=4):
        # Combine the four residues and also keep the actual (1,1,1) at 29.
        mod = t*29
        n = tuple(sum(a[k]*(mod//p)*pow(mod//p, -1, p)
                      for a, p in zip(v+((1, 1, 1),), primes+(29,))) % mod for k in range(3))
        assert all(x % 29 == 1 for x in n)
        assert all(tuple(x % p for x in n) == a for p, a in zip(primes, v))
        parts = [tab[a] for tab, a in zip(tables, v)]
        direct = prod(row[0] for row in parts)
        empty = prod(row[1] for row in parts)
        assert empty == Fr(int(all(x % t == 0 for x in n)))
        surrogate = sum(prod(row[idx] for row, idx in zip(parts, indices))
                        for indices in product((1, 2), repeat=4))
        correction = sum(prod(row[idx] for row, idx in zip(parts, indices))
                         for indices in product((1, 2, 3), repeat=4) if 3 in indices)
        assert surrogate+correction == direct
        nchecks += 1
    return dict(local_points=sum(map(len, tables)), crt_points=nchecks, product=t,
                through_actual=str(prod(tab[1, 1, 1][0] for tab in tables)))


def shared_test(power):
    # Keep formal t-th root labels z^i and use z^t=1, with integer coefficients.
    # Testing coefficient lists avoids numerical rounding of roots of unity.
    primes = (5, 11, 17, 23)
    t = prod(primes)
    factors = {p: (t//p)*pow(t//p, -1, p) % t for p in primes}
    units = [j for j in range(t) if all(j % p for p in primes)]
    labels = (0, 1, 5, 17*23, 5*11*17, t-1)
    values = Counter()
    actual = Counter()
    # A local zero vector is unconstrained. Other vectors are encoded by their
    # slope on (1,l,1/l) before cyclic rotation into the coordinates of the row.
    tests = ((1, (0, 0, 0, 0)), (2, (1, 1, 1, 1)), (3, (0, 1, 2, 0)),
             (5, (0, 1, 0, 0)), (7, (2, 0, 0, 1)), (11, (2, 2, 2, 2)))
    for wt, slopes in tests:
        vectors = [(1, l, pow(l, -1, p)) if l else (0, 0, 0)
                   for p, l in zip(primes, slopes)]
        for j in units:
            if all((y**power-x**power*j) % p == 0 and (z**power*j-x**power) % p == 0
                   for p, (x, y, z) in zip(primes, vectors)):
                actual[j] += wt
        for a in labels:
            # Local phase at p is a*(t/p)^(-1)*j/p.
            acc = Counter({0: wt})
            for p, l in zip(primes, slopes):
                residues = [pow(l, power, p)] if l else range(1, p)
                nxt = Counter()
                for e, v in acc.items():
                    for j in residues:
                        nxt[(e-a*factors[p]*j) % t] += v
                acc = nxt
            for e, v in acc.items():
                values[a, e] += v
    for a in labels:
        direct = Counter()
        for j in units:
            direct[-a*j % t] += actual[j]
        assert all(direct[e] == values[a, e] for e in range(t))
    # Progression beginning at 1, with a unit step and wrap-around.
    length, step = 1489, 29
    window = [(1+step*j) % t for j in range(length)]
    used = [j for j in window if all(j % p for p in primes)]
    by_inverse = sum(v for j, v in actual.items() if (j-1)*pow(step, -1, t) % t < length)
    assert by_inverse == sum(actual[j] for j in used)
    return dict(unit_parameters=len(units), phase_bins=len(labels)*t,
                progression_units=len(used), at_one=actual[1],
                progression_mean=str(Fr(by_inverse, len(used))))


if __name__ == '__main__':
    results = dict(projective_row_tests=coef_test(), tangent_tests=tangent_test(),
                   odd_products=parity_test(), shift_configurations=shifts_test(),
                   correlations=complete_test(), finite_fourier=crt_test(),
                   shared_slope=shared_test(1), shared_cube=shared_test(3))
    print(json.dumps(results, indent=2, sort_keys=True))
