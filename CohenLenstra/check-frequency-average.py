"""Finite checks for FrequencyAverage.md. Run python -I -B check-frequency-average.py."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
import json


def check_split(p, k, j, t, a, b, z, alpha):
    # These cases have three distinct linear factors over the residue field.
    q = p**k
    P = j*a*b-t*z**3
    assert P and P % q == 0 and P % (p*q) != 0
    assert gcd(3*j*t*z*a, q) == 1 and alpha**3 == j*j*t*a
    beta = j*t*z*pow(alpha, -1, q) % q
    r = next(s for s in range(2, q) if (s*s+s+1) % q == 0)
    rows = [(j, alpha*pow(r, i, q) % q, beta*pow(r, -i, q) % q) for i in range(3)]
    groups = {(i, l, k-i-l): [] for i in range(k+1) for l in range(k+1-i)}
    solutions = 0
    for v, x, y in product(range(q), repeat=3):
        G = j*v**3+t*a*x**3+t*b*y**3-3*t*v*x*y*z
        if G % q:
            continue
        solutions += 1
        vals = [(h*v+u*x+w*y) % q for h, u, w in rows]
        hits = 0
        for thresholds, pts in groups.items():
            if all(val % (p**e) == 0 for val, e in zip(vals, thresholds)):
                pts.append((v, x, y))
                hits += 1
        assert hits
    checked = nonzero = 0
    for pts in groups.values():
        assert len(pts) == q*q
        for (v, x, y), (V, X, Y) in combinations(pts, 2):
            n, u, w = x*Y-y*X, y*V-v*Y, v*X-x*V
            A, B, C = t*z*n*n-j*u*w, z*u*u-a*n*w, z*w*w-b*n*u
            assert A % q == B % q == C % q == 0
            if n or u or w:
                assert A or B or C
                nonzero += 1
            checked += 1
    return dict(prime=p, power=k, params=[j, t, a, b, z], solutions=solutions,
                lattices=len(groups), pairs=checked, nonzero_normals=nonzero)


def progression_test():
    # For fixed j,t,z group by w=ab and h=gcd(P,R).
    counts = defaultdict(int)
    values = [i for i in range(-10, 11) if i]
    for a, b in product(values, repeat=2):
        counts[a*b] += 1
    cases = points = strata = tested_gaps = 0
    for j, t, z in product(values, range(1, 9), range(1, 8)):
        R = 9*j**4*t**6*z**13
        groups = defaultdict(list)
        cases += 1
        for w in counts:
            P = j*w-t*z**3
            if not P:
                continue
            h = gcd(P, R)
            assert R % h == 0 and (t*z**3) % gcd(j, h) == 0
            groups[h].append(P//h)
            points += counts[w]
        for h, ms in groups.items():
            gap = abs(j)//gcd(j, h)
            strata += 1
            for l, r in zip(sorted(ms), sorted(ms)[1:]):
                assert r > l and (r-l) % gap == 0
                tested_gaps += 1
            for sign in (1, -1):
                seq = sorted(abs(i) for i in ms if i*sign > 0)
                assert all(n >= 1+i*gap for i, n in enumerate(seq))
    return dict(cases=cases, nonzero_modulus_pairs=points, strata=strata, gaps=tested_gaps)


def coset_test():
    # Replace a line at each prime of e by the zero subspace.
    # Its frequency condition disappears. Check the exact larger-box inequality.
    trials = nonempty = 0
    primes = (5, 7, 11)
    lines = ((1, 1, 2), (1, 2, 1), (1, 2, 3))
    for mask in range(8):
        e = 1
        for i, p in enumerate(primes):
            if mask >> i & 1:
                e *= p
        n1 = n2 = 0
        for u in product(range(-12, 13), repeat=3):
            if not any(u):
                continue
            tests = [sum(a*b for a, b in zip(u, l)) % p == 0 for p, l in zip(primes, lines)]
            if all(tests):
                n2 += 1
            if max(map(abs, u)) <= 2 and all(tests[i] or (mask >> i & 1) for i in range(3)):
                n1 += 1
        assert 3*n1 <= e*(1+n2)
        trials += 1
        nonempty += bool(n1)
    return dict(trials=trials, nonempty=nonempty, small_radius=2, large_radius=12)


def exponents():
    # Evaluate the exact affine exponents at both endpoints of [0,1/20].
    checks = []
    for eps in (Q(0), Q(1, 20)):
        beta = eps/100
        U = Q(3, 5)-eps+beta
        T, J = 1+beta-U, 2*U+beta-1
        assert T+J == U+2*beta
        plane = 2+Q(3, 2)*U+U+T+J/2
        assert plane == 4-Q(5, 2)*eps+4*beta
        others = (3+U, 2+3*U, 1+4*U+2*beta, 2+Q(8, 3)*U+Q(7, 3)*beta)
        assert max(others) <= 4-2*eps and plane <= 4-2*eps
        checks.append(dict(epsilon=str(eps), plane=str(plane), others=list(map(str, others))))
    return checks


def main():
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    tests = [check_split(*row) for row in [(7, 1, 1, 1, 1, 8, 1, 1),
                                          (13, 1, 1, 1, 1, 14, 1, 1),
                                          (7, 2, 2, 1, 2, 19, 3, 2)]]
    print(json.dumps(dict(split=tests, progression=progression_test(),
                          cosets=coset_test(), exponents=exponents()),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
