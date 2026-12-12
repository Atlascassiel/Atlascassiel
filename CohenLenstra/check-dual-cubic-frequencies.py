"""Finite tests for DualCubicFrequencies.md. Run with python -I -B."""
from fractions import Fraction
from itertools import product
import json


def dot(u, n):
    return u[0]*n[0]+u[1]*n[1]+u[2]*n[2]


def form(q, u):
    v, a, b, c = q
    x, y, z = u
    return a*x**3+b*y**3+c*z**3-3*v*x*y*z


def arithmetic(q, n):
    v, a, b, c = q
    x, y, z = n
    m = a*b*c-v**3
    rows = (a*y*z-v*x*x, b*x*z-v*y*y, c*x*y-v*z*z)
    s = x**3*b*c+y**3*a*c+z**3*a*b
    t = x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
    f = s*s-6*v**2*x*y*z*s-4*m*t+3*v*x*x*y*y*z*z*(4*a*b*c-v**3)
    return m, rows, f


def slopes(q, p):
    v, a, b, c = q
    assert (a*b*c-v**3) % p == 0 and v % p
    return [(1, l, v*pow(a*l, -1, p) % p)
            for l in range(1, p) if (l**3*a-b) % p == 0]


def coeff(lines, u, p):
    hits = sum(dot(u, line) % p == 0 for line in lines)
    return p*hits-len(lines)-(p-1)*int(all(t % p == 0 for t in u))


def unit_test(p, inputs):
    box = list(product(range(p), repeat=3))
    nonzero = checks = perpendicular = no_roots = 0
    for q in inputs:
        lines = slopes(q, p)
        points = []
        for n in box:
            _, rows, _ = arithmetic(q, n)
            if n[0] and all(r % p == 0 for r in rows):
                points.append(n)
        assert set(points) == {tuple(s*x % p for x in line)
                               for line in lines for s in range(1, p)}
        no_roots += int(not lines)
        nonzero += len(points)
        parseval = 0
        for u in box:
            # The weights of all nonzero phases agree for a union of lines.
            phases = [0]*p
            for n in points:
                phases[dot(u, n) % p] += 1
            assert len(set(phases[1:])) == 1
            direct = phases[0]-phases[1]-(p-1)*int(u == (0, 0, 0))
            assert direct == coeff(lines, u, p)
            parseval += direct*direct
            for line in lines:
                if dot(u, line) % p == 0:
                    assert form(q, u) % p == 0
                    perpendicular += 1
            checks += 1
        assert parseval == len(points)*(p**3-2*(p-1))+(p-1)**2
    return dict(prime=p, primary_inputs=len(inputs), primary_inputs_without_roots=no_roots,
                nonzero_points=nonzero, coefficients=checks, orthogonal_pairs=perpendicular)


def shared_test(p):
    probes = eligible = dual_checks = 0
    units = range(1, p)
    for b, c in product(units, repeat=2):
        q = (p, p, b, c)
        lines = [(0, 1, k) for k in units if (c-b*k**3) % p == 0]
        for n in product(range(p), repeat=3):
            x, y, z = n
            m, rows, f = arithmetic(q, n)
            assert not m % p and m % (p*p)
            assert (f-x**6*b*b*c*c) % p == 0
            probes += 1
            if all(t % p == 0 for t in rows) and f % p**4 == 0:
                assert n == (0, 0, 0) or any(
                    n == (0, y, y*k % p) for _, _, k in lines)
                eligible += 1
        for _, _, k in lines:
            for x, z in product(range(p), repeat=2):
                assert form(q, (x, -k*z, z)) % p == 0
                dual_checks += 1
    return dict(prime=p, first_digit_triples=probes, passing_at_chosen_lift=eligible,
                orthogonal_pairs=dual_checks)


def determinant(u, v, w):
    return sum(u[i]*(v[(i+1) % 3]*w[(i+2) % 3]-v[(i+2) % 3]*w[(i+1) % 3])
               for i in range(3))


def field_test():
    q, n = (15, 8, 8, -20), (187, 377, -445)
    m, rows, f = arithmetic(q, n)
    assert m == -4655 and f == -3640387*m**4
    assert rows == tuple(m*t for t in (401, 601, 941))
    p = 19
    lines = slopes(q, p)
    sample = {str(u): str(Fraction(coeff(lines, u, p), p-1))
              for u in [(0, 0, 0), (1, -1, 0), (1, 0, 0)]}
    assert list(sample.values()) == ['2', '8/9', '-1/6']
    assert form(q, (1, -1, 0)) == 0
    d = 5*7*19
    assert n[2] % 5 == (n[0]-n[1]) % 5 == 0
    for r in (7, 19):
        assert any(all((ni-n[0]*li) % r == 0 for ni, li in zip(n, l))
                   for l in slopes(q, r))
    # Simultaneous orthogonality at three primes. Also impose zero at 7
    # instead of a line to exercise the extra factor 1/7.
    pack = []
    # The second line at 7 has slope 1 and makes (1,-1,0) orthogonal.
    alternative = next(l for l in slopes(q, 7) if l[1] == 1)
    for e, change in ((1, False), (7, False), (1, True)):
        r = d//e
        hits = [u for u in product(range(-12, 13), repeat=3)
                if dot(u, n) % 95 == 0 and
                (e == 7 or dot(u, alternative if change else n) % 7 == 0)]
        exact = pairs = 0
        for u, w in product(hits, repeat=2):
            t = tuple(i-j for i, j in zip(u, w))
            assert form(q, t) % r == 0
            pairs += 1
            if u != w and 81*max(map(abs, t))**3 < r:
                assert form(q, t) == 0
                exact += 1
        if change or e == 7:
            assert exact > 0
        pack.append(dict(zero_product=e, changed_line_at_7=change, frequency_count=len(hits),
                         difference_pairs=pairs, forced_exact_nonzero_differences=exact))
    # On the 19-line the triple below gives an integral basis of index 19^2.
    line = next(l for l in lines if all((ni-n[0]*li) % p == 0
                                        for ni, li in zip(n, l)))
    basis = [line, (0, p, 0), (0, 0, p)]
    assert abs(determinant(*basis)) == p*p
    bad = unit_bad = 0
    for h in product(range(p), repeat=3):
        w = tuple(n[i]+sum(t*b[i] for t, b in zip(h, basis)) for i in range(3))
        _, aa, ff = arithmetic(q, w)
        assert all(t % p == 0 for t in aa)
        is_bad = w[0] % p == 0
        if not is_bad:
            assert ff % p**4 == 0
            is_bad = any(t % p**2 == 0 for t in aa) or ff % p**5 == 0
            unit_bad += int(is_bad)
        bad += int(is_bad)
    assert 0 < bad <= 14*p*p
    return dict(discriminant=-3640387, primary=q, auxiliary=n, determinant=m,
                coefficients_at_19=sample, selected_line_at_19=line,
                mixed_modulus=d, mixed_checks=pack, lift_classes=p**3,
                bad_unit_lifts=unit_bad, bad_including_zero_first_digit=bad,
                polynomial_upper_bound=14*p*p)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    ordinary = []
    for p in (5, 7, 13):
        primaries = [(1, a, b, pow(a*b, -1, p))
                     for a, b in product(range(1, p), repeat=2)]
        ordinary.append(unit_test(p, primaries))
    ordinary.append(unit_test(19, [(15, 8, 8, -20)]))
    print(json.dumps(dict(unit=ordinary, shared=[shared_test(p) for p in (5, 7, 13)],
                          field=field_test()), indent=2))
