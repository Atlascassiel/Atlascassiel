"""Check the common-modulus phase on genuine reconstructed data.
Run python -I -B check-middle-phases.py in this directory.
"""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt
from pathlib import Path
import json
import runpy

R = runpy.run_path(str(Path(__file__).resolve().parent / "check-rank-two-reconstruction.py"))


def split_modulus(v, abc):
    V = v
    while (g := gcd(V, abc)) > 1:
        V //= g
    W = v//V
    assert gcd(V, W*abc) == 1
    return V, W


def center(s, m):
    return (s + m//2) % m - m//2


def inside(s, m, d, y):
    z = abs(center(s, m))
    return 0 < 2*z < m and 4*y*y*z*z > (4*y*y-d)*m*m


def row(d, y, n, q, v, u, V, W, stats, examples):
    w, rem = divmod(2*y*n+u*q, v)
    assert rem == 0
    ref = R["signed_root"](d, y, w, q)
    assert ref is not None
    r = gcd(y, q)
    m = y//r
    b = r*(d % 2 if r % 2 else (d//4) % 2)
    assert (ref-b) % (2*r) == 0 and gcd(q, m) == 1
    a, rem = divmod(v*b-u, 2*r)
    assert rem == 0
    s = pow(q, -1, m)
    t = (1-s*q)//m
    assert s*q+t*m == 1
    digit = (s*n+t*a) % v
    assert (q*digit-n) % v == 0
    bad = digit % W
    good = (pow(q*W, -1, V)*(n-q*bad)) % V
    assert digit == bad+W*good
    recovered, rem = divmod(u+2*y*digit, v)
    assert rem == 0 and center(recovered, 2*y) == ref
    assert inside(u+2*y*bad+2*y*W*good, 2*y*v, d, y)
    M, rem = divmod(n-q*bad, W)
    assert rem == 0
    k, rem = divmod(w-q*ref, 2*y)
    assert rem == 0 and (k-pow(V, -1, abs(q))*M) % q == 0
    assert Q(w, 2*y*q)-Q(k, q) == Q(ref, 2*y)
    stats["rows"] += 1
    for flag, tag in [(r > 1, "ramified"), (r % 2 == 0, "ramified_2"),
                      (gcd(q, v) > 1, "nonunit"), (gcd(r, v) > 1, "shared_ramified"),
                      (V > 1 and W > 1, "both_moduli"), (V == 1, "trivial_good")]:
        if flag:
            stats[tag] += 1
            if tag not in examples:
                examples[tag] = dict(D=-d, Y=y, q=q, n=n, v=v, u=u, r=r,
                                     V=V, W=W, bad=bad, good=good, root=ref)
    return [y, q, n, digit, bad, good, ref]


def check_data(d, data, stats, examples):
    v, a, b, c, x, y, z = data
    m = a*b*c-v**3
    ys = [(a*y*z-v*x*x)//m, (b*x*z-v*y*y)//m, (c*x*y-v*z*z)//m]
    S = x**3*b*c + y**3*a*c + z**3*a*b
    u, rem = divmod(v*S-x*y*z*(2*a*b*c+v**3), m*m)
    assert not rem and u**2+d*v*v == 4*ys[0]*ys[1]*ys[2]
    V, W = split_modulus(v, a*b*c)
    # Test both directions of the translated congruence for positive d | m.
    for delta in (1, gcd(m, 30), abs(m)):
        t = m//delta
        for q, K in zip((a, b, c), (1, -2, 3)):
            power = K*pow(q*W, -1, V) % V
            r = V*7-delta*power
            other = (a*b*c)//q
            assert gcd(t*W, V) == 1
            assert (t*W*r + other*K) % V == 0
            assert (-other*K*pow(t*W, -1, V) + delta*power) % V == 0
            stats["shift_checks"] += 1
    stats["representations"] += 1
    return [row(d, Y, n, q, v, u, V, W, stats, examples)
            for Y, q, n in zip(ys, (a, b, c), (x, y, z))]


def census():
    stats, examples = Counter(), {}
    pairs = R["planes"]["pairs"]
    flags = pairs["fundamentals"](2**17)
    fields = []
    for i in range(10, 17):
        marked = pairs["marked_forms"](2**i, 2**(i+1), flags)
        fields.extend(d for d, labels in marked.items() if len(labels) >= 2)
    assert len(fields) == 310
    for d in sorted(fields)+[3321607, 3640387]:
        labels = R["planes"]["order_three_lines"](d, None)
        stats["fields"] += 1
        for plane in R["all_planes"](d, labels):
            stats["planes"] += 1
            for omit in plane:
                triple = tuple(f for f in plane if f != omit)
                data = R["forward"](d, (*triple, omit))
                if any(R["classify"](z) != "nondegenerate" for z in data):
                    assert all(R["classify"](z) != "nondegenerate" for z in data)
                    continue
                assert len(data) == 48
                for z in data:
                    check_data(d, z, stats, examples)
    return dict(stats=stats, examples=examples)


def boundary_tests():
    # Equality in either strict inequality must reject, including the half-grid.
    stats = Counter()
    for y in range(2, 128):
        for l in range(-y, y+1):
            boundary = 4*y*y-l*l
            for d in [boundary-1, boundary, boundary+1]:
                expected = 0 < abs(l) < y and 4*y*y < l*l+d
                for shift in [-2, 0, 3]:
                    assert inside(l+shift*2*y, 2*y, d, y) == expected
                    stats["accepted" if expected else "rejected"] += 1
                    stats["equalities"] += d == boundary
    return stats


def grid_tests():
    # Exact Fourier inversion over a finite field. This tests the indexing
    # and the sign convention. It does not test complex cancellation.
    p = 65537
    cases = entries = 0
    for V in (1, 2, 4, 8, 16, 32, 64):
        root = pow(3, (p-1)//V, p)
        assert pow(root, V, p) == 1 and (V == 1 or pow(root, V//2, p) == p-1)
        powers = [pow(root, i, p) for i in range(V)]
        for y in (7, 12, 15):
            for r in (0, 1, y//2, y-1):
                d = 4*y*y-r*r
                for shift in (0, 3, 2*y+1, -17):
                    values = [int(inside(shift+2*y*i, 2*y*V, d, y)) for i in range(V)]
                    assert abs(Q(sum(values), V)-Q(y-r, y)) <= Q(2, V)
                    coeff = [sum(x*powers[-k*i % V] for i, x in enumerate(values))
                             *pow(V, -1, p) % p for k in range(V)]
                    for i, value in enumerate(values):
                        assert sum(c*powers[k*i % V] for k, c in enumerate(coeff)) % p == value
                    entries += V
                    cases += 1
    return dict(grids=cases, entries=entries, characteristic=p)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    report = census()
    report["worked_example"] = check_data(45131, (6, 5, 1, 7, 47, -51, -3), Counter(), {})
    report["boundary"] = boundary_tests()
    report["grid"] = grid_tests()
    print(json.dumps(report, indent=2, sort_keys=True))
