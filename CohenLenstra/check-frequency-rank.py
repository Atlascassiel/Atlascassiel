"""Finite checks for FrequencyRank.md. Run python -I -B check-frequency-rank.py."""
from collections import Counter
from itertools import combinations, product
from math import prod
import json
from fractions import Fraction as Q


def verify_exponents():
    """Keep decimal power budgets exact. This checks arithmetic, not estimates."""
    D, E, H = Q("2.501"), Q(".013"), Q(".502")
    pack = 2*D-Q("4.997")
    assert pack == Q(".005") and D-Q("1.999") == H
    assert (2*pack-E)/3 == Q("-.001")
    assert 2*Q("2.491")-Q("4.997")+E == Q("-.002")
    t, j, joint = 3-(Q("2.491")-E), pack+E, D+2*E-Q("1.997")
    assert (t, j, joint) == (Q(".522"), Q(".018"), Q(".530"))
    small_form = max(3+3*Q(".31"), 2+4*Q(".31"))
    planes = 4*j+5*H+2-Q(".62")
    raw = 2+3*H+joint
    small_factor = (Q("1.65")+max(2+j, t+3*H)-Q(".94"))/3
    costs = [small_form, planes, raw-1, raw-(H-Q(".44")), raw-Q(".06"),
             2+3*H+Q(".45")+j, raw-1+small_factor, 3+H, 2+3*H]
    assert max(costs) <= Q("3.980")
    assert max(costs)+pack < Q("3.999")
    return dict(raw=str(raw), planes=str(planes), max_exception=str(max(costs)),
                large_e_power=str((2*pack-E)/3))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def det(x, y, z):
    a, b, c = x
    d, e, f = y
    g, h, i = z
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def cubic(q, u):
    v, a, b, c = q
    x, y, z = u
    return a*x**3+b*y**3+c*z**3-3*v*x*y*z


def matrix(u, w):
    x, y, z = u
    X, Y, Z = w
    return ((-3*x*y*z, x**3, y**3, z**3),
            (-3*(X*y*z+x*Y*z+x*y*Z), 3*x*x*X, 3*y*y*Y, 3*z*z*Z),
            (-3*(x*Y*Z+X*y*Z+X*Y*z), 3*x*X*X, 3*y*Y*Y, 3*z*Z*Z),
            (-3*X*Y*Z, X**3, Y**3, Z**3))


def cases():
    # One example for each chosen prime and each available unit slope,
    # followed by shared-prime charts and simultaneous direction tests.
    pairs = {}
    for p in (5, 7, 11, 13, 17, 19):
        for v, a, b, c in product(range(1, 7), repeat=4):
            m = a*b*c-v**3
            if m % p or m % (p*p) == 0 or v % p == 0:
                continue
            for l in range(1, p):
                if (a*l**3-b) % p:
                    continue
                k = v*pow(a*l, -1, p) % p
                assert (a*k**3-c) % p == 0
                pairs.setdefault((p, l), ((v, a, b, c), [(p, (1, l, k))]))
    yield from pairs.values()
    for p in (5, 7, 11, 13):
        yield (p, p, 1, 1), [(p, (0, 1, 1))]
    q = (15, 8, 8, -20)
    for l in (1, 7, 11):
        yield q, [(7, (1, 1, 1)), (19, (1, l, 15*pow(8*l, -1, 19) % 19))]


def check_pair(q, r, u, w, counts):
    x, y, z = u
    X, Y, Z = w
    minors = (x*Y-X*y, x*Z-X*z, y*Z-Y*z)
    if not any(minors):
        return
    if not all(a or b for a, b in zip(u, w)):
        assert r <= 8 and all(n % r == 0 for n in minors)
        counts["zero_form_outside_size_hypothesis"] += 1
        return
    M = matrix(u, w)
    f = tuple(dot(row, q) for row in M)
    assert any(f) and all(n % r == 0 for n in f)
    A, B, C, D = (n//r for n in f)
    polar = (3*X*Y*Z, -x*Y*Z-X*y*Z-X*Y*z, X*y*z+x*Y*z+x*y*Z, -3*x*y*z)
    assert dot(polar, (A, B, C, D)) == 0
    assert any(polar) and all(dot(polar, col) == 0 for col in zip(*M))
    assert det(*(row[1:] for row in M[:3])) == 9*x*y*z*prod(minors)
    assert any(det(*rows) for cols in combinations(zip(*M), 3)
               for rows in combinations(zip(*cols), 3))
    for S, T in ((2, -1), (1, 2)):
        arg = tuple(S*a+T*b for a, b in zip(u, w))
        assert cubic(q, arg) == r*(A*S**3+B*S*S*T+C*S*T*T+D*T**3)
    counts["independent_pairs"] += 1
    counts["proportional_coordinate_forms"] += 0 in minors
    counts["pairs_with_zero_entry"] += 0 in u+w


def main():
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    counts = Counter()
    example = None
    for q, lines in cases():
        counts["lattices"] += 1
        v, a, b, c = q
        r = prod(p for p, _ in lines)
        m = a*b*c-v**3
        assert m and m % r == 0
        t = m//r
        U = [u for u in product(range(-2, 3), repeat=3)
             if u > (0, 0, 0) and all(dot(u, l) % p == 0 for p, l in lines)]
        for u in U:
            counts["frequencies"] += 1
            L = cubic(q, u)
            assert L % r == 0
            if not L:
                counts["exact_zeros"] += 1
                continue
            x, y, z = u
            j = L//r
            P, Q = j*a*b-t*z**3, j*a*c-t*y**3
            C = j*j*a*v**3+j*a*a*t*x**3-3*j*a*t*v*x*y*z+t*t*y**3*z**3
            assert P*Q == C
            counts["nonzero_multiples"] += 1
            if C == 0:
                counts["zero_product"] += 1
                if example is None:
                    example = dict(primary=q, frequency=u, r=r, j=j, t=t, factors=[P, Q])
            else:
                assert C % P == 0 and (P+t*z**3)//(j*a) == b
                assert (C//P+t*y**3)//(j*a) == c
        for u, w in combinations(U, 2):
            check_pair(q, r, u, w, counts)
    assert counts["proportional_coordinate_forms"] and counts["zero_product"]
    print(json.dumps(dict(counts=counts, zero_product_example=example,
                          exponents=verify_exponents(),
                          height=2, sign="first nonzero coordinate positive"),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
