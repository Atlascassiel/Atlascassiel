"""Exact finite checks for TangentHeight.md. Use python -I -B check-tangent-height.py."""
from itertools import product
from math import gcd
from collections import Counter
import json


def primitive(w):
    g = gcd(*w)
    assert g
    sign = 1 if next(t for t in w if t) > 0 else -1
    return tuple(sign*t//g for t in w)


def directions(H):
    return [w for w in product(range(-H, H+1), repeat=3)
            if any(w) and w == primitive(w)]


def cubic(q, u):
    v, a, b, c = q
    x, y, z = u
    return a*x**3+b*y**3+c*z**3-3*v*x*y*z


def sextic(q, w):
    v, a, b, c = q
    x, y, z = w
    A = x**3*b*c+y**3*a*c+z**3*a*b
    return (A*A-6*v*v*x*y*z*A
            -4*(a*b*c-v**3)*(x**3*y**3*c+x**3*z**3*b+y**3*z**3*a)
            +3*v*x*x*y*y*z*z*(4*a*b*c-v**3))


def contact(q, w):
    """Find the repeated binary root, including infinity and triple contact."""
    v, *abc = q
    k = next(i for i, t in enumerate(w) if t)
    i, j = (k+1) % 3, (k+2) % 3
    a, b, c = abc[i], abc[j], abc[k]
    x, y, z = w[i], w[j], w[k]
    A, D = a*z**3-c*x**3, b*z**3-c*y**3
    B, C = 3*x*(v*z*z-c*x*y), 3*y*(v*z*z-c*x*y)
    if A == B == 0:
        S, T = 1, 0
    elif B*B != 3*A*C:
        S, T = 9*A*D-B*C, 2*(B*B-3*A*C)
    else:
        S, T = -B, 3*A
    r = [0, 0, 0]
    r[i], r[j], r[k] = z*S, z*T, -x*S-y*T
    return primitive(r)


def tangent(q, u):
    v, a, b, c = q
    x, y, z = u
    return a*x*x-v*y*z, b*y*y-v*x*z, c*z*z-v*x*y


def check(q, u, w):
    v, a, b, c = q
    m = a*b*c-v**3
    r = tangent(q, u)
    g = gcd(*r)
    assert not cubic(q, u) and not sextic(q, w)
    assert contact(q, w) == u and primitive(r) == w
    assert (a*b*c*m) % (g*g) == 0
    H, K = max(map(abs, u)), max(map(abs, q))
    for i in range(3):
        a, b, c = (q[1+(i+j) % 3] for j in range(3))
        x, y, z = (u[(i+j) % 3] for j in range(3))
        s, t = r[(i+1) % 3], r[(i+2) % 3]
        Q = b*c*(y*s+z*t)**2-2*v*x*(c*z*s*s+b*y*t*t)-3*v*v*x*x*s*t
        assert a*m*x**6 == Q and Q % g**2 == 0
        assert abs(Q) <= 11*K*K*H*H*g*g*max(map(abs, w))**2
    return g


def main():
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    values = [x for x in range(-4, 5) if x]
    U, W = directions(5), directions(4)
    counts = Counter()
    peak = {"g": 0}
    for q in product(values, repeat=4):
        v, a, b, c = q
        m = a*b*c-v**3
        if not m:
            continue
        counts["tuples"] += 1
        from_cubic = {(u, primitive(tangent(q, u))) for u in U if not cubic(q, u)}
        from_sextic = {(contact(q, w), w) for w in W if not sextic(q, w)}
        counts["from_cubic"] += len(from_cubic)
        counts["from_sextic"] += len(from_sextic)
        counts["overlap"] += len(from_cubic & from_sextic)
        assert all(max(map(abs, w)) > 4 for u, w in from_cubic-from_sextic)
        assert all(max(map(abs, u)) > 5 for u, w in from_sextic-from_cubic)
        for u, w in sorted(from_cubic | from_sextic):
            g = check(q, u, w)
            counts["pairs"] += 1
            counts["zero_coordinate"] += 0 in u
            counts["g_over_one"] += g > 1
            counts["g_square_sharp"] += g*g == abs(a*b*c*m)
            if g > peak["g"]:
                peak = dict(g=g, primary=q, point=u, line=w, gradient_over_three=tangent(q, u),
                            determinant=m, abc_times_m=a*b*c*m)
    print(json.dumps(dict(primary_values=values, primitive_point_height=5,
                          primitive_line_height=4, point_directions=len(U),
                          line_directions=len(W), counts=counts, largest_g=peak),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
