"""Exact checks for OutsideSquares.md. Run with python -I -B."""
from itertools import product
import json


def form(q, u):
    v, a, b, c = q
    x, y, z = u
    return a*x**3+b*y**3+c*z**3-3*v*x*y*z


def sextic(q, n):
    v, a, b, c = q
    x, y, z = n
    s = x**3*b*c+y**3*a*c+z**3*a*b
    t = x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
    return s*s-6*v*v*x*y*z*s-4*(a*b*c-v**3)*t+3*v*x*x*y*y*z*z*(4*a*b*c-v**3)


def canonical(n, p):
    scale = next(v for v in n if v % p)
    return tuple(x*pow(scale, -1, p) % p for x in n)


def projective(p):
    for i in range(3):
        for rest in product(range(p), repeat=2-i):
            yield (0,)*i+(1,)+rest


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def gradient(q, n, p):
    return tuple(((sextic(q, tuple(x+(i == j)*p for j, x in enumerate(n)))-
                   sextic(q, n))//p) % p for i in range(3))


def smooth_check(q, p, n, grad):
    value = sextic(q, n)//p
    assert dot(grad, n) % p == 0
    passing = zeros = attempts = 0
    # Write x = t*n + p*h. A unit t gives exactly the required square test.
    for t in range(p):
        for h in product(range(p), repeat=3):
            linear = (t*value+dot(h, grad)) % p
            if t:
                x = tuple(t*ni+p*hi for ni, hi in zip(n, h))
                assert (sextic(q, x) % (p*p) == 0) == (linear == 0)
                passing += int(linear == 0)
                attempts += 1
            else:
                zeros += int(linear == 0)
    assert passing == (p-1)*p*p and zeros == p*p
    assert passing+zeros == p**3  # p^6 classes in the ambient space modulo p^2
    return attempts


def check(q, p):
    v, a, b, c = q
    assert (v*a*b*c*(a*b*c-v**3)) % p
    points = list(projective(p))
    tangents = set()
    for u in points:
        if form(q, u) % p:
            continue
        x, y, z = u
        n = canonical((a*x*x-v*y*z, b*y*y-v*x*z, c*z*z-v*x*y), p)
        assert n not in tangents
        tangents.add(n)
    dual = {n for n in points if sextic(q, n) % p == 0}
    assert tangents == dual
    smooth = {}
    attempted = 0
    for n in sorted(dual):
        grad = gradient(q, n, p)
        if any(grad):
            smooth[n] = grad
            attempted += smooth_check(q, p, n, grad)
    # The p-divisible vector p*u can meet only boundedly many smooth lattices.
    incidences = [sum(dot(grad, u) % p == 0 for grad in smooth.values()) for u in points]
    assert max(incidences) <= 30
    return dict(primary=q, p=p, projective_points=len(points), tangents=len(dual),
                smooth=len(smooth), singular=len(dual)-len(smooth),
                checked_lifts=attempted, max_smooth_incidence=max(incidences))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    rows = [check((2, 3, 4, 1), p) for p in (7, 11, 13, 17, 19)]
    rows.extend(check((15, 8, 8, -20), p) for p in (11, 13, 17))
    print(json.dumps(dict(rows=rows, total_lifts=sum(r['checked_lifts'] for r in rows),
                          smooth=sum(r['smooth'] for r in rows),
                          singular=sum(r['singular'] for r in rows)), indent=2))
