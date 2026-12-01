"""Check equal-discriminant pencils using integer arithmetic. Run with Python 3."""

from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt


def hessian(f):
    a, b, c, e = f
    return b*b - a*c, b*c - a*e, c*c - b*e


def discriminant(f):
    a, b, c = hessian(f)
    return b*b - 4*a*c


def companion(f):
    a, b, c, e = f
    return (2*b**3 - 3*a*b*c + a*a*e, b*b*c - 2*a*c*c + a*b*e,
            2*b*b*e - a*c*e - b*c*c, 3*b*c*e - a*e*e - 2*c**3)


def combine(f, g, s, t):
    return tuple(s*a + t*b for a, b in zip(f, g))


def check_ideal_cube(f):
    a, b, c = hessian(f)
    disc = b*b - 4*a*c
    parity = disc % 2
    # omega=(parity+sqrt(disc))/2, with omega^2=parity*omega+constant.
    constant = (disc-parity)//4

    def mul(x, y):
        return (x[0]*y[0] + constant*x[1]*y[1],
                x[0]*y[1] + x[1]*y[0] + parity*x[1]*y[1])

    def conjugate(x):
        return x[0] + parity*x[1], -x[1]

    u = (-(b+parity)//2, 1)
    alpha = (a*f[1] + f[0]*u[0], f[0])
    assert mul(alpha, conjugate(alpha)) == (a**3, 0)
    # I=(a,u) has norm a. Check all four generators of I^3 lie in (alpha).
    power = (1, 0)
    for j in range(4):
        numerator = mul(power, conjugate(alpha))
        assert all(a**(3-j)*z % a**3 == 0 for z in numerator)
        power = mul(power, u)
    assert 0 < b < a < c and a > 1 and gcd(a, b, c) == 1


def gather(limit):
    squarefree = bytearray([1])*(limit+1)
    for k in range(2, isqrt(limit)+1):
        for n in range(k*k, limit+1, k*k):
            squarefree[n] = 0

    def fundamental(disc):
        if disc % 4 == 1:
            return squarefree[-disc]
        return disc % 4 == 0 and (disc//4) % 4 in (2, 3) and squarefree[-disc//4]

    groups = defaultdict(list)
    for f in product(range(1, 13), range(-14, 15), range(-24, 25), range(-42, 43)):
        a, b, c = hessian(f)
        if 0 < b < a < c:
            disc = b*b - 4*a*c
            if -limit <= disc < -4 and fundamental(disc):
                groups[disc].append(f)
    return groups


def secant_coefficients(pair, other):
    f, g = pair
    h, k = other

    def difference(t):
        return discriminant(combine(f, h, 1, t)) - discriminant(combine(g, k, 1, t))

    z1, zm1, z2 = difference(1), difference(-1), difference(2)
    assert (z1+zm1) % 2 == 0 and (z1-zm1) % 2 == 0
    c2, odd = (z1+zm1)//2, (z1-zm1)//2
    assert (z2-4*c2-2*odd) % 6 == 0
    c3 = (z2-4*c2-2*odd)//6
    c1 = odd-c3
    for t in (-2, 3):
        assert difference(t) == t*(c1+t*(c2+t*c3))
    return c1, c2, c3


def jacobian_orders():
    # Coefficients of -F(t,1), including the square leading coefficient 144.
    coeff = (144, -48, -692, -1828, -1139, 810, 1525)
    orders = {}
    for p in (13, 19, 29, 43, 47, 53, 59, 61, 67, 71, 73):
        def trim(poly):
            while poly and poly[-1] == 0:
                poly.pop()
            return poly

        poly = trim([c % p for c in reversed(coeff)])
        deriv = trim([j*poly[j] % p for j in range(1, len(poly))])
        while deriv:
            while len(poly) >= len(deriv):
                shift = len(poly)-len(deriv)
                scale = poly[-1]*pow(deriv[-1], -1, p) % p
                for j, z in enumerate(deriv):
                    poly[j+shift] = (poly[j+shift]-scale*z) % p
                trim(poly)
            poly, deriv = deriv, poly
        if len(poly) != 1:
            continue

        squares = {i*i % p for i in range(1, p)}
        nonsquare = next(i for i in range(2, p) if i not in squares)

        def sign(x):
            x %= p
            return 0 if x == 0 else (1 if x in squares else -1)

        n1 = 2
        n2 = 2
        for a in range(p):
            for b in range(p):
                # Evaluate in F_p[sqrt(nonsquare)] by Horner's rule.
                u, v = 0, 0
                for c in coeff:
                    u, v = ((u*a + nonsquare*v*b + c) % p, (u*b + v*a) % p)
                n2 += 1 + sign(u*u - nonsquare*v*v)
                if b == 0:
                    n1 += 1 + sign(u)
        size = (n1*n1+n2)//2 - p
        assert (n1*n1+n2) % 2 == 0 and size % 9 == 0
        orders[p] = size
        print("good prime, curve over Fp and Fp2, Jacobian", p, n1, n2, size)
    assert orders[13] == 135 and orders[53] == 2736
    assert gcd(orders[13], orders[53]) == 9 and gcd(*orders.values()) == 9
    print("gcd of Jacobian orders", gcd(*orders.values()))
    return orders


def check():
    groups = gather(70000)
    pairs = []
    for disc in sorted(groups, reverse=True):
        cubics = groups[disc]
        if len(cubics) < 2:
            continue
        for f in cubics:
            check_ideal_cube(f)
            j = companion(f)
            h = hessian(f)
            for s, t in ((1, -1), (2, 1), (0, 1), (3, 2)):
                scale = s*s - disc*t*t
                blend = combine(f, j, s, t)
                assert hessian(blend) == tuple(scale*z for z in h)
                assert discriminant(blend) == disc*scale**2
        for f, g in combinations(sorted(cubics), 2):
            assert hessian(f) != hessian(g)
            pairs.append((disc, (f, g)))

    field_count = len({disc for disc, pair in pairs})
    assert field_count >= 40
    # One actual independent pair per field, preserving all fields in the box.
    sample = dict(pairs)
    secants = 0
    for a, b in combinations(sample, 2):
        assert any(secant_coefficients(sample[a], sample[b]))
        secants += 1
    assert secants == field_count*(field_count-1)//2
    print("fields, independent pairs in coefficient box, cross-field secants",
          field_count, len(pairs), secants)

    explicit = ((1, 4, -7, -41), (1, 0, -17, -15))
    assert explicit[0] in groups[-19427] and explicit[1] in groups[-19427]
    other_disc = max(d for d in sample if d != -19427)
    print("worked secant", other_disc, sample[other_disc], -19427, explicit,
          secant_coefficients(sample[other_disc], explicit))
    jacobian_orders()
    print("PASS ideal cubes, fixed-squareclass pencils and cross-field secants")


if __name__ == "__main__":
    check()
