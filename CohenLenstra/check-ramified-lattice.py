"""Construct three distinct quadratic fields with two classes of each tested order.

All arithmetic uses Python integers. The large marking primes have certified
factorizations of q-1, so a primality test does not depend on a probable prime.
"""

from math import gcd, isqrt, prod


def certified_marker(base, exponent, base_factors):
    assert prod(base_factors) == base
    factors = (2, *base_factors)
    assert all(p >= 2 and all(p % d for d in range(2, isqrt(p)+1)) for p in factors)
    q = 2*base**exponent+1
    for p in factors:
        assert any(pow(g, q-1, q) == 1 and gcd(pow(g, (q-1)//p, q)-1, q) == 1
                   for g in range(2, 140)), (p, q)
    assert q % (4*357) == 4*357-1
    return q


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def norm_sq(v):
    return sum(x*x for x in v)


def nearest(numerator, denominator):
    if denominator < 0:
        numerator, denominator = -numerator, -denominator
    return (2*numerator+denominator)//(2*denominator)


def reduced_basis(u, v):
    while True:
        if norm_sq(v) < norm_sq(u):
            u, v = v, u
        multiple = nearest(u[0]*v[0]+u[1]*v[1], norm_sq(u))
        reduced = (v[0]-multiple*u[0], v[1]-multiple*u[1])
        if norm_sq(reduced) >= norm_sq(v):
            return u, v
        v = reduced


def value_mod(a, b, m, modulus):
    A, B = pow(a, m, modulus), pow(b, m, modulus)
    return (A*A-19*A*B+B*B) % modulus


def field_with_marker(m, q):
    # Fixed classes give a/b = 1 at 8, 17, 31 and -1 at 3, 7, 37.
    positive, negative = 8*17*31, 3*7*37
    modulus = positive*negative
    x0 = positive*((-2*pow(positive, -1, negative)) % negative)
    square_root = pow(357, (q+1)//4, q)
    assert square_root*square_root % q == 357
    z = pow((19+square_root)*pow(2, -1, q) % q, pow(m, -1, q-1), q)
    assert value_mod(z, 1, m, q) == 0
    u, v = reduced_basis((m*q, 0), (m*(z-1), 1))
    scaled_det = det(u, v)
    assert abs(scaled_det) == m*q
    u0, v0 = (u[0]//m, u[1]), (v[0]//m, v[1])
    inv_det = pow(det(u0, v0), -1, modulus)
    residue = (x0, 1)
    s0 = det(residue, v0)*inv_det % modulus
    t0 = det(u0, residue)*inv_det % modulus
    length = 96*modulus*max(map(abs, (*u, *v)))
    assert length < q
    center = (3*length//16, 3*length//4)
    s = s0+modulus*nearest(det(center, v)-s0*scaled_det, modulus*scaled_det)
    t = t0+modulus*nearest(det(u, center)-t0*scaled_det, modulus*scaled_det)
    for i, j in ((s, t), (s+modulus, t), (s, t+modulus)):
        x, b = i*u0[0]+j*v0[0], i*u0[1]+j*v0[1]
        assert length <= 8*m*x <= 2*length and length <= 2*b <= 2*length
        a = b+x
        assert (a-b) % positive == 0 and (a+b) % negative == 0 and b % modulus == 1
        assert value_mod(a, b, m, q) == 0
        if value_mod(a, b, m, q*q):
            common = gcd(a, b)
            a, b = a//common, b//common
            assert value_mod(a, b, m, q) == 0 and value_mod(a, b, m, q*q) != 0
            assert 0 < 2*m*(a-b) <= b and gcd(a*b, modulus) == 1
            assert (a-b) % positive == 0 and (a+b) % negative == 0
            return a, b
    raise ArithmeticError("All three points lifted the same simple root")


if __name__ == "__main__":
    markers = [certified_marker(1427, 15, (1427,)),
               certified_marker(713, 17, (23, 31)),
               certified_marker(1427, 19, (1427,))]
    for m in (3, 9, 27, 81, 243, 729, 2187):
        for q in markers:
            a, b = field_with_marker(m, q)
            assert all(value_mod(a, b, m, other) != 0 for other in markers if other != q)
            print(f"m={m} marker={q} a={a} b={b}")
        print(f"m={m} three distinct fields certified by disjoint ramification tests")
