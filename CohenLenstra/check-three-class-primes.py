"""Cubic characters of three explicit ideal classes at split rational primes."""

from fractions import Fraction
from itertools import product
from math import isqrt


CURVES = (
    (Fraction(16), Fraction(1408, 5), Fraction(68, 5)),
    (Fraction(25, 9), Fraction(-220, 27), Fraction(-23, 5)),
    (Fraction(784, 9), Fraction(-68992, 135), Fraction(-76, 5)),
)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def pair_power(value, exponent, q):
    """Exponentiation in F_q[delta] with delta squared equal to -3."""
    def mul(v, w):
        a, b = v
        c, d = w
        return ((a*c - 3*b*d) % q, (a*d + b*c) % q)

    result = (1, 0)
    while exponent:
        if exponent % 2:
            result = mul(result, value)
        value = mul(value, value)
        exponent //= 2
    return result


def local_rows(q):
    def rat(r):
        return r.numerator * pow(r.denominator, -1, q) % q

    roots = {t*t % q: t for t in range(q)}
    two_inv = pow(2, -1, q)
    three_inv = pow(3, -1, q)
    b, c = rat(Fraction(-1712, 375)), rat(Fraction(3136, 1125))
    models = [tuple(map(rat, row)) for row in CURVES]
    delta = roots.get((-3) % q)
    if delta is None:
        zeta = ((-two_inv) % q, two_inv)
        logs = {pair_power(zeta, e, q): e for e in range(3)}
    else:
        zeta = (delta - 1)*two_inv % q
        logs = {pow(zeta, e, q): e for e in range(3)}
    assert len(logs) == 3

    rows = set()
    for s in range(1, q):
        den = (1 - 6*s*s) % q
        if not den:
            continue
        inv = pow(den, -1, q)
        x, y = 12*s*inv % q, (1 + 6*s*s)*inv % q
        u = (1 - y*y) % q
        if not u:
            continue
        ui = pow(u, -1, q)
        f = 5*(u*u+b*u+c) % q
        root = roots.get((-3*f) % q)
        if not root:
            continue
        xs = [-30*u, 5*(1-u), -30*c*(ui-1)]
        zs = [-30*x, 5*y, -30*c*x*y*ui*ui]
        ls = [(v + m*(coord-t)) % q for coord, (t, v, m) in zip(xs, models)]
        if delta is None:
            # Frobenius over the quadratic residue extension equals twice the requested class.
            row = tuple(2*logs[pair_power((-line % q, -z*root*three_inv % q),
                                         (q*q-1)//3, q)] % 3 for line, z in zip(ls, zs))
        else:
            w = root*pow(delta, -1, q) % q
            def cubic_log(z, line):
                value = (z*w-line) % q
                if value:
                    return logs[pow(value, (q-1)//3, q)]
                # The conjugate is a unit here. The product of the two values is a cube.
                conjugate = (-z*w-line) % q
                assert conjugate != 0
                return -logs[pow(conjugate, (q-1)//3, q)] % 3

            row = tuple(cubic_log(z, line) for line, z in zip(ls, zs))
        rows.update((row, tuple(-e % 3 for e in row)))
    return rows


def main():
    all_rows = set(product(range(3), repeat=3))
    sizes = {}
    for q in range(13, 3001):
        if prime(q):
            rows = local_rows(q)
            assert rows <= all_rows
            sizes[q] = len(rows)
    incomplete = [(q, size) for q, size in sizes.items() if size < 27]
    print(f"Checked {len(sizes)} good primes from 13 through 3000.")
    print("Primes with fewer than all 27 vectors:", incomplete)
    print(f"All 27 vectors occur at {len(sizes)-len(incomplete)} primes.")
    assert len(sizes) == 425 and len(incomplete) == 60
    assert incomplete[-1] == (691, 26)
    assert (0, 1, 1) in local_rows(13)
    assert (2, 2, 1) in local_rows(19)
    assert (1, 1, 1) in local_rows(37)


if __name__ == "__main__":
    main()
