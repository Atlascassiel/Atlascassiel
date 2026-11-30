"""Exact checks for bounded moments of split-prime power tests."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil, floor, prod


def partitions(n, largest=None):
    if n == 0:
        yield ()
        return
    for part in range(min(n, largest or n), 0, -1):
        for rest in partitions(n - part, part):
            yield (part,) + rest


@cache
def eta(p, n):
    return prod((1 - Fraction(1, p**i) for i in range(1, n + 1)), start=Fraction(1))


def automorphisms(p, shape):
    ranks = [sum(a >= j for a in shape) for j in range(1, max(shape, default=0) + 1)]
    result = p ** sum(r*r for r in ranks) * prod(eta(p, m) for m in Counter(shape).values())
    result = Fraction(result)
    assert result.denominator == 1
    return result.numerator


def profile(shape, level):
    return sum(min(a, level) for a in shape)


def cardinal_polynomial(q, a, b, z):
    return prod(
        ((z - q**i) / (q**a - q**i) for i in range(a + b + 1) if i != a),
        start=Fraction(1),
    )


def check_interpolation():
    count = 0
    for p in (3, 5, 7):
        q = Fraction(1, p)
        for a in range(8):
            for b in (2, 4, 6):
                error = q ** (b*(b+1)//2) / (eta(p, a)*eta(p, b))
                assert 0 < error < 1
                for t in range(a + b + 15):
                    val = cardinal_polynomial(q, a, b, q**t)
                    if t <= a+b:
                        assert val == int(t == a)
                    else:
                        assert 0 <= val <= error
                    count += 1
                assert cardinal_polynomial(q, a, b, 0) == error
    print(f"{count} exact interpolation checks passed, including tails at every prime")


def moment_bounds(p, levels, max_order_exponent=21, product_terms=28):
    total = Fraction(0)
    for n in range(max_order_exponent + 1):
        weight = Fraction(0)
        for shape in partitions(n):
            raw_mass = Fraction(1, automorphisms(p, shape))
            weight += raw_mass
            total += raw_mass * Fraction(1, p**sum(profile(shape, j) for j in levels))
        assert weight == 1 / (p**n * eta(p, n))
    eta_hi = eta(p, product_terms)
    eta_lo = eta_hi * (1 - Fraction(1, (p-1)*p**product_terms))
    group_tail = Fraction(1, (p-1)*p**max_order_exponent)
    return eta_lo*total, eta_hi*total + group_tail


def certified_decimal(p, levels, digits=9):
    lo, hi = moment_bounds(p, levels)
    scale = 10**digits
    lower, upper = floor(lo*scale), ceil(hi*scale)
    assert Fraction(lower, scale) <= lo <= hi <= Fraction(upper, scale)
    return f"[{lower/scale:.{digits}f}, {upper/scale:.{digits}f}]"


if __name__ == "__main__":
    check_interpolation()
    for p, levels in ((3, (1,)), (3, (1, 1)), (3, (2,)), (3, (1, 2)), (5, (1,))):
        print(f"p={p} levels={levels} model moment {certified_decimal(p, levels)}")
