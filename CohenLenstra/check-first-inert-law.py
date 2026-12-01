"""Enclose the two local-density laws with integer interval arithmetic."""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt

SCALE = 10**60
COUNT = 384


def first_primes(count):
    result = []
    n = 2
    while len(result) < count:
        if all(n % p for p in result if p <= isqrt(n)):
            result.append(n)
        n += 1
    return result


def floor_at_scale(x):
    return x.numerator * SCALE // x.denominator


def ceil_at_scale(x):
    return -floor_at_scale(-x)


def cube_root_interval(q):
    low, high = 0, SCALE
    while high - low > 1:
        mid = (low + high) // 2
        if q * mid**3 <= SCALE**3:
            low = mid
        else:
            high = mid
    return Fraction(low, SCALE), Fraction(high, SCALE)


def delta(t):
    return (1 + t) * (1 + t*t) + t**3 * (1 + t)**2


def hazards(q):
    a = Fraction(q, 3 * (q + 1))
    lo, hi = cube_root_interval(q)
    numerator = 1 + Fraction(1, q)
    return ((floor_at_scale(a), ceil_at_scale(a)),
            (floor_at_scale(numerator / (3 * delta(hi))),
             ceil_at_scale(numerator / (3 * delta(lo)))))


def times(left, right):
    """Endpoints are scaled integers, and both quantities are nonnegative."""
    return (left[0] * right[0] // SCALE,
            -(-left[1] * right[1] // SCALE))


def enclose_moments(primes, law):
    survival = (SCALE, SCALE)
    moments = [[0, 0], [0, 0]]
    masses = []
    for q in primes:
        hazard = hazards(q)[law]
        mass = times(survival, hazard)
        masses.append(mass)
        for s in (1, 2):
            moments[s-1][0] += mass[0] * q**s
            moments[s-1][1] += mass[1] * q**s
        survival = times(survival, (SCALE - hazard[1], SCALE - hazard[0]))
    # All hazards are >= 1/24. Rosser-Schoenfeld gives prime number k <= 2*k^2.
    # Starting at k = COUNT+1, bound the tail by a geometric majorant.
    k = len(primes) + 1
    for s in (1, 2):
        ratio = Fraction(23, 24) * Fraction(k + 1, k)**(2*s)
        assert ratio < 1
        extra = Fraction(survival[1], SCALE) * (2*k*k)**s / (1 - ratio)
        moments[s-1][1] += ceil_at_scale(extra)
    return moments, masses


def show_interval(bounds):
    with localcontext() as ctx:
        ctx.prec = 72
        return "[" + ", ".join(str(Decimal(n) / SCALE) for n in bounds) + "]"


def main():
    primes = first_primes(COUNT)
    main_moments, main_masses = enclose_moments(primes, 0)
    secondary_moments, secondary_masses = enclose_moments(primes, 1)
    for name, moments in (("primary", main_moments), ("secondary", secondary_moments)):
        for s, bounds in enumerate(moments, 1):
            assert 0 < bounds[1] - bounds[0] < SCALE // 10**24
            print(name, "moment", s, show_interval(bounds))
    for i, q in enumerate(primes[:6]):
        primary, secondary = main_masses[i], secondary_masses[i]
        below = secondary[1] < primary[0]
        above = secondary[0] > primary[1]
        assert (below, above) == (q < 11, q >= 11)
        print(q, "secondary mass", "below" if below else "above", "primary mass")
    print("PASS: two full moments of each local law and the finite sign comparisons")


if __name__ == "__main__":
    main()
