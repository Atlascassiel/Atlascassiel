"""Certify trivial-group frequency signs with rational bounds for the Euler products."""

from collections import Counter
from fractions import Fraction
from math import fsum, isqrt, log
from pathlib import Path
from runpy import run_path


quadratic = run_path(str(Path(__file__).with_name("check-order-characters.py")))


def weight_interval(p, depth=36):
    """The omitted product is between 1 minus the omitted sum and 1."""
    upper = Fraction(1)
    for j in range(1, depth + 1):
        upper *= 1 - Fraction(1, p**j)
    lower = upper * (1 - Fraction(1, p**depth * (p-1)))
    return lower, upper


def verify(bound):
    factors = quadratic["smallest_prime_factors"](bound)
    classes = quadratic["class_numbers"](bound)
    primes = [p for p in range(3, isqrt(bound)+1) if factors[p] == p]
    divisibility, log_h, genus = Counter(), [], []
    for n in range(3, bound+1):
        local = quadratic["prime_discriminants"](-n, factors)
        if local is None:
            continue
        h = classes[-n]
        g = len(local)-1
        assert h > 0 and h % (2**g) == 0
        remaining, odd_radical = h, 1
        while remaining > 1:
            p = factors[remaining]
            if p % 2:
                odd_radical *= p
                divisibility[p] += 1
            while remaining % p == 0:
                remaining //= p
        assert h % (2**g * odd_radical) == 0
        log_h.append(log(h))
        genus.append(g)
    fields = len(genus)
    expected, observed, positive = [], [], []
    for p in primes:
        lo, hi = weight_interval(p)
        frequency = 1 - Fraction(divisibility[p], fields)
        if frequency > hi:
            positive.append(p)
        else:
            assert frequency < lo
        expected.append(log(p) * float(1-(lo+hi)/2))
        observed.append(log(p) * divisibility[p]/fields)
    surplus = fsum(expected) - fsum(observed)
    lower = fsum(expected) - fsum(log_h)/fields + log(2)*sum(genus)/fields
    assert surplus >= lower - 1e-12
    print(f"X={bound} fields={fields} positive signs={len(positive)}/{len(primes)} "
          f"largest={max(positive)} total surplus={surplus:.9f} genus bound={lower:.9f} "
          f"sum of prime incidences={sum(divisibility[p] for p in primes)}")


if __name__ == "__main__":
    for bound in (10000, 40000, 100000):
        verify(bound)
