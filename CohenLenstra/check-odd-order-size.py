"""Check the odd orders by reduced forms and enclose the comparison model's mass."""

from collections import Counter
from fractions import Fraction
from math import ceil, floor, isqrt, log, sqrt
from pathlib import Path
from runpy import run_path


directory = Path(__file__).resolve().parent
forms = run_path(str(directory / "check-order-characters.py"))
weight_interval = run_path(str(directory / "check-prime-surplus.py"))["weight_interval"]


def powers(n, sieve):
    while n > 1:
        p = sieve[n]
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        yield p, exponent


def verify(x):
    sieve = forms["smallest_prime_factors"](x)
    classes = forms["class_numbers"](x)
    y = isqrt(x)
    lower = ceil(sqrt(x) / log(x)**(2*log(2)))
    upper = floor(sqrt(x) / log(x)**(log(2)/2))
    sizes = Counter()
    for m in range(3, x+1):
        discriminant_factors = forms["prime_discriminants"](-m, sieve)
        if discriminant_factors is None:
            continue
        h = classes[-m]
        twos = (h & -h).bit_length() - 1
        rank = len(discriminant_factors)-1
        assert twos >= rank
        odd = h >> twos
        assert odd % 2 and (h >> rank) == odd * (1 << (twos-rank))
        sizes[odd] += 1

    full_hits = sum(count for n, count in sizes.items() if lower <= n <= upper)
    visible_hits = captured = 0
    for n, count in sizes.items():
        visible = 1
        for p, exponent in powers(n, sieve):
            if p <= y:
                visible *= p**exponent
        assert visible == n or visible*(y+1) <= n
        if lower <= visible <= upper:
            visible_hits += count
        if visible == n:
            captured += count

    harmonic_mass = Fraction(0)
    for n in range(lower, upper+1):
        if n % 2 == 0:
            continue
        mass = Fraction(1, n)
        for p, exponent in powers(n, sieve):
            assert p <= y
            for j in range(1, exponent+1):
                mass /= 1 - Fraction(1, p**j)
        harmonic_mass += mass
    model_low = model_high = harmonic_mass
    for p in range(3, y+1, 2):
        if sieve[p] == p:
            low, high = weight_interval(p, depth=18)
            model_low *= low
            model_high *= high
    assert 0 < model_low < model_high < 1
    assert model_high - model_low < Fraction(1, 10**8)
    print(f"X={x} fields={sizes.total()} window={lower}..{upper} full hits={full_hits} "
          f"visible hits={visible_hits} captured={captured} "
          f"model=[{float(model_low):.10f},{float(model_high):.10f}]")


if __name__ == "__main__":
    for bound in (10000, 40000, 100000):
        verify(bound)
