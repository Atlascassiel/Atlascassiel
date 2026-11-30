"""Check quadratic excess, normalized Ramanujan sums and optimal torsion cutoffs."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt


def smallest_prime_factors(bound):
    factors = list(range(bound + 1))
    for p in range(2, isqrt(bound) + 1):
        if factors[p] == p:
            for multiple in range(p * p, bound + 1, p):
                if factors[multiple] == multiple:
                    factors[multiple] = p
    return factors


def prime_discriminants(D, factors):
    """Return prime discriminants whose product is D, or None for nonfundamental D."""
    m = abs(D)
    twos = (m & -m).bit_length() - 1
    m >>= twos
    if twos not in (0, 2, 3):
        return None
    odd, sign = [], 1
    while m > 1:
        p = factors[m]
        m //= p
        if m % p == 0:
            return None
        signed = p if p % 4 == 1 else -p
        odd.append(signed)
        if signed < 0:
            sign = -sign
    two_part = -sign * 2**twos
    if two_part == 1:
        return odd
    if two_part in (-4, 8, -8):
        return odd + [two_part]
    return None


@lru_cache(maxsize=400)
def character_masks(d):
    """Encode the positive and negative values of a prime character, one bit per byte."""
    m = abs(d)
    positive, negative = bytearray(m), bytearray(m)
    if m == 4 or m == 8:
        residues = {-4: (1,), 8: (1, 7), -8: (1, 3)}[d]
        for a in range(1, m, 2):
            (positive if a in residues else negative)[a] = 1
    else:
        for a in range(1, (m + 1) // 2):
            positive[a * a % m] = 1
        for a in range(1, m):
            negative[a] = 1 - positive[a]
    return int.from_bytes(positive, "little"), int.from_bytes(negative, "little")


def half_excess(D, local):
    length = (abs(D) + 1) // 2
    mask = (1 << (8 * length)) - 1
    pos, neg = mask, 0
    for d in local:
        plus, minus = character_masks(d)
        period = abs(d)
        while period < length:
            plus |= plus << (8 * period)
            minus |= minus << (8 * period)
            period *= 2
        pos, neg = (pos & plus) | (neg & minus), (pos & minus) | (neg & plus)
    return pos.bit_count() - neg.bit_count()


def class_numbers(bound):
    """Enumerate primitive reduced positive definite binary quadratic forms."""
    counts = Counter()
    for a in range(1, isqrt(bound // 3) + 1):
        for b in range(-a, a + 1):
            if b == -a:
                continue
            for c in range(a, (bound + b * b) // (4 * a) + 1):
                if (c == a and b < 0) or gcd(gcd(a, b), c) != 1:
                    continue
                counts[b * b - 4 * a * c] += 1
    return counts


def character_numerator(z, p, k):
    """(p-1) times the normalized sum of the primitive characters modulo p^k."""
    if z % (p**k) == 0:
        return p - 1
    return -int(z % (p ** (k - 1)) == 0)


def model_averages(p):
    q = Fraction(1, p)
    eta, products = Fraction(1), [Fraction(1)]
    for j in range(1, 61):
        eta *= 1 - q**j
        products.append(eta)
    lower = eta * (1 - q**61 / (1 - q))
    data = []
    omitted = Fraction(0)
    for n in range(4):
        omitted += q**(2*n) / ((1 - q) * products[n])
        lo, hi = 1 - eta*omitted, 1 - lower*omitted
        assert 0 < lo <= hi and hi - lo < Fraction(1, 10**15)
        data.append(f"{float((lo+hi)/2):.9f}")
    return data


def field_checks(bound, primes):
    factors, classes = smallest_prime_factors(bound), class_numbers(bound)
    phases, divtails = Counter(), Counter()
    fields = 0
    for t in range(3, bound + 1):
        D = -t
        local = prime_discriminants(D, factors)
        if local is None:
            continue
        fields += 1
        S = half_excess(D, local)
        units = 3 if D == -3 else 2 if D == -4 else 1
        chi2 = 0 if D % 2 == 0 else 1 if D % 8 == 1 else -1
        c = 2 - chi2
        h = classes[D]
        assert h and units * S == c * h, (D, S, c, h)
        for p in primes:
            shift = int(c % p == 0)
            for k in range(1, 5):
                phase = character_numerator(units * S, p, k + shift)
                assert phase == character_numerator(h, p, k)
                phases[p, k] += phase
                divtails[p, k] += int(h % p**k == 0)
    for p in primes:
        previous = fields
        data = []
        for k in range(1, 5):
            assert p * divtails[p, k] - previous == phases[p, k]
            previous = divtails[p, k]
            data.append(Fraction(phases[p, k], (p - 1) * fields))
        print("p =", p, "normalized primitive averages =", [str(value) for value in data])
        print("model for the same moduli =", model_averages(p))
    print("all", fields, "fundamental discriminants through", bound, "passed the independent form counts")


def partitions(total, largest=None):
    if total == 0:
        yield ()
        return
    for head in range(min(total, total if largest is None else largest), 0, -1):
        for tail in partitions(total - head, head):
            yield (head,) + tail


def partition_checks(bound):
    checked = 0
    for n in range(bound + 1):
        types = list(partitions(n))
        checked += len(types)
        for J in range(n // 2 + 1):
            buckets = defaultdict(list)
            for shape in types:
                readings = tuple(sum(min(a, j) for a in shape) for j in range(1, J + 1))
                buckets[readings].append(shape)
            for readings, shapes in buckets.items():
                if J == 0:
                    unique = n < 2
                else:
                    width = readings[-1] - (readings[-2] if J > 1 else 0)
                    unique = n - readings[-1] <= 1 or width <= 1
                assert unique == (len(shapes) == 1)
            assert (len(buckets) == len(types)) == (J == n // 2)
    print("sharp target-specific and uniform depths passed for", checked, "partitions through weight", bound)


if __name__ == "__main__":
    field_checks(40000, (3, 5, 7, 11))
    partition_checks(22)
