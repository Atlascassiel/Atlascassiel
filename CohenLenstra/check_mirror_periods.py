"""Check the signed real-quadratic digit sum against definite forms (Python 3)."""

from collections import Counter
from math import gcd, isqrt


def squarefree_table(limit):
    good = bytearray([1]) * (limit + 1)
    good[0] = 0
    for p in range(2, isqrt(limit) + 1):
        square = p * p
        good[square::square] = bytes(limit // square)
    return good


def fundamental(D, squarefree):
    if D % 4 == 1:
        return squarefree[-D]
    return D % 4 == 0 and (D // 4) % 4 in (2, 3) and squarefree[-D // 4]


def definite_class_number(D):
    count = 0
    for a in range(1, isqrt(-D // 3) + 1):
        for b in range(D % 2, a + 1, 2):
            c, remainder = divmod(b * b - D, 4 * a)
            if remainder == 0 and a <= c and gcd(gcd(a, b), c) == 1:
                count += 1 if b == 0 or b == a or a == c else 2
    return count


def chi_three(value):
    return (0, 1, -1)[value % 3]


def divisor_table(limit):
    result = [[] for _ in range(limit + 1)]
    for a in range(1, limit + 1):
        for n in range(a, limit + 1, a):
            result[n].append(a)
    return result


def mirror_sum(delta, divisors, cap=None):
    root = isqrt(delta)
    total = 0
    centered = 0
    for b in range(1 if delta % 2 else 2, root + 1, 2):
        product = (delta - b * b) // 4
        for a in divisors[product]:
            if cap is not None and a > cap:
                break
            m = product // a
            if abs(a - m) >= b or gcd(gcd(a, b), m) != 1:
                continue
            sign = chi_three(a if a % 3 else -m)
            assert sign
            digit = (b + root) // (2 * a)
            total += sign * digit
            if 4 * a * a < delta:
                centered += sign * (digit - 1)
            else:
                assert digit == 1
    if cap is None:
        assert centered == total, delta
    return total


SMALL_ROOTS = ((1, 1), (9, 3), (9, 15), (27, 9), (27, 27), (27, 45))


def six_digits(s):
    return sum((s - r) // (2 * a) + (s + r) // (2 * a) for a, r in SMALL_ROOTS)


def enumerate_small_roots(delta, cap):
    s = isqrt(delta)
    roots = []
    value = 0
    for a in range(1, cap + 1):
        for b in range(s - 2 * a + 1, s + 1):
            m, rem = divmod(delta - b * b, 4 * a)
            if rem or m <= 0 or abs(a - m) >= b or gcd(gcd(a, b), m) != 1:
                continue
            roots.append((a, b % (2 * a)))
            value += chi_three(a if a % 3 else -m) * ((b + s) // (2 * a))
    return sorted(roots), value


def verify_class_numbers(limit):
    squarefree = squarefree_table(limit)
    divisors = divisor_table(27 * limit // 4)
    group = Counter()
    for n in range(5, limit + 1):
        D = -n
        if not fundamental(D, squarefree):
            continue
        h = definite_class_number(D)
        first = mirror_sum(3 * n, divisors)
        second = mirror_sum(27 * n, divisors)
        assert first == 2 * h and second == (4 - chi_three(D)) * first, (D, h, first, second)
        group[chi_three(D)] += 1
    print("All three local cases through", limit, "by sign", sorted(group.items()))


def verify_cutoff(limit):
    # n = -D is odd squarefree. Two and all other primes through 27 except
    # three are inert in the positive mirror. Three splits in the base.
    squarefree = squarefree_table(limit)
    primes = (5, 7, 11, 13, 17, 19, 23)
    signs = Counter()
    examples = []
    predicted_nine = []
    for n in range(23, limit + 1, 24):
        if not squarefree[n] or any(pow(3 * n, (p - 1) // 2, p) != p - 1 for p in primes):
            continue
        s = isqrt(27 * n)
        if s < 54:
            continue
        roots, small = enumerate_small_roots(27 * n, 27)
        assert tuple(roots) == SMALL_ROOTS and small == six_digits(s), (n, roots, small)
        signs[small % 3] += 1
        if small % 3 and len(examples) < 3:
            h = definite_class_number(-n)
            examples.append((-n, h, small, 6 * h))
        if small % 81 in (27, 54):
            h = definite_class_number(-n)
            predicted_nine.append((-n, h, small % 81))
    for k in range(1, 7):
        mod = 3 ** k
        period = 54 * 3 ** max(0, k - 2)
        counts = Counter(six_digits(s) % mod for s in range(54, 54 + period))
        assert len(counts) == mod and set(counts.values()) == {period // mod}
    assert all(six_digits(s + 54) == six_digits(s) + 72 for s in range(54, 162))
    print("Small-sum residues modulo three in the prescribed cell", sorted(signs.items()))
    print("D, full class number, six-digit sum, full sum", examples)
    false = [row for row in predicted_nine if row[1] % 3]
    assert false
    print("Short order-nine positives, actually prime-to-three, first examples",
          len(predicted_nine), len(false), false[:4])


if __name__ == "__main__":
    verify_class_numbers(12000)
    verify_cutoff(2_000_000)
    print("PASS real periods, exact class numbers, primitive small roots and residue periods")
