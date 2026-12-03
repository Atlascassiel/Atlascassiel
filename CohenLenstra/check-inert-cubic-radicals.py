"""Exact checks for the inert-prime rank formula. Python standard library only."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod, sqrt


@cache
def gaussian(n, d, q):
    if d < 0 or d > n:
        return 0
    if d == 0:
        return 1
    return q**d * gaussian(n - 1, d, q) + gaussian(n - 1, d - 1, q)


def eta(n, q):
    return prod(1 - q**i for i in range(1, n + 1))


def nullity_probability(p, r, s):
    if s < 0 or s > r or (r - s) % 2:
        return 0
    q = Fraction(1, p)
    return q**comb(s, 2) * eta(r, q) / (eta(s, q) * eta((r - s) // 2, q * q))


def zero_score(p, s):
    if s % 2:
        return 0
    return prod(1 - p**i for i in range(1, s, 2))


def rank_score(p, a, s):
    if s < a:
        return 0
    return p**comb(a, 2) * gaussian(s, a, p) * zero_score(p, s - a)


def row_rank(matrix, p):
    rows = [row[:] for row in matrix]
    rank = 0
    for col in range(len(rows)):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col] % p), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][col] % p, -1, p)
        for i in range(rank + 1, len(rows)):
            scale = rows[i][col] * inv % p
            for j in range(col, len(rows)):
                rows[i][j] = (rows[i][j] - scale * rows[rank][j]) % p
        rank += 1
    return rank


def enumerate_forms(p, r):
    histogram = Counter()
    pairs = list(combinations(range(r), 2))
    for entries in product(range(p), repeat=len(pairs)):
        matrix = [[0] * r for _ in range(r)]
        for (i, j), v in zip(pairs, entries):
            matrix[i][j], matrix[j][i] = v, -v
        histogram[r - row_rank(matrix, p)] += 1
    total = sum(histogram.values())
    for s in range(r + 1):
        assert histogram[s] == total * nullity_probability(p, r, s)
    print(f"F_{p}, dimension {r}: {total} alternating forms, nullities {dict(sorted(histogram.items()))}")


def odd_product(k, q):
    return prod(1 - q ** (2 * i - 1) for i in range(1, k + 1))


def sharp_bias(p, j):
    q = Fraction(1, p)
    return odd_product(j + 1, q) * q ** (j * (j + 1)) / (p ** (2 * j + 2) - 1)


def check_transforms(p):
    q = Fraction(1, p)
    for r in range(17):
        probs = [nullity_probability(p, r, s) for s in range(r + 1)]
        assert sum(probs) == 1
        for a in range(r + 2):
            assert sum(h * rank_score(p, a, s) for s, h in enumerate(probs)) == int(r == a)
        for d in range(r + 2):
            mean = sum(h * gaussian(s, d, p) for s, h in enumerate(probs))
            assert mean == q**comb(d, 2) * gaussian(r, d, q)
        square = sum(h * zero_score(p, s)**2 for s, h in enumerate(probs))
        assert square == (0 if r % 2 else p ** (r // 2) * odd_product(r // 2, q))
        if p == 3:
            assert 2 * square - int(r == 0) <= 1 + Fraction(3, 8) * (p**r - 1)
        for j in range(5):
            error = sum(h * zero_score(p, s) for s, h in enumerate(probs) if s <= 2 * j) - int(r == 0)
            k = r // 2
            formula = 0
            if r % 2 == 0 and k > j:
                formula = (-1)**j * odd_product(k, q) * q ** (j * (j + 1)) * gaussian(k - 1, j, q * q)
            assert error == formula and abs(error) <= sharp_bias(p, j) * (p**r - 1)
            if r == 2 * j + 2:
                assert abs(error) == sharp_bias(p, j) * (p**r - 1)


if __name__ == "__main__":
    for p, r in [(3, 2), (3, 3), (3, 4), (3, 5), (5, 4), (7, 3)]:
        enumerate_forms(p, r)
    for p in [3, 5, 7, 11]:
        check_transforms(p)
    for b, expected_count, expected_probability in [
        (2, 4, Fraction(1, 3)), (3, 12, Fraction(13, 27)), (4, 40, Fraction(26, 81))
    ]:
        s = b % 2
        assert (3**b - 3**s) // 2 == expected_count
        assert nullity_probability(3, b, s) / 2 == expected_probability
    for j in range(1, 4):
        bound = sharp_bias(3, j)
        print(f"3-rank zero, keeping nullities through {2*j}: sharp coefficient {bound}, "
              f"limiting bias at most {100 * float(bound):.12g} percentage points")
    rank_counts = [188414187788, 139513153577, 6260628955, 23481723, 6627]
    n = sum(rank_counts)
    assert n == 334211458670
    variance = (rank_counts[0] + 4 * rank_counts[2] + Fraction(104, 9) * rank_counts[4]) / n**2
    print(f"Through 2^40 using the published quadratic ranks: exact prime variance {variance}, "
          f"RMS {100 * sqrt(variance):.10g} percentage points")
    print("All exact matrix, inversion, second-moment and truncation checks passed.")
