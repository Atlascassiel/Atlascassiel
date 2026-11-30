"""Exhaust the borders of small square matrices and compare their quotient counts."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    if len(rows) == 2:
        return rows[0][0] * rows[1][1] - rows[0][1] * rows[1][0]
    a, b, c = rows
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def quotient_type(matrix, p, k):
    """Return exponents of Smith factors in the cokernel over Z/p^k."""
    rows = len(matrix)
    if not rows:
        return ()
    columns = len(matrix[0])
    answer, previous = [], 0
    for size in range(1, rows + 1):
        divisor = 0
        for rr in combinations(range(rows), size):
            for cc in combinations(range(columns), size):
                divisor = gcd(divisor, determinant([[matrix[i][j] for j in cc] for i in rr]))
        if divisor == 0:
            answer.extend([k] * (rows - size + 1))
            break
        val = 0
        while divisor % p == 0:
            divisor //= p
            val += 1
        answer.append(min(k, val - previous))
        previous = val
    return tuple(sorted((a for a in answer if a), reverse=True))


@lru_cache(maxsize=None)
def surjections(source, target, p):
    """Count surjections using the nested spaces of rows modulo p."""
    total = Fraction(p ** sum(min(a, b) for a in source for b in target))
    for j, b in enumerate(target):
        available = sum(a >= b for a in source)
        if j >= available:
            return 0
        total *= 1 - Fraction(1, p ** (available - j))
    assert total.denominator == 1
    return int(total)


@lru_cache(maxsize=None)
def cyclic_quotients(target, p, k):
    result = Counter()
    for element in product(*(range(p**a) for a in target)):
        matrix = [[p**a if i == j else 0 for j in range(len(target))] + [element[i]]
                  for i, a in enumerate(target)]
        result[quotient_type(matrix, p, k)] += 1
    return result


def exhaustive(p, k, source):
    r, modulus = len(source), p**k
    result = Counter()
    for border in product(range(modulus), repeat=2 * r + 1):
        matrix = [[p**a if i == j else 0 for j in range(r)] + [border[r + i]]
                  for i, a in enumerate(source)]
        matrix.append(list(border[:r]) + [border[-1]])
        result[quotient_type(matrix, p, k)] += 1
    total = sum(result.values())
    up = sum(n for group, n in result.items() if len(group) > r)
    down = sum(n for group, n in result.items() if len(group) < r)
    assert Fraction(up, total) == Fraction(1, p ** (2 * r + 1))
    assert Fraction(down, total) == (1 - Fraction(1, p**r))**2
    for target in ((), (1,), (1, 1), (1, 1, 1), (k,), (k, 1), (k, k)):
        lhs = Fraction(sum(n * surjections(group, target, p) for group, n in result.items()), total)
        rhs = Fraction(sum(n * surjections(source, group, p)
                           for group, n in cyclic_quotients(target, p, k).items()), p**sum(target))
        assert lhs == rhs, (source, target, lhs, rhs)
    print(f"p={p} k={k} base={source} borders={total} types={len(result)} "
          f"up={Fraction(up,total)} down={Fraction(down,total)}")
    return total


def rank_intervals(depth):
    p, weights = 3, [Fraction(1)]
    for j in range(1, depth + 1):
        weights.append(weights[-1] * Fraction(p, (p**j-1)**2))
    cutoff = p**(depth+1)
    lower = (cutoff-2) / sum(a*(cutoff-p**j) for j, a in enumerate(weights))
    upper = 1 / sum(weights)
    assert lower <= upper
    print(f"balanced boundaries={depth} lower={lower} upper={upper} width={float(upper-lower):.9g}")


def secondary_factor_interval(prime):
    scale = 10**9
    low, high = 0, scale
    while high - low > 1:
        mid = (low + high) // 2
        if prime * mid**3 <= scale**3:
            low = mid
        else:
            high = mid
    def factor(x):
        return (1 + x)**2 / (1 + x*x)
    return tuple(factor(Fraction(t, scale)) for t in (low, high))


if __name__ == "__main__":
    total = sum(exhaustive(p, k, source)
                for p, k, source in [(3, 1, ()), (3, 1, (1,)),
                                     (3, 2, (2,)), (3, 2, (1, 1)), (3, 2, (2, 1)),
                                     (5, 1, (1, 1))])
    for depth in range(1, 5):
        rank_intervals(depth)
    for ell, q, greater in [(7, 5, True), (19, 37, False)]:
        a, b = secondary_factor_interval(ell), secondary_factor_interval(q)
        lower, upper = a[0]*b[0]/3, a[1]*b[1]/3
        assert (lower > 1 if greater else upper < 1)
        print(f"certified secondary multiplier at {(ell,q)}: {float(lower):.10f} to {float(upper):.10f}")
    print(f"All {total} borders passed the rank and quotient-count checks.")
