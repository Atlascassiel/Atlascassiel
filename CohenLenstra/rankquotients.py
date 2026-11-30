"""Exact imaginary-field denominators and quotient counts for finite abelian groups."""

from itertools import combinations_with_replacement
from math import isqrt, prod

from rankfourier import marked


def fundamental_count(bound):
    """Count negative fundamental discriminants with absolute value at most bound."""
    limit = isqrt(bound)
    mu = [1] * (limit + 1)
    composite = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if not composite[p]:
            for i in range(p, limit + 1, p):
                mu[i] = -mu[i]
                composite[i] = 1
            for i in range(p*p, limit + 1, p*p):
                mu[i] = 0

    def odd_squarefree(n, residue):
        return sum(mu[d] * ((n // (d*d) + 4 - residue) // 4)
                   for d in range(1, isqrt(n) + 1, 2))

    return (odd_squarefree(bound, 3) + odd_squarefree(bound // 4, 1)
            + odd_squarefree(bound // 8, 1) + odd_squarefree(bound // 8, 3))


def surjections(p, source, target):
    def torsion(j):
        return p**sum(min(e, j) for e in source)
    return prod(max(0, torsion(j) - p**i*torsion(j-1)) for i, j in enumerate(target))


def subgroup_count(p, source, target):
    """Birkhoff's formula for subgroups of the indicated type."""
    count = 1
    for j in range(1, max(target) + 1):
        a = sum(e >= j for e in source)
        b = sum(e >= j for e in target)
        following = sum(e > j for e in target)
        if b > a:
            return 0
        choose = marked(p, b-following, a-following) // marked(p, b-following, b-following)
        count *= p**(following*(a-b)) * choose
    return count


def quotient_moments(p, shapes, minimum_rank):
    exponent = max(max(s) for s in shapes)
    counts = {}
    for r in range(minimum_rank, max(map(len, shapes)) + 1):
        for increasing in combinations_with_replacement(range(1, exponent+1), r):
            target = increasing[::-1]
            aut = surjections(p, target, target)
            total = 0
            for shape, num_fields in shapes.items():
                maps = surjections(p, shape, target)
                assert maps == aut*subgroup_count(p, shape, target)
                total += num_fields*maps
            if total:
                counts[target] = total
    return counts
