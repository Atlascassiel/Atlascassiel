"""Enumerate the 54 permutations, the four-field law and the error exponents."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def cycles(permutation):
    unseen = set(permutation)
    lengths = []
    while unseen:
        start = next(iter(unseen))
        point = start
        size = 0
        while point in unseen:
            unseen.remove(point)
            size += 1
            point = permutation[point]
        assert point == start
        lengths.append(size)
    return tuple(sorted(lengths))


def permutation(a, b, c, sign):
    # Translate after applying the optional reflection. The inverse of 2 mod 3 is 2.
    return {(x, y): ((sign * x + b) % 3, (y + c + a * sign * x + 2 * a * b) % 3)
            for x, y in product(range(3), repeat=2)}


def check_group():
    permutations = [permutation(a, b, c, sign) for a, b, c in product(range(3), repeat=3)
                    for sign in [-1, 1]]
    keys = {tuple(g.values()) for g in permutations}
    assert len(keys) == 54
    for g in permutations:
        for h in permutations:
            assert tuple(g[v] for v in h.values()) in keys
    expected = {(1,) * 9: 1, (1, 1, 1, 3, 3): 6, (3, 3, 3): 20,
                (1, 1, 1, 2, 2, 2): 9, (3, 6): 18}
    histogram = Counter(map(cycles, permutations))
    assert histogram == expected
    print("cycle types in the 54-element group:", dict(sorted(histogram.items())))


def check_four_fields():
    signs = [s for s in product([-1, 1], repeat=4) if prod(s) == 1]
    for i, j in combinations(range(4), 2):
        assert len({(s[i], s[j]) for s in signs}) == 4
    central = list(product(range(3), repeat=4))
    all_inert_and_zero = sum(s == (-1,) * 4 and not any(z) for s in signs for z in central)
    assert Fraction(all_inert_and_zero, len(signs) * len(central)) == Fraction(1, 648)
    print("all four quadratic signs inert and all sixteen cubic ideals cubes: 1/648")


if __name__ == "__main__":
    check_group()
    check_four_fields()
    gap = Fraction(2, 3) - 2 * Fraction(3194, 10000)
    loss = Fraction(1, 100)
    degree = 54**2
    assert gap == Fraction(209, 7500) and gap - loss == Fraction(67, 3750)
    assert 2 + degree**2 / loss == 850305602
    assert 2 - Fraction(11, 6) == Fraction(1, 6)
    print("relative mean-square power: 67/3750; absolute mean-square power: 1/6")
