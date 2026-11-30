"""Check the rank-transition probabilities and their mass for each finite group."""

from fractions import Fraction
from functools import cache
from math import prod


@cache
def eta(prime, rank):
    return prod((1 - Fraction(1, prime**i) for i in range(1, rank + 1)), start=Fraction(1))


def nullity_law(prime, rank, nullity):
    return eta(prime, rank)**2 / (
        prime**(nullity**2) * eta(prime, nullity)**2 * eta(prime, rank - nullity)
    )


def count_matrices_by_nullity(prime, rank):
    # Append a row. A span of dimension j contains exactly p^j possible rows.
    counts = [1] + [0] * rank
    for _ in range(rank):
        after = [0] * (rank + 1)
        for dimension, count in enumerate(counts):
            after[dimension] += count * prime**dimension
            if dimension < rank:
                after[dimension + 1] += count * (prime**rank - prime**dimension)
        counts = after
    return counts[::-1]


def partitions(total, maximum):
    if total == 0:
        yield ()
        return
    for first in range(min(total, maximum), 0, -1):
        for rest in partitions(total - first, first):
            yield (first, *rest)


def check_group(prime, rows):
    length = max(rows, default=0)
    ranks = [sum(exponent > j for exponent in rows) for j in range(length + 1)]
    first = ranks[0]
    path_mass = 1 / (prime**(first**2) * eta(prime, first)**2)
    for current, following in zip(ranks, ranks[1:]):
        path_mass *= nullity_law(prime, current, following)

    def torsion_size(j):
        return prime**sum(min(j, exponent) for exponent in rows)

    # Append successive cyclic coordinates of a surjective endomorphism.
    automorphisms = prod(
        torsion_size(e) - prime**i * torsion_size(e - 1) for i, e in enumerate(rows)
    )
    assert path_mass == Fraction(1, automorphisms), (prime, rows, path_mass, automorphisms)


def main():
    for prime in (3, 5, 7, 11):
        for rank in range(13):
            counts = count_matrices_by_nullity(prime, rank)
            total = prime**(rank**2)
            assert sum(counts) == total
            assert all(
                Fraction(count, total) == nullity_law(prime, rank, nullity)
                for nullity, count in enumerate(counts)
            )
        checked = 0
        for weight in range(15):
            for rows in partitions(weight, weight):
                check_group(prime, rows)
                checked += 1
        print(f"p={prime}: all 13 matrix sizes and {checked} abelian group types passed")
    assert count_matrices_by_nullity(3, 2) == [48, 32, 1]
    print("p=3, rank=2: nullity counts [48, 32, 1] out of 81")


if __name__ == "__main__":
    main()
