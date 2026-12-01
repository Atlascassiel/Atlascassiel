"""Check the fixed-order Hall identity and source ranks after marking a quotient."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
from runpy import run_path

from rankquotients import surjections


previous = run_path(str(Path(__file__).with_name("check-proper-quotients.py")))
partitions = previous["partitions"]
hall_mass = previous["hall_mass"]


def rank_law(p, rank, kernel_order):
    """Probability of each excess source rank, for a marked target of this rank."""
    q = Fraction(1, p)
    weights = [Fraction(1)]
    for j in range(kernel_order):
        new = [Fraction(0)] * (len(weights) + 1)
        for s, w in enumerate(weights):
            jump = q**(rank+j+s)
            new[s] += w*(1-jump)
            new[s+1] += w*jump
        weights = new
    return weights


def closed_rank_law(p, r, h, s):
    q = Fraction(1, p)
    gaussian = prod((1-q**(h-i))/(1-q**(s-i)) for i in range(s))
    return gaussian * q**(s*(r+s-1)) * prod(1-q**(r+j) for j in range(s, h))


@cache
def generating_fraction(p, rank, n):
    return prod(1 - Fraction(p**i, p**n) for i in range(rank))


def check_partitions(p, k):
    shapes = partitions(k, k)
    aut = {g: surjections(p, g, g) for g in shapes}
    identities = ranks = points = 0
    for b in range(k+1):
        h = k-b
        for target in partitions(b, b):
            r = len(target)
            by_rank = Counter()
            for group in shapes:
                by_rank[len(group)] += Fraction(surjections(p, group, target), aut[group])
            mass = hall_mass(p, h)
            assert sum(by_rank.values()) == mass
            law = rank_law(p, r, h)
            for s, expected in enumerate(law):
                assert by_rank[r+s] == mass*expected
                assert expected == closed_rank_law(p, r, h, s)
                ranks += 1
            assert sum(law) == 1 and all(v == 0 for t, v in by_rank.items() if t < r)
            # Both sides are polynomials of degree at most k in z=p^(-n).
            for n in range(k+1):
                lhs = sum(w*generating_fraction(p, t, n) for t, w in by_rank.items())
                z = Fraction(1, p**n)
                rhs = generating_fraction(p, r, n)*mass*prod(1-z/p**j for j in range(h))
                assert lhs == rhs
                points += 1
            identities += 1
    return identities, ranks, points


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total+1):
        for rest in compositions(total-first, length-1):
            yield (first,) + rest


@cache
def lattices(p, dimension, power):
    """Upper triangular column Hermite forms of every sublattice at this index."""
    matrices = []
    positions = tuple(combinations(range(dimension), 2))
    for exponents in compositions(power, dimension):
        diagonal = tuple(p**e for e in exponents)
        for entries in product(*(range(diagonal[i]) for i, _ in positions)):
            matrix = [[0]*dimension for _ in diagonal]
            for i, d in enumerate(diagonal):
                matrix[i][i] = d
            for (i, j), v in zip(positions, entries):
                matrix[i][j] = v
            matrices.append(tuple(map(tuple, matrix)))
    return matrices


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**i * a * determinant([row[:i]+row[i+1:] for row in matrix[1:]])
               for i, a in enumerate(matrix[0]))


@cache
def quotient_type(p, matrix):
    """Smith exponents from gcds of minors, also for non-Hermite products."""
    dimension = len(matrix)
    previous_minor = 1
    exponents = []
    for d in range(1, dimension+1):
        subsets = tuple(combinations(range(dimension), d))
        minors = (determinant([[matrix[i][j] for j in cols] for i in rows])
                  for rows in subsets for cols in subsets)
        common = abs(gcd(*minors))
        value, remainder = divmod(common, previous_minor)
        assert remainder == 0 and value > 0
        exponent = 0
        while value % p == 0:
            value //= p
            exponent += 1
        assert value == 1
        if exponent:
            exponents.append(exponent)
        previous_minor = common
    return tuple(reversed(exponents))


def multiply(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def check_lattice_flags(p, dimension, k):
    population = Counter(quotient_type(p, a) for a in lattices(p, dimension, k))
    for group, count in population.items():
        predicted = Fraction(p**(k*dimension), surjections(p, group, group))
        assert count == predicted*generating_fraction(p, len(group), dimension)
    flag_count = 0
    for b in range(k+1):
        pairs = Counter()
        for m in lattices(p, dimension, b):
            target = quotient_type(p, m)
            for relative in lattices(p, dimension, k-b):
                group = quotient_type(p, multiply(m, relative))
                pairs[group, target] += 1
                flag_count += 1
        for group, count in population.items():
            for target in partitions(b, b):
                assert pairs[group, target]*surjections(p, target, target) == (
                    count*surjections(p, group, target))
    marked_cyclic = sum((p**(j*dimension)-p**((j-1)*dimension)) *
                        len(lattices(p, dimension, k-j)) for j in range(1, k+1))
    assert (p**k-1)*sum(population.values()) == marked_cyclic
    return flag_count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=10)
    parser.add_argument("--direct", action="store_true", help="enumerate actual integer lattice flags")
    args = parser.parse_args()
    for p in (2, 3, 5, 7):
        checks = [check_partitions(p, k) for k in range(args.max_order+1)]
        total = tuple(map(sum, zip(*checks)))
        print(f"p={p}: {total[0]} Hall masses, {total[1]} rank weights, {total[2]} polynomial values")
    if args.direct:
        for p in (2, 3):
            count = sum(check_lattice_flags(p, n, k) for n in (1, 2, 3) for k in range(4))
            print(f"p={p}: {count} lattice flags checked by Hermite forms and integer minors")
    cubic_counts = (90918, 10811, 14)
    cubic_fields = tuple(v*(3**r-1)//2 for r, v in enumerate(cubic_counts, 1))
    assert cubic_fields == (90918, 43244, 182) and sum(cubic_fields) == 134344
    print("Order 27, C3-marked source ranks:", cubic_fields, "model:", rank_law(3, 1, 2))
