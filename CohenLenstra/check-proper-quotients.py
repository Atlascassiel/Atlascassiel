"""Exact ranks of the conditional quotient tests, Hall masses, and field counts."""

import argparse
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import gcd, prod
from pathlib import Path

from rankquotients import subgroup_count, surjections


@cache
def partitions(n, largest):
    if not n:
        return ((),)
    return tuple(
        (first,) + rest
        for first in range(min(n, largest), 0, -1)
        for rest in partitions(n - first, first)
    )


def extend_basis(basis, values):
    """Fraction-free elimination. Each row has a positive first coefficient."""
    row = list(values)
    for j, pivot in sorted(basis.items()):
        if row[j]:
            leading, factor = pivot[j], row[j]
            row = [leading * x - factor * y for x, y in zip(row, pivot)]
            divisor = gcd(*row)
            if divisor:
                row = [x // divisor for x in row]
    position = next((i for i, v in enumerate(row) if v), None)
    if position is None:
        return False
    divisor = gcd(*row) * (1 if row[position] > 0 else -1)
    basis[position] = [x // divisor for x in row]
    return True


def field_slices(path):
    out = defaultdict(Counter)
    discriminants = set()
    for line in path.read_text(encoding="utf8").splitlines():
        if "|" not in line:
            continue
        d, h, exponents = line.split("|")
        d, h = int(d), int(h)
        shape = tuple(literal_eval(exponents))
        assert -100000 <= d < 0 and d not in discriminants
        discriminants.add(d)
        assert all(e > 0 for e in shape) and tuple(sorted(shape, reverse=True)) == shape
        assert h % 3**sum(shape) == 0 and h % 3**(1 + sum(shape)) != 0
        out[sum(shape)][shape] += 1
    assert len(discriminants) == 30392
    return out


def recover(data, rhs):
    a = [[Fraction(x) for x in row] + [Fraction(y)] for row, y in zip(data, rhs)]
    for j in range(len(a)):
        i = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[i] = a[i], a[j]
        denom = a[j][j]
        a[j] = [x / denom for x in a[j]]
        for i in range(len(a)):
            if i != j and a[i][j]:
                factor = a[i][j]
                a[i] = [x - factor * y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def hall_mass(p, k):
    return 1 / prod((p - Fraction(1, p**i) for i in range(k)), start=Fraction(1))


def check(maximum, fields):
    ranks = identities = reconstructions = exchanges = 0
    for p in (2, 3, 5, 7):
        observed = field_slices(fields) if fields and p == 3 else {}
        for k in range(1, maximum + 1):
            types = partitions(k, k)
            weights = [Fraction(1, surjections(p, a, a)) for a in types]
            assert sum(weights) == hall_mass(p, k)
            basis, independent, totals = {}, [], []
            sample = [observed.get(k, {}).get(a, 0) for a in types]
            for b in range(k):
                expected = hall_mass(p, k - b) / hall_mass(p, k)
                for target in partitions(b, b):
                    row = [surjections(p, a, target) for a in types]
                    aut = surjections(p, target, target)
                    assert row == [aut * subgroup_count(p, a, target) if target else 1 for a in types]
                    assert sum(n * w for n, w in zip(row, weights)) == expected * sum(weights)
                    if extend_basis(basis, row):
                        independent.append(row)
                        totals.append(sum(x * y for x, y in zip(row, sample)))
                    identities += 1
                assert len(basis) == sum(a[0] >= k - b for a in types)
                ranks += 1
            if sum(sample) and k <= 7:
                assert recover(independent, totals) == sample
                reconstructions += 1
                if p == 3 and k in (2, 3, 4):
                    print(f"p={p} k={k} size={sum(sample)} recovered={list(zip(types, sample))}")
                if k >= 2:
                    def marked(target):
                        return sum(n * surjections(p, group, target) for group, n in zip(types, sample))

                    first = Fraction(marked((1,)), p-1)
                    reverse = sum(Fraction(marked(b), surjections(p, b, b)) for b in partitions(k-1, k-1))
                    assert first == reverse
                    exchanges += 1
                    if k == 3:
                        errors = [marked(b) - sum(observed[k-sum(b)].values()) for b in ((1,), (2,), (1,1))]
                        assert errors == [-827, -2203, -5443] and first == 972
                        print(f"Order-27 balances, marks minus adjacent ordinary counts={errors}; subgroups={first}")
            if k == 3:
                # Same mass and C_p measurement; distinct laws on groups of order p^3.
                for target in ((), (1,)):
                    assert (p + 1) * surjections(p, (2, 1), target) == (
                        p * surjections(p, (3,), target) + surjections(p, (1, 1, 1), target))
    print(f"PASS exact ranks={ranks} conditional moments={identities} field slices reconstructed={reconstructions}")
    if fields:
        print(f"PASS subgroup and quotient exchanges on {exchanges} nonempty measured order slices")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-order", type=int, default=10, help="largest exponent k in group order p^k")
    parser.add_argument("--field-rows", type=Path, help="PARI rows D|h|3-primary exponents through 100000")
    args = parser.parse_args()
    check(args.max_order, args.field_rows)
