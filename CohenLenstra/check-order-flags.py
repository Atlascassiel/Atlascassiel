"""Recover fixed-order group counts from flags of subgroup orders alone."""

import argparse
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, prod
from pathlib import Path
from runpy import run_path

from rankquotients import fundamental_count, subgroup_count, surjections


quotient_checks = run_path(str(Path(__file__).with_name("check-proper-quotients.py")))
partitions = quotient_checks["partitions"]
hall_mass = quotient_checks["hall_mass"]


@cache
def flags(p, group, steps):
    """Successive subgroup indices have p-exponents steps, in the given order."""
    assert sum(group) == sum(steps)
    if len(steps) < 2:
        return 1
    remaining = sum(steps[1:])
    return sum(subgroup_count(p, group, h) * flags(p, h, steps[1:])
               for h in partitions(remaining, remaining))


@cache
def remove_cyclic_factor(p, group, target):
    """An integer combination of homomorphism counts to subgroups of target."""
    size = sum(target)
    hom = p ** sum(min(i, j) for i in group for j in target)
    for level in range(size):
        for smaller in partitions(level, level):
            multiplicity = subgroup_count(p, target, smaller) if smaller else 1
            if multiplicity:
                hom -= multiplicity * p**(size-level) * remove_cyclic_factor(p, group, smaller)
    return hom


def determinant(rows):
    """Bareiss elimination over the integers, with exact division checks."""
    a = [r.copy() for r in rows]
    previous = sign = 1
    for j in range(len(a) - 1):
        i = next(i for i in range(j, len(a)) if a[i][j] != 0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, len(a)):
            for col in range(j + 1, len(a)):
                value = a[i][col] * pivot - a[i][j] * a[j][col]
                a[i][col], remainder = divmod(value, previous)
                assert remainder == 0
        previous = pivot
    return sign * a[-1][-1]


def smith_valuations(rows, p, max_exp):
    """Unit pivot elimination over Z/p^(max_exp+1), independent of the formula."""
    modulus = p ** (max_exp + 1)
    active = [[x % modulus for x in row] for row in rows]
    answer = []
    removed = 0
    while active:
        pivot = next(((i, j) for i, row in enumerate(active)
                      for j, x in enumerate(row) if x % p), None)
        if pivot is None:
            assert modulus > p, "Smith exponent exceeded test precision"
            modulus //= p
            removed += 1
            active = [[x // p for x in row] for row in active]
            continue
        i, j = pivot
        top = active.pop(i)
        inverse = pow(top[j], -1, modulus)
        reduced = []
        for row in active:
            factor = row[j] * inverse % modulus
            reduced.append([(x - factor * y) % modulus
                            for col, (x, y) in enumerate(zip(row, top)) if col != j])
        active = reduced
        answer.append(removed)
    return answer


def enumerate_flags(p, shape, steps):
    """Independent small check in the actual subgroup lattice of a product of cycles."""
    moduli = tuple(p**e for e in shape)
    elements = list(product(*(range(n) for n in moduli)))
    lookup = {v: i for i, v in enumerate(elements)}
    add = [[lookup[tuple((x+y) % n for x, y, n in zip(a, b, moduli))]
            for b in elements] for a in elements]
    whole = frozenset(range(len(elements)))
    trivial = frozenset([0])
    known = {trivial}
    pending = [trivial]
    while pending:
        h = pending.pop()
        seen = set(h)
        for x in range(1, len(elements)):
            if x in seen:
                continue
            coset = {add[x][y] for y in h}
            seen.update(coset)
            # Successive cosets H, x+H, 2x+H, ... stop on their first return.
            enlarged = h.union(coset)
            multiple = add[x][x]
            while multiple not in enlarged:
                enlarged = enlarged.union(add[multiple][y] for y in h)
                multiple = add[multiple][x]
            generated = frozenset(enlarged)
            if generated not in known:
                known.add(generated)
                pending.append(generated)
    by_size = {}
    for h in known:
        by_size.setdefault(len(h), []).append(h)
    @cache
    def paths(h, tail):
        if len(tail) < 2:
            return 1
        return sum(paths(b, tail[1:]) for b in by_size[len(h) // p**tail[0]] if b <= h)
    return [paths(whole, s) for s in steps]


def check(maximum, fields, direct):
    smith_count = model_count = subgroup_columns = recovered = 0
    quotient_determinants = quotient_means = completions = triangular_entries = 0
    observed = quotient_checks["field_slices"](fields) if fields else {}
    order27 = partitions(3, 3)
    law27 = [1 / (hall_mass(3, 3) * surjections(3, g, g)) for g in order27]
    assert law27 == [Fraction(n, 729) for n in (624, 104, 1)]
    cubics = [(3**len(g)-1)//2 for g in order27]
    assert sum(w*m for w, m in zip(law27, cubics)) == Fraction(13, 9)
    assert sum(w*comb(m, 2) for w, m in zip(law27, cubics)) == Fraction(26, 27)
    assert [fundamental_count(x) for x in (10**5, 10**6, 5*10**6, 10**7)] == [
        30392, 303968, 1519802, 3039632]
    for p in (2, 3, 5, 7):
        for k in range(1, maximum + 1):
            shapes = partitions(k, k)
            matrix = [[flags(p, group, steps) for group in shapes] for steps in shapes]
            targets = [g[1:] for g in shapes]
            quotients = [[subgroup_count(p, g, b) if b else 1 for g in shapes] for b in targets]
            assert abs(determinant(quotients)) == p ** sum(map(sum, targets))
            assert len(set(targets)) == len(shapes)
            assert max(max(b, default=0) for b in targets) == k // 2
            quotient_determinants += 1
            exponents = sorted(sum(comb(a, 2) for a in shape) for shape in shapes)
            assert abs(determinant(matrix)) == p ** sum(exponents)
            assert smith_valuations(matrix, p, comb(k, 2)) == exponents
            smith_count += 1
            weights = [Fraction(1, surjections(p, g, g)) for g in shapes]
            for b, row in zip(targets, quotients):
                assert sum(w*x for w, x in zip(weights, row)) == (
                    hall_mass(p, k-sum(b)) / surjections(p, b, b))
                quotient_means += 1
                for g in shapes:
                    adjusted = remove_cyclic_factor(p, g, b)
                    if g[0] >= max(b, default=0):
                        assert adjusted == p**sum(b) * surjections(p, g[1:], b)
                        triangular_entries += 1
                    if g[0] >= k-sum(b):
                        diagonal = p**sum(b) * surjections(p, b, b) if g[1:] == b else 0
                        assert adjusted == diagonal
            for g in shapes:
                t = k // 2
                half = sum(min(i, t) for i in g)
                for j in range(t, k+2):
                    assert sum(min(i, j) for i in g) == min(k, half + j-t)
                    completions += 1
            if k >= 2:
                t = k // 2 - 1
                left = tuple(x for x in (k-t, t) if x)
                right = (k-t-1, t+1)
                cap = lambda group: tuple(min(x, t) for x in group if min(x, t))
                assert left != right and cap(left) == cap(right)
            for steps, row in zip(shapes, matrix):
                assert sum(w * n for w, n in zip(weights, row)) == prod(hall_mass(p, a) for a in steps)
                assert row == [flags(p, g, steps[::-1]) for g in shapes]
                model_count += 1
            if direct and p in (2, 3) and k <= 4:
                for j, group in enumerate(shapes):
                    assert enumerate_flags(p, group, shapes) == [row[j] for row in matrix]
                    subgroup_columns += 1
            if p == 3 and k in observed:
                histogram = [observed[k][g] for g in shapes]
                totals = [sum(a*b for a, b in zip(row, histogram)) for row in matrix]
                assert quotient_checks["recover"](matrix, totals) == histogram
                quotient_totals = [sum(a*b for a, b in zip(row, histogram)) for row in quotients]
                assert quotient_checks["recover"](quotients, quotient_totals) == histogram
                if k == 3:
                    assert totals == [828, 972, 1116]
                    assert (totals[2]-2*totals[1]+totals[0]) == p**3 * histogram[-1]
                    assert quotient_totals == [828, 972, 48]
                    print(f"order 27 flags {totals}, quotient totals {quotient_totals}, recovered {histogram}")
                recovered += 1
    print(f"PASS Smith forms={smith_count} flag masses={model_count} "
          f"direct subgroup columns={subgroup_columns} field slices={recovered}")
    print(f"PASS minimal quotients: determinants={quotient_determinants} "
          f"conditional means={quotient_means} higher torsion layers={completions} "
          f"cyclic factor identities={triangular_entries}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-order", default=9, type=int, help="maximum k in order p^k")
    parser.add_argument("--field-rows", type=Path, help="certified D|h|3-exponent rows through 100000")
    parser.add_argument("--direct", action="store_true", help="also enumerate actual small subgroups")
    args = parser.parse_args()
    check(args.max_order, args.field_rows, args.direct)
