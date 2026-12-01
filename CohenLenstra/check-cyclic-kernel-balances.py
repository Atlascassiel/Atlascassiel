"""Check marked cyclic quotients, the reconstruction, and the bounded-degree obstruction."""

import argparse
import re
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

from rankquotients import surjections


here = Path(__file__).parent
group_checks = run_path(str(here / "check-proper-quotients.py"))
lattice_checks = run_path(str(here / "check-marked-quotient-ranks.py"))
partitions = group_checks["partitions"]


def phi_power(p, d):
    return (p-1)*p**(d-1) if d else 1


def shape_from_torsion(logs):
    """Recover the partition from successive logs of the killed-subgroup orders."""
    ranks = [b-a for a, b in zip(logs, logs[1:])]
    assert ranks == sorted(ranks, reverse=True) and all(r >= 0 for r in ranks)
    return tuple(sum(r >= i for r in ranks) for i in range(1, max(ranks, default=0)+1))


@cache
def kernel_counts(p, group, marked_length=None):
    """An optional marked generator must generate the character's whole image."""
    layers = range(1, max(group, default=0)+1)
    totals = Counter()
    index = group.index(marked_length) if marked_length else None
    for valuations in product(*(range(e+1) for e in group)):
        orders = [e-v for e, v in zip(group, valuations)]
        d = max(orders, default=0)
        if index is not None and orders[index] != d:
            continue
        multiplicity = prod(phi_power(p, a) for a in orders)
        logs = [0]
        for j in layers:
            image = max((max(0, min(e, j)-v) for e, v in zip(group, valuations)), default=0)
            logs.append(sum(min(e, j) for e in group)-image)
        kernel = shape_from_torsion(logs)
        assert sum(kernel)+d == sum(group)
        totals[d, kernel] += multiplicity
    if index is None:
        assert sum(totals.values()) == p**sum(group)
    return totals


def direct_counts(p, group):
    """Evaluate every character on every group element and count its kernel torsion."""
    moduli = tuple(p**e for e in group)
    modulus = max(moduli, default=1)
    elements = list(product(*(range(m) for m in moduli)))
    exponent = max(group, default=0)
    powers = {p**j: j for j in range(sum(group)+1)}
    totals = Counter()
    for character in elements:
        coefficients = tuple(x*(modulus//m) for x, m in zip(character, moduli))
        kernel = [v for v in elements if sum(x*y for x, y in zip(coefficients, v)) % modulus == 0]
        logs = [powers[sum(all(p**j*x % m == 0 for x, m in zip(v, moduli)) for v in kernel)]
                for j in range(exponent+1)]
        totals[powers[len(elements)//len(kernel)], shape_from_torsion(logs)] += 1
    return totals


def lifted_from_first_layer(p, group):
    """Use only index-p kernels and the height of the cyclic extension mark."""
    result = Counter()
    for length in set(group):
        above = sum(e > length for e in group)
        at_least = above+group.count(length)
        multiplicity = (p**at_least-p**above)//(p-1)
        parts = list(group)
        parts.remove(length)
        if length == 1:
            continue  # The mark in this kernel is zero modulo p.
        parts.append(length-1)
        kernel = tuple(sorted(parts, reverse=True))
        for (t, residual), count in kernel_counts(p, kernel, length-1).items():
            if t > 0:
                result[t+1, residual] += p*multiplicity*count
    return result


def check_types(maximum, field_rows):
    all_types = comparisons = direct_types = recovered = 0
    observations = []
    fields = group_checks["field_slices"](field_rows) if field_rows else {}
    for p in (2, 3, 5, 7):
        for k in range(1, maximum+1):
            types = partitions(k, k)
            counts = [kernel_counts(p, a) for a in types]
            weights = [Fraction(1, surjections(p, a, a)) for a in types]
            all_types += len(types)
            for a, col in zip(types, counts):
                assert lifted_from_first_layer(p, a) == {key:v for key,v in col.items() if key[0]>=2}
                if p**k <= 64:
                    assert col == direct_counts(p, a)
                    direct_types += 1
            for d in range(1, k+1):
                for b in partitions(k-d, k-d):
                    assert sum(col[d, b]*w for col, w in zip(counts, weights)) == Fraction(
                        1, surjections(p, b, b))
                    comparisons += 1
            sample = [fields.get(k, {}).get(a, 0) for a in types]
            result = []
            for i, target in enumerate(types):
                d, kernel = target[0], target[1:]
                row = [col[d, kernel] for col in counts]
                assert all(row[j] == 0 for j in range(i+1, len(types)))
                assert row[i] == p**k-p**(k-target.count(d))
                if p == 3 and k in fields:
                    total = sum(n*x for n, x in zip(sample, row))
                    remaining = total-sum(v*x for v, x in zip(result, row))
                    n, remainder = divmod(remaining, row[i])
                    assert remainder == 0 and n >= 0
                    result.append(n)
                    if k <= 3:
                        observations.append((target, total, fields[k-d][kernel]))
            if p == 3 and k in fields:
                assert result == sample
                recovered += 1
    return all_types, comparisons, direct_types, recovered, observations


def cyclic_series(p, parameters, maximum):
    """Coefficients of the product (1-a*z)/(1-p*a*z)."""
    result = [Fraction(1)] + [Fraction(0)]*maximum
    for a in parameters:
        previous = result
        result = previous.copy()
        for d in range(1, maximum+1):
            result[d] = previous[d]-a*previous[d-1]+p*a*result[d-1]
    return result


def check_weighted_lattices():
    """Enumerate actual HNF lattices before computing their kernel statistics."""
    tests = forms = 0
    for p in (2, 3):
        for n in (1, 2, 3):
            parameters = [Fraction(j+2, (p+2)**(j+1)) for j in range(n)]
            coordinate_weights = [a/p**(n-i-1) for i, a in enumerate(parameters)]
            by_type = defaultdict(Fraction)
            for k in range(5):
                powers = {p**a: a for a in range(k+1)}
                total = Fraction(0)
                for matrix in lattice_checks["lattices"](p, n, k):
                    a = [powers[matrix[i][i]] for i in range(n)]
                    weight = prod(w**j for w, j in zip(coordinate_weights, a))
                    by_type[lattice_checks["quotient_type"](p, matrix)] += weight
                    total += weight
                    forms += 1
                assert total == sum(prod(v**j for v, j in zip(parameters, a))
                                    for a in lattice_checks["compositions"](k, n))
            eigenvalues = cyclic_series(p, parameters, 4)
            for k in range(1, 5):
                for d in range(1, k+1):
                    for b in partitions(k-d, k-d):
                        assert sum(by_type[a]*kernel_counts(p, a)[d, b]
                                   for a in partitions(k, k)) == eigenvalues[d]*by_type[b]
                        tests += 1
    return forms, tests


def check_field_deficit(field_rows):
    fields = group_checks["field_slices"](field_rows)
    ordinary = Counter({a: n for slice_counts in fields.values() for a, n in slice_counts.items()})
    marked = Counter()
    for group, n in ordinary.items():
        for (d, kernel), count in kernel_counts(3, group).items():
            if d == 1:
                marked[kernel] += n*count
    balance = {b: ordinary[b]-marked[b] for b in ordinary.keys() | marked.keys()}
    nfields = sum(ordinary.values())
    total = sum(balance.values())
    assert sum(n*(3**len(a)-1) for a,n in ordinary.items()) == sum(marked.values())
    assert (nfields, sum(marked.values()), total) == (30392, 24284, 6108)
    assert max(balance.values()) == balance[()] == 3398
    assert len(ordinary)*max(balance.values()) >= total
    return nfields, sum(marked.values()), total, len(ordinary), max(balance.values())


def check_marked_cubic_sample(path):
    """Infer the higher marked rows from actual sextic class groups and prime marks."""
    source = path.read_text(encoding="utf-8-sig")
    assert "all cubic descent checks passed" in source and "certified sextics=1062" in source
    shape = run_path(str(here / "check-cubic-kernel-law.py"))["group_shape"]
    groups = {shape(literal_eval(a)): int(n) for a,n in re.findall(r"^QDATA (.+) (\d+)$", source, re.M)}
    line = next(line for line in source.splitlines() if "cubic counts by [kernel, mark height]=" in line)
    marks = re.findall(r'"(\[.*?\])",\s*(\d+)', line)
    assert len(marks) == 7 and sum(int(n) for _, n in marks) == 1062
    assert sum(groups.values()) == 3043
    from_marks = Counter()
    for key, n in marks:
        cyclic_orders, height = literal_eval(key)
        kernel = shape(cyclic_orders)
        from_marks[1, kernel] += 2*int(n)
        if height:
            for (t, residual), count in kernel_counts(3, kernel, height).items():
                if t:
                    from_marks[t+1, residual] += 3*int(n)*count
    from_fields = Counter()
    for group, n in groups.items():
        for (d, residual), count in direct_counts(3, group).items():
            if d:
                from_fields[d, residual] += n*count
    assert from_marks == from_fields
    higher = {key:n for key,n in sorted(from_marks.items()) if key[0] >= 2}
    assert higher == {(2, ()): 1386, (2,(1,)): 246, (2,(2,)): 42,
                      (3, ()): 630, (3,(1,)): 126, (4,()): 378}
    return higher


def power_product(roots):
    """Descending coefficients of the monic polynomial with these roots."""
    coefficients = [Fraction(1)]
    for root in roots:
        new = coefficients + [Fraction(0)]
        for i, v in enumerate(coefficients):
            new[i+1] -= root*v
        coefficients = new
    return coefficients


def evaluate(coefficients, x):
    value = Fraction(0)
    for a in coefficients:
        value = x*value+a
    return value


def rational_series(numerator, denominator, maximum):
    out = []
    for j in range(maximum+1):
        value = numerator[j] if j < len(numerator) else 0
        out.append((value-sum(denominator[i]*out[j-i] for i in range(1, min(j+1,len(denominator)))))
                   /denominator[0])
    return out


def check_perturbations():
    """Isolate every perturbed root and compare the exact product power series."""
    examples = 0
    for p in (2, 3, 5, 7):
        for d in range(1, 9):
            n = d+2
            roots = [Fraction(1, p**i) for i in range(1, n+1)]
            original = power_product(roots)
            ascending = sorted(roots)
            samples = [Fraction(0)]+[(a+b)/2 for a,b in zip(ascending,ascending[1:])]+[Fraction(1)]
            epsilon = min(abs(evaluate(original, x)) for x in samples)/2
            if (p, d) == (3, 1):
                epsilon = Fraction(1, 10000)
            changed = original.copy()
            changed[-2] += epsilon
            changed[-1] -= epsilon
            assert evaluate(changed, 1) == evaluate(original, 1)
            signs = [evaluate(changed, x) for x in samples]
            assert all(a*b < 0 for a,b in zip(signs,signs[1:]))
            maximum = d+3
            old_at_p = [v*p**i for i,v in enumerate(original)]
            new_at_p = [v*p**i for i,v in enumerate(changed)]
            ratio1 = rational_series(changed, original, maximum)
            ratio2 = rational_series(old_at_p, new_at_p, maximum)
            factor = [sum(ratio1[i]*ratio2[j-i] for i in range(j+1)) for j in range(maximum+1)]
            eigenvalues = [sum(factor[:i+1]) for i in range(maximum+1)]
            assert eigenvalues[:d+1] == [1]*(d+1)
            assert eigenvalues[d+1] == 1-(p**(d+1)-1)*epsilon
            if (p, d) == (3, 1):
                assert eigenvalues[2] == Fraction(1249,1250)
            examples += 1
    return examples


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=10)
    parser.add_argument("--field-rows", type=Path)
    parser.add_argument("--cubic-marks", type=Path, help="complete output of check-cubic-descent.gp")
    args = parser.parse_args()
    print("Type columns, exact Hall rows, directly enumerated groups, field histograms, observed rows:")
    print(check_types(args.max_order, args.field_rows))
    print("Weighted integer lattices and exact marked comparisons:", check_weighted_lattices())
    print("Perturbations with exact root isolation and degree of first disagreement:", check_perturbations())
    if args.field_rows:
        print("Fields, marked cubic maps, total deficit, observed types, maximum deficit:",
              check_field_deficit(args.field_rows))
    if args.cubic_marks:
        print("Higher marked rows reconstructed from 1,062 certified cubic and sextic fields:",
              check_marked_cubic_sample(args.cubic_marks))
