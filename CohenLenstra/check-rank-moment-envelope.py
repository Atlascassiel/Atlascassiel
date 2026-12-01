"""Check exact rank bounds, models attaining them, p-adic lifts, and real field counts."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
from runpy import run_path
import argparse


@cache
def elementary(p, rank, degree):
    return prod(p**rank - p**i for i in range(degree))


@cache
def denominator(p, h):
    return prod(p**i - 1 for i in range(1, h+1))


def envelope(p, moments, j):
    return sum(Fraction((-1)**h * moments[j+h], p**(j*h) * denominator(p, h))
               for h in range(len(moments)-j)) / elementary(p, j, j)


def moment(p, law, i):
    return sum(prob * elementary(p, r, i) for r, prob in law.items())


def solve_on_nodes(p, nodes, moments):
    """Independent rational elimination on the unreduced surjection-count matrix."""
    matrix = [[Fraction(elementary(p, r, i)) for r in nodes] + [Fraction(value)]
              for i, value in enumerate(moments)]
    for col in range(len(nodes)):
        pivot = next(row for row in range(col, len(nodes)) if matrix[row][col])
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        divisor = matrix[col][col]
        matrix[col] = [x / divisor for x in matrix[col]]
        for row in range(len(nodes)):
            if row != col:
                scale = matrix[row][col]
                matrix[row] = [a-scale*b for a, b in zip(matrix[row], matrix[col])]
    return {r: row[-1] for r, row in zip(nodes, matrix)}


def total_variation(first, second):
    return sum(abs(first.get(j, 0)-second.get(j, 0)) for j in first.keys() | second.keys()) / 2


def column_width(p, i):
    return Fraction(prod(1+p**h for h in range(i)), elementary(p, i, i))


def high_node_law(p, k, r, adjacent):
    weights = {r: Fraction(1, elementary(p, r, k))}
    for j in range(k):
        slope = prod(p**j-p**i for i in range(k) if i != j)
        weights[j] = adjacent[j] - Fraction(1, (p**r-p**j)*slope)
    return weights


def check_endpoints():
    systems = polynomials = distances = 0
    for p in (3, 5, 7, 11):
        for k in range(1, 9):
            means = [1] * (k+1)
            short = solve_on_nodes(p, list(range(k+1)), means)
            adjacent = solve_on_nodes(p, list(range(k)), means[:-1])
            assert min(short.values()) > 0 and min(adjacent.values()) > 0
            assert short == {j: envelope(p, means, j) for j in range(k+1)}
            width = sum(abs(short[j]-adjacent.get(j, 0)) for j in short)
            predicted = Fraction(prod(1+p**i for i in range(k)), elementary(p, k, k))
            assert width == predicted
            assert abs(short[0]-adjacent[0]) == Fraction(1, denominator(p, k))
            nodes = [high_node_law(p, k, r, adjacent) for r in range(k, k+9)]
            assert nodes[0] == short
            assert 2*total_variation(short, adjacent) == width
            for i, first in enumerate(nodes):
                for j, second in enumerate(nodes[i+1:], i+1):
                    dist = total_variation(first, second)
                    assert 0 < dist <= total_variation(short, adjacent)
                    assert dist <= total_variation(first, adjacent)
                    if j > i+1:
                        assert total_variation(first, nodes[j-1]) <= dist
                    distances += 1
            mixture = {j: sum((a.get(j, 0) for a in nodes), Fraction())/len(nodes)
                       for j in range(2*k+12)}
            recovered = {j: sum(mixture[r]*elementary(p,r,k)*a.get(j,0)
                                for r, a in enumerate(nodes, k)) for j in mixture}
            assert mixture == recovered
            previous_distance = None
            for high in (k+1, k+2, k+5, k+10):
                law = solve_on_nodes(p, [*range(k), high], means)
                assert law == high_node_law(p, k, high, adjacent)
                assert min(law.values()) > 0
                assert all(moment(p, law, i) == 1 for i in range(k+1))
                assert law[high] == Fraction(1, elementary(p, high, k))
                distance = sum(abs(adjacent[j]-law[j]) for j in adjacent) + law[high]
                assert previous_distance is None or distance < previous_distance
                previous_distance = distance
                for j in range(k+1):
                    ends = sorted((short[j], adjacent.get(j, 0)))
                    assert ends[0] <= law.get(j, 0) <= ends[1]
                systems += 1
            for r in range(k+8):
                actual = [elementary(p, r, i) for i in range(k+1)]
                for j in range(k+1):
                    interpolated = prod(Fraction(p**r-p**i, p**j-p**i)
                                        for i in range(k+1) if i != j)
                    assert envelope(p, actual, j) == interpolated
                    if r <= k:
                        assert interpolated == (r == j)
                    else:
                        assert (-1)**(k-j)*interpolated > 0
                    polynomials += 1
    print(f"PASS {systems} high-rank endpoint systems, {polynomials} cardinal polynomial checks, "
          f"{distances} exact total variation comparisons")


def valuation(n, p, cap):
    if not n:
        return cap
    v = 0
    while n % p == 0 and v < cap:
        n //= p
        v += 1
    return v


def residue_rank(entries, p, size):
    rows = [list(entries[i*size:(i+1)*size]) for i in range(size)]
    rank = 0
    for col in range(size):
        pivot = next((i for i in range(rank, size) if rows[i][col] % p), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][col] % p, -1, p)
        for i in range(rank+1, size):
            scale = rows[i][col]*inverse % p
            rows[i] = [(a-scale*b) % p for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def truncated_cokernel(p, a, r, entries):
    if a == 2:
        rank = residue_rank(entries, p, r)
        return (1,)*rank + (2,)*(r-rank)
    if r == 1:
        return (min(a, 1+valuation(entries[0], p, a)),)
    u, v, w, z = entries
    first = min(valuation(x, p, a) for x in entries)
    det = valuation(u*z-v*w, p, 2*a)
    return (min(a, 1+first), min(a, 1+det-first))


def quotient_count(p, group, target):
    """Count independent characters using the elementary divisors of the source."""
    def torsion(j):
        return p**sum(min(j, e) for e in group)
    return prod(max(0, torsion(e)-p**i*torsion(e-1))
                for i, e in enumerate(sorted(target, reverse=True)))


def check_lifts():
    matrices = tests = 0
    for p, r, a in ((3, 1, 4), (3, 2, 3), (3, 3, 2), (5, 1, 3), (5, 2, 2)):
        types = Counter(truncated_cokernel(p, a, r, entries)
                        for entries in product(range(p**(a-1)), repeat=r*r))
        total = sum(types.values())
        assert total == p**((a-1)*r*r)
        matrices += total
        for b in range(r+2):
            for target in combinations_with_replacement(range(1, a+1), b):
                average = Fraction(sum(n*quotient_count(p, g, target) for g, n in types.items()), total)
                assert average == elementary(p, r, b)
                tests += 1
    print(f"PASS {matrices} finite relation matrices, {tests} quotient-target averages")


def check_sample(p, rank_counts, label):
    max_rank = max(rank_counts)
    n = sum(rank_counts.values())
    law = {r: Fraction(count, n) for r, count in rank_counts.items()}
    means = [moment(p, law, i) for i in range(max_rank+2)]
    for k in range(max_rank+2):
        for j in range(k+1):
            err = (-1)**(k-j) * (envelope(p, means[:k+1], j) - law.get(j, 0))
            assert err >= 0
            if k >= max_rank:
                assert not err
            elif j == 0:
                assert err >= Fraction(p**(k*(k+1)//2) * sum(c for r,c in rank_counts.items() if r>k), n)
    first_slack = (law[0]-envelope(p, means[:2], 0))*n
    assert first_slack == sum(c*(p**r-p)//(p-1) for r,c in rank_counts.items() if r>=2)
    print(f"{label} fields={n} ranks={dict(sorted(rank_counts.items()))} first_slack_fields={first_slack}")
    for k in range(1, max_rank+1):
        print(f"  K={k} signed-bound excess in fields={(-1)**k*(envelope(p,means[:k+1],0)-law[0])*n}")
    for k in range(1, max_rank+2):
        adjacent = {j: envelope(p, [1]*k, j) for j in range(k)}
        if means[k]:
            mixing = {r: law[r]*elementary(p,r,k)/means[k] for r in law if r >= k}
        else:
            mixing = {k: Fraction(1)}
        assert sum(mixing.values()) == 1
        projected = Counter()
        for r, weight in mixing.items():
            for j, prob in high_node_law(p,k,r,adjacent).items():
                projected[j] += weight*prob
        error = sum(column_width(p,i)*abs(means[i]-1) for i in range(1,k+1)) / 2
        assert all(moment(p, projected, i) == 1 for i in range(k+1))
        assert total_variation(law, projected) <= error
        if label == '2^40':
            print(f"  K={k} stability term={float(error):.10f} "
                  f"certified TV upper={float(error+column_width(p,k)/2):.10f}")


def check_fields(path):
    total = 0
    coefficient_counts = run_path(str(Path(__file__).with_name('check-cubic-collision-windows.py'))
                                  )['coefficient_counts']
    for line in path.read_text(encoding='utf-8-sig').splitlines():
        bound, row = line.strip().split('|')
        x_low = int(bound)
        fundamental, marks, _ = coefficient_counts(x_low, 2*x_low, ())
        assert row == ''.join(chr(65+marks.get(d, 0)) if fundamental[d] else '.'
                              for d in range(x_low+1, 2*x_low+1))
        counts = Counter()
        for ch, amount in Counter(row).items():
            if ch == '.':
                continue
            x = 2*(ord(ch)-ord('A'))+1
            r = valuation(x, 3, 40)
            assert 3**r == x
            counts[r] = amount
        check_sample(3, counts, f"X={bound}")
        total += sum(counts.values())
    assert total == 26446
    print(f"PASS {total} independently computed quadratic fields across four intervals")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pari_rows', type=Path, nargs='?', help='output of check-cubic-fourier-classes.gp')
    args = parser.parse_args()
    check_endpoints()
    check_lifts()
    # Mosunov and Jacobson, Table 9, with the rank-zero and rank-one split
    # supplied by the divisibility table recorded in LargeRankCensus.md.
    check_sample(3, {0:188414187788, 1:139513153577, 2:6260628955, 3:23481723, 4:6627}, '2^40')
    if args.pari_rows:
        check_fields(args.pari_rows)
