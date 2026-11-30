"""Check actual changes of 3-Sylow frequencies as the discriminant sample grows."""

import argparse
import json
import subprocess
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path


def fundamental_sizes(bound):
    squarefree = bytearray([1]) * (bound + 1)
    for j in range(2, isqrt(bound) + 1):
        for multiple in range(j*j, bound + 1, j*j):
            squarefree[multiple] = 0
    return {n if n % 4 == 3 else 4*n for n in range(1, bound+1)
            if squarefree[n] and (n if n % 4 == 3 else 4*n) <= bound}


def reduced_class_numbers(bound, fundamental):
    counts = Counter()
    for a in range(1, isqrt(bound // 3) + 1):
        for b in range(-a, a+1):
            if b == -a:
                continue
            for c in range(a + (b < 0), (bound + b*b) // (4*a) + 1):
                size = 4*a*c - b*b
                if size in fundamental and gcd(a,gcd(b,c)) == 1:
                    counts[size] += 1
    assert set(counts) == fundamental
    return counts


def field_groups(executable, bound):
    sizes = fundamental_sizes(bound)
    orders = reduced_class_numbers(bound, sizes)
    commands = Path(__file__).with_suffix(".gp").read_text(encoding="utf-8")
    commands += f'\niferr(read_sample({bound}),err,print(err);quit(1));\n'
    run = subprocess.run([executable, "-q", "-f", "-s", "160000000"], input=commands,
                         text=True, capture_output=True, check=True)
    if "***" in run.stderr:
        raise RuntimeError(run.stderr)
    groups = {}
    for row in run.stdout.splitlines():
        disc, number, parts = row.split("|")
        size, number = -int(disc), int(number)
        assert size in sizes and size not in groups and number == orders[size]
        group = tuple(json.loads(parts))
        assert tuple(sorted(group, reverse=True)) == group
        assert number % 3**sum(group) == 0 and number % 3**(sum(group)+1) != 0
        groups[size] = group
    assert groups.keys() == sizes
    return groups


def report(label, first, second):
    first, second = Counter(first), Counter(second)
    n, m = first.total(), second.total()
    def differences(x, y):
        return {key: Fraction(y[key],m)-Fraction(x[key],n) for key in x.keys() | y.keys()}
    groups = differences(first, second)
    def ranks(hist):
        table = Counter()
        for shape, count in hist.items():
            table[len(shape)] += count
        return table
    rank_diff = differences(ranks(first), ranks(second))
    mean = sum(3**rank * diff for rank,diff in rank_diff.items())
    assert mean == sum((3**len(g)-1)*v for g,v in groups.items())
    assert sum(groups.values()) == sum(rank_diff.values()) == 0
    largest_rank = max(ranks(first).keys() | ranks(second).keys())
    if mean > 0:
        positive = {r:v for r,v in rank_diff.items() if r > 0}
        assert max(positive.values()) * sum(3**r-1 for r in positive) >= mean
    # The first-rank comparisons and the certificate both retain their sign.
    rank = max((r for r in rank_diff if r), key=lambda r: (rank_diff[r],-r))
    shape = max((g for g in groups if g),key=lambda g: (groups[g],g))
    variation = sum(v for v in rank_diff.values() if v > 0)
    print(f"{label} samples={n},{m} ranks through {largest_rank}")
    print(f"  mean change={mean} ({float(mean):+.8f}), rank TV={float(variation):.8f}")
    print(f"  nonzero rank {rank} change={rank_diff[rank]} ({float(rank_diff[rank]):+.8f})")
    print(f"  nontrivial group {shape} change={groups[shape]} ({float(groups[shape]):+.8f})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--bound", type=int, default=120000)
    args = parser.parse_args()
    assert args.bound >= 30000
    data = field_groups(args.gp,args.bound)
    def collect(test):
        return [group for size,group in data.items() if test(size)]
    print(f"{len(data)} fundamental discriminants and reduced-form class numbers verified")
    for x in (args.bound//4,args.bound//2):
        report(f"cutoffs {x} to {2*x}", collect(lambda n:n<=x),collect(lambda n:n<=2*x))
    report("last two equal windows",collect(lambda n:args.bound//2<n<=3*args.bound//4),
           collect(lambda n:3*args.bound//4<n<=args.bound))
    for prime in (3,5,7,11,13):
        report(f"at {prime}, ramified to unramified",collect(lambda n:n%prime==0),
               collect(lambda n:n%prime!=0))
