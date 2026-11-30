"""Compare the last two 3-ranks with the whole earlier history of an actual field."""

import argparse
from collections import Counter
from fractions import Fraction
from math import prod
from pathlib import Path
from runpy import run_path


def rank_kernel(r, s, p=3):
    def eta(m):
        return prod((1 - Fraction(1, p**i) for i in range(1, m+1)), start=Fraction(1))
    return eta(r)**2 / (p**(s*s) * eta(s)**2 * eta(r-s))


def verify(groups, cutoff):
    counts = Counter(shape for size, shape in groups.items() if size <= cutoff)
    population = counts.total()
    height = max((max(shape, default=0) for shape in counts), default=0) + 2
    histories = {shape: tuple(sum(e > j for e in shape) for j in range(height))
                 for shape in counts}
    tests = 0
    print(f"cutoff {cutoff}, fields {population}")
    for j in range(height - 1):
        prefix, extended, current, both = (Counter() for _ in range(4))
        for shape, multiplicity in counts.items():
            history = histories[shape]
            prefix[history[:j+1]] += multiplicity
            extended[history[:j+2]] += multiplicity
            current[history[j]] += multiplicity
            both[history[j:j+2]] += multiplicity
        for past, f in prefix.items():
            r, m = past[-1], current[past[-1]]
            assert sum(rank_kernel(r, s) for s in range(r+1)) == 1
            assert sum(both[r, s] for s in range(r+1)) == m
            assert sum(extended[past + (s,)] for s in range(r+1)) == f
            for s in range(r+1):
                e, q = extended[past + (s,)], both[r, s]
                k = rank_kernel(r, s)
                determinant = e*m - f*q
                calibration = q - k*m
                error = e - k*f
                assert m*error == determinant + f*calibration
                assert 0 <= e <= f <= m and 0 <= e <= q <= m
                assert f+q-e <= m
                # For two events inside a pool of m points, covariance is at most 1/4.
                assert 4*abs(determinant) <= m*m
                if r == 0:
                    assert e == f and q == m and error == determinant == calibration == 0
                if j == 1 and past in ((1, 1), (2, 1)) and s == 0:
                    print(f"  {past} -> {s}: extended/prefix={e}/{f}, "
                          f"pair/pool={q}/{m}, determinant={determinant}, "
                          f"calibration count={calibration}")
                tests += 1
    print(f"  {tests} fixed-history transitions checked, including every absent next rank")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--bound", type=int, default=120000)
    args = parser.parse_args()
    if args.bound < 4:
        parser.error("the discriminant cutoff must be at least four")
    census = run_path(str(Path(__file__).with_name("check-sylow-drift.py")))
    data = census["field_groups"](args.gp, args.bound)
    for cutoff in sorted({n for n in (30000, 60000, 100000, args.bound) if n <= args.bound}):
        verify(data, cutoff)
