"""Check uniform quotients, projected groups, and the imaginary quadratic sample."""

import argparse
import re
from ast import literal_eval
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path
from runpy import run_path

from rankquotients import surjections


shared = run_path(str(Path(__file__).with_name("check-cyclic-kernel-balances.py")))
partitions = shared["partitions"]
kernel_counts = shared["kernel_counts"]


@cache
def transition(p, a, marks):
    """Quotient by independent uniform elements, using finite abelian duality."""
    if not marks:
        return {a: Fraction(1)}
    result = defaultdict(Fraction)
    for (_, b), n in kernel_counts(p, a).items():
        for c, mass in transition(p, b, marks-1).items():
            result[c] += Fraction(n, p**sum(a))*mass
    assert sum(result.values()) == 1
    assert all(len(a)-marks <= len(c) <= len(a) for c in result)
    return dict(result)


def truncate(group, exponent):
    return tuple(min(i, exponent) for i in group) if exponent else ()


def check_models(maximum):
    moment_tests = projection_tests = marked_masses = 0
    for p in (2, 3, 5, 7):
        for k in range(maximum+1):
            types = partitions(k, k)
            targets = [b for j in range(k+1) for b in partitions(j, j)]
            for a in types:
                for t in range(4):
                    distribution = transition(p, a, t)
                    for h in targets:
                        left = sum(w*surjections(p, b, h) for b,w in distribution.items())
                        assert left*p**(t*sum(h)) == surjections(p, a, h)
                        moment_tests += 1
                    for n in range(max(a, default=0)+1):
                        output = defaultdict(Fraction)
                        for b, w in distribution.items():
                            output[truncate(b, n)] += w
                        assert dict(output) == transition(p, truncate(a, n), t)
                        projection_tests += 1
            for u in range(3):
                for b in targets:
                    d = k-sum(b)
                    weighted = sum(Fraction(kernel_counts(p, a)[d,b],
                                         p**((u+1)*k)*surjections(p, a, a)) for a in types)
                    assert weighted == Fraction(1, p**((u+1)*(d+sum(b)))*surjections(p, b, b))
                    marked_masses += 1
    return moment_tests, projection_tests, marked_masses


def check_fields(path):
    slices = shared["group_checks"]["field_slices"](path)
    observed = {a:n for row in slices.values() for a,n in row.items()}
    total = sum(observed.values())
    mean_surjections = Fraction(sum(n*(3**len(a)-1) for a,n in observed.items()), total)
    results = []
    for t in (0,1,2,3):
        residual = defaultdict(Fraction)
        for a, n in observed.items():
            for b, mass in transition(3, a, t).items():
                residual[b] += mass*Fraction(n, total)
        torsion = sum(3**len(b)*mass for b,mass in residual.items())
        assert torsion == 1+mean_surjections/3**t
        assert sum(residual.values()) == 1
        results.append((t,residual[()],torsion))
    assert total == 30392 and mean_surjections == Fraction(24284, 30392)
    assert results[1] == (1, Fraction(26416,30392), Fraction(115460,91176))
    old_ranks = defaultdict(Fraction)
    new_ranks = defaultdict(Fraction)
    for a, n in observed.items():
        old_ranks[len(a)] += Fraction(n,total)
        for b, w in transition(3, a, 1).items():
            new_ranks[len(b)] += Fraction(n,total)*w
    partial = Fraction(0)
    for j in range(max(old_ranks)+1):
        coefficient = prod(3**i-1 for i in range(1,j+1))
        partial += (-1)**j*coefficient*new_ranks[j]
        remainder = Fraction(coefficient*(3**(j+1)-1),3**(j+1))*old_ranks.get(j+1,0)
        assert old_ranks[0] == partial+(-1)**(j+1)*remainder
    assert partial == Fraction(18892,30392)
    return results


def check_cubic_rank_law(path):
    source = path.read_text(encoding="utf-8-sig")
    assert "all cubic descent checks passed" in source
    ranks = defaultdict(int)
    cubic = defaultdict(int)
    for row, data, number in re.findall(r"^(QDATA|FDATA) (.+) (\d+)$",source,re.M):
        entry = literal_eval(data)
        if row == "QDATA":
            ranks[len(entry)] += int(number)
        else:
            cubic[entry[1]] += int(number)
    n = sum(ranks.values())
    assert n == 3043 and sum(cubic.values()) == 1062
    outputs = []
    for r in range(max(ranks)+1):
        q = 3**(r+1)
        a,b = Fraction(ranks[r],n),Fraction(ranks[r+1],n)
        original_cubic = Fraction(2*cubic[r],n)
        assert original_cubic == (q-1)*b
        localized = Fraction(3,q)*a+(1-Fraction(1,q))*b
        balance = b-Fraction(3,(q-1)**2)*a
        assert original_cubic-localized == Fraction((q-1)**2,q)*balance
        outputs.append((r, original_cubic, localized))
    assert outputs[0] == (0,Fraction(2068,3043),Fraction(8074,9129))
    return outputs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=7)
    parser.add_argument("--field-rows", type=Path)
    parser.add_argument("--cubic-census", type=Path, help="complete output of check-cubic-descent.gp")
    args = parser.parse_args()
    print("Surjection means, truncation comparisons, and marked Hall masses:", check_models(args.max_order))
    if args.field_rows:
        print("Marks, probability of a trivial quotient, and mean 3-torsion in 30,392 fields:")
        for row in check_fields(args.field_rows):
            print(*row)
    if args.cubic_census:
        print("Rank, twice the cubic count per quadratic field, and one-mark quadratic proportion:")
        for row in check_cubic_rank_law(args.cubic_census):
            print(*row)
