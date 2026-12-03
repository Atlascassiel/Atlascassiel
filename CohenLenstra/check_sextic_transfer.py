"""Check the complete groups at slope 313/101 for v equal to 3 or 33."""

import json
import subprocess
import sys
import tempfile
from collections import Counter
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_sextic_full_groups import independent_bound, run_bounds


def three_part(n):
    power = 1
    while n % 3 == 0:
        n //= 3
        power *= 3
    return power


def main():
    gp = subprocess.run(
        ["gp", "-fq", "-s", "256M"], cwd=HERE, text=True, capture_output=True,
        input='emit_transfer_groups=1;\nread("sextic_transfer.gp");\n', check=True)
    if gp.stderr.strip() or "first zero [s,v,D," not in gp.stdout:
        raise RuntimeError(gp.stderr or gp.stdout[-500:])
    cases = [json.loads(line[5:]) for line in gp.stdout.splitlines() if line.startswith("CERT ")]
    discs = [row[0] for row in cases]
    assert len(cases) == len(set(discs)) == 124
    scale, cutoff = 16, 10000
    with tempfile.TemporaryDirectory() as temp:
        binary = Path(temp) / "rounded_bound"
        subprocess.run(["c++", "-std=c++17", "-O3", str(HERE / "rounded_ideal_bound.cpp"),
                        "-o", str(binary)], check=True)
        bounds = run_bounds(binary, discs, scale, cutoff)
        for i in (discs.index(min(discs)), discs.index(max(discs))):
            assert independent_bound(discs[i], scale, cutoff) == bounds[i]
    branch = Counter()
    indices = Counter()
    selected = Counter()
    for (disc, s, v, (x, y), factors, orders), bound in zip(cases, bounds, strict=True):
        h = prod(factors)
        # GP certified a subgroup of this order and proved its index is odd.
        assert h <= bound < 3 * h, (disc, h, bound)
        shape = tuple(three_part(f) for f in factors if f % 3 == 0)
        assert len(shape) >= 2
        branch[(x, y, shape == (3, 3))] += 1
        if (x, y) == (0, 0):
            assert h % 27 == 0
            if (s, v) == (3937, 33):
                print("Zero-reading example", -disc, "class number", h, "3-primary factors", shape)
            continue
        assert 3 in shape
        prime, order = (2, orders[0]) if x != y else (5, orders[1])
        index, rem = divmod(three_part(h), 3 * order)
        assert rem == 0 and index % (3 ** (len(shape) - 2)) == 0
        assert (index == 1) == (len(shape) == 2)
        if index == 3:
            assert len(shape) == 3
        if index == 3 ** (len(shape) - 2):
            assert shape == (order,) + (3,) * (len(shape) - 1)
        if index > 3:
            print("Larger-index example", -disc, "readings", (x, y), "index", index,
                  "selected prime and order", (prime, order), "3-primary factors", shape)
        selected[prime] += 1
        indices[index] += 1
    elementary = sum(n for (_, _, is_elementary), n in branch.items() if is_elementary)
    print("Complete groups", len(cases), "elementary", elementary)
    print("Eligible groups and prime selections", sum(selected.values()), sorted(selected.items()))
    print("Subgroup indices and counts", sorted(indices.items()))
    print("Recovered using index one or three", indices[1] + indices[3])
    print("Row-wise elementary counts", [[branch[(x, y, True)] for y in range(3)] for x in range(3)])


if __name__ == "__main__":
    main()
