"""Check the Gaussian residue law against cubic Frobenius and certified form bases."""

import csv
import json
import subprocess
from collections import Counter
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent


def cubic_log(n, modulus):
    return next(k % 3 for k in range(modulus) if pow(2, k, modulus) == n % modulus)


def prediction(s, v):
    u = cubic_log(s + 2 * v, 9)
    w = cubic_log(s, 13)
    return -w % 3, (u + w) % 3


def three_part(n):
    result = 1
    while n % 3 == 0:
        n //= 3
        result *= 3
    return result


def pari(commands):
    libraries = ["check-mirror-trace-powers.gp", "check-trace-form-classes.gp",
                 "sextic_prime_witness.gp", "gaussian_mirror.gp"]
    program = ["default(factor_proven,1);", *(f'read("{f}");' for f in libraries),
               *commands, 'print("DONE");']
    result = subprocess.run(["gp", "-fq", "-s", "256M"], cwd=HERE, text=True,
                            input="\n".join(program) + "\n", capture_output=True, check=True)
    lines = result.stdout.splitlines()
    if result.stderr.strip() or len(lines) != len(commands) + 1 or lines[-1] != "DONE":
        raise RuntimeError("PARI check failed. " + result.stderr[-1300:])
    return [json.loads(line) for line in lines[:-1]]


def main():
    examples = [(79, 51), (73, 57), (29, 21)]
    calibration = []
    for s, v in examples:
        d = s**6 - 56 * s**3 * v**3 + 676 * v**6
        calibration.append(f"print(gaussian_mark({s},{v},{3*d},1));")
    for (s, v), local in zip(examples, pari(calibration), strict=True):
        assert tuple(z[0] for z in local) == prediction(s, v)
        assert all(sum(e * sign for _, e, sign in z[1]) % 3 == z[0] for z in local)
        print(f"Calibration ({s}, {v}): {local}")

    with (HERE / "SexticFullGroups.tsv").open(encoding="utf-8") as stream:
        cases = list(csv.DictReader(stream, delimiter="\t"))
    commands = []
    for row in cases:
        params = [int(row[k]) for k in ("s", "v", "absD")]
        forms = [json.loads(row[k]) for k in ("invariants", "form_generators")]
        arguments = ",".join(map(str, params + forms))
        commands.append(f"print(gaussian_case({arguments}));")
    results = pari(commands)
    counts, heights, rank_two = Counter(), Counter(), Counter()
    indices, selected_counts = Counter(), Counter()
    with (HERE / "SexticPrimeWitnesses.tsv").open(encoding="utf-8") as stream:
        witnesses = list(csv.DictReader(stream, delimiter="\t"))
    for row, witness, (marks, height) in zip(cases, witnesses, results, strict=True):
        assert row["absD"] == witness["absD"]
        s, v, h = (int(row[k]) for k in ("s", "v", "h"))
        orders = json.loads(row["invariants"])
        rank = sum(n % 3 == 0 for n in orders)
        pair = tuple(marks)
        assert pair == prediction(s, v) and prod(orders) == h
        assert pair == (0, 0) or height == 0
        assert pair != (0, 0) or h % 27 == 0
        if rank == 2:
            assert (height > 0) == (pair == (0, 0))
            if pair != (0, 0):
                assert sum(n % 9 == 0 for n in orders) <= 1
            rank_two[pair != (0, 0)] += 1
        if pair != (0, 0):
            u, w = cubic_log(s + 2 * v, 9), cubic_log(s, 13)
            prime = 2 if u != w else 5
            order = int(witness[f"order_{prime}"])
            index, remainder = divmod(three_part(h), 3 * order)
            assert remainder == 0 and index % (3 ** (rank - 2)) == 0
            assert (index == 1) == (rank == 2)
            indices[index, rank] += 1
            if index in (1, 3):
                expected = [3, order] if index == 1 else [3, 3, order]
                factors = [three_part(n) for n in orders if n % 3 == 0]
                assert sorted(expected) == sorted(factors)
            if rank == 2:
                selected_counts[prime] += 1
                if order >= 9:
                    assert (int(witness["order_2"]) == order) == (u != w)
                    assert (int(witness["order_5"]) == order) == ((u + w) % 3 != 0)
        counts[pair] += 1
        heights[pair == (0, 0), height] += 1
    assert len(cases) == 9172 and counts[0, 0] == 1018 and len(counts) == 9
    assert sum(rank_two.values()) == 7599
    print("Readings and counts", sorted(counts.items()))
    print("Zero readings, divisibility height, and counts", sorted(heights.items()))
    print("Rank two with zero and nonzero readings", rank_two[False], rank_two[True])
    assert indices[1, 2] == 6771 and indices[3, 3] == 1205
    assert selected_counts == {2: 5094, 5: 1677}
    print("Index, rank, and counts", sorted(indices.items()))
    print("Full group recovered from one prime order and the class number:",
          indices[1, 2] + indices[3, 3], "of", sum(indices.values()))


if __name__ == "__main__":
    main()
