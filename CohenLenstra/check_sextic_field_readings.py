"""Certify the groups and count the nine readings on five fixed slopes."""

import argparse
import csv
import json
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_sextic_full_groups import independent_bound, run_bounds
from check_sextic_transfer import three_part

TABLE = HERE / "SexticFieldReadings.tsv"
SLOPES = (101, 739, 1377, 2653, 3291)
COLUMNS = ("absD", "n", "s", "v", "x", "y", "class_number", "invariants",
           "prime2", "prime5", "upper", "bound_scale", "prime_cutoff", "form_generators")


def load_table(path):
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        assert tuple(reader.fieldnames) == COLUMNS
        rows = []
        for record in reader:
            parsed = {}
            for name, value in record.items():
                parsed[name] = json.loads(value) if name in ("invariants", "form_generators") else int(value)
            factors, forms = parsed["invariants"], parsed["form_generators"]
            assert type(factors) is list and type(forms) is list and 0 < len(factors) == len(forms)
            assert all(type(i) is int and i > 1 for i in factors)
            assert all(type(f) is list and len(f) == 3 and all(type(i) is int for i in f) for f in forms)
            rows.append(parsed)
        return rows


def pari_records(proposed):
    lines = ['read("sextic_field_readings.gp");', 'field_check_covariance();',
             'pop=field_reading_cases(2^72,2^92);']
    if proposed is None:
        lines.append('foreach(pop,z,print(field_discover_record(z)));')
    else:
        lines.append(f'if(#pop!={len(proposed)},error("population differs"));')
        for i, row in enumerate(proposed, 1):
            z = [row[k] for k in ("absD", "n", "s", "v")]
            lines.append(f'if(pop[{i}]!={z},error("parameter {i}"));')
            lines.append(f'print(field_reading_record(pop[{i}],{row["invariants"]},{row["form_generators"]}));')
    lines.append('print("COMPLETE ",#pop);')
    result = subprocess.run(["gp", "-fq", "-s", "256M"], cwd=HERE, text=True,
                            input="\n".join(lines) + "\n", capture_output=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr[-1000:])
    data = result.stdout.splitlines()
    # Read the terminal count separately so a partial GP result cannot pass.
    records, last = data[:-1], data[-1]
    assert last == f"COMPLETE {len(records)}" and records
    return [json.loads(line) for line in records]


def certify_bounds(records):
    certified = {}
    outstanding = {row[0]: row[5] for row in records}
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "rounded_bound"
        subprocess.run(["c++", "-std=c++17", "-O3", str(HERE / "rounded_ideal_bound.cpp"),
                        "-o", str(binary)], check=True)
        for scale, cutoff in ((16, 10000), (32, 50000), (48, 200000)):
            if not outstanding:
                break
            discs = sorted(outstanding)
            bounds = run_bounds(binary, discs, scale, cutoff)
            for i in sorted({0, len(discs) - 1}):
                assert independent_bound(discs[i], scale, cutoff) == bounds[i]
            for disc, bound in zip(discs, bounds, strict=True):
                h = outstanding[disc]
                assert h <= bound
                if bound < 3*h:
                    certified[disc] = (bound, scale, cutoff)
                    del outstanding[disc]
    assert not outstanding, f"Unresolved class numbers at {list(outstanding)[:10]}"
    return certified


def verified_rows(records, bounds):
    rows = []
    for disc, n, s, v, (x, y), h, factors, (w2, w5), forms in records:
        assert 2**72 < disc <= 2**92 and n in SLOPES
        assert prod(factors) == h and x in range(3) and y in range(3)
        shape = tuple(three_part(f) for f in factors if f % 3 == 0)
        assert len(shape) >= 2
        if (x, y) == (0, 0):
            assert h % 27 == 0
        else:
            order = w2 if x != y else w5
            index, rem = divmod(three_part(h), 3*order)
            assert not rem and 3 in shape and ((index == 1) == (len(shape) == 2))
            if index in (1, 3):
                assert shape == (order,) + (3,) * (1 if index == 1 else 2)
        bound, scale, cutoff = bounds[disc]
        rows.append(dict(zip(COLUMNS, (disc, n, s, v, x, y, h, factors, w2, w5,
                                       bound, scale, cutoff, forms), strict=True)))
    assert len({row["absD"] for row in rows}) == len(rows)
    return rows


def report(rows):
    by_slope, by_window = defaultdict(Counter), defaultdict(Counter)
    by_pair = Counter()
    for row in rows:
        disc, x, y = (row[k] for k in ("absD", "x", "y"))
        counts = {"fields": 1, "zero": int((x, y) == (0, 0)),
                  "elementary": int(three_part(row["class_number"]) == 9)}
        by_slope[row["n"]].update(counts)
        by_window[(disc-1).bit_length()-1].update(counts)
        by_pair[x, y] += 1
    print("All fields", len(rows), "nine reading counts",
          [[by_pair[x, y] for y in range(3)] for x in range(3)])
    print("Slope, fields, zero readings, elementary groups")
    for n in SLOPES:
        c = by_slope[n]
        print(n, c["fields"], c["zero"], c["elementary"])
    print("Five consecutive dyadic windows combined")
    print("Exponents, fields, zero readings, elementary groups")
    for start in range(72, 92, 5):
        c = sum((by_window[j] for j in range(start, start+5)), Counter())
        print(start, start+5, c["fields"], c["zero"], c["elementary"])
    print("Bound settings", sorted(Counter((r["bound_scale"], r["prime_cutoff"]) for r in rows).items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="discover certificates and create a new TSV")
    args = parser.parse_args()
    expected = None if args.build else load_table(TABLE)
    records = pari_records(expected)
    rows = verified_rows(records, certify_bounds(records))
    if args.build:
        with args.build.open("x", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=COLUMNS, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    else:
        assert expected == rows
    report(rows)


if __name__ == "__main__":
    main()
