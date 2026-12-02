"""Reproduce the two-discriminant cubic-field test with PARI/GP."""

import argparse
import csv
import io
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_sextic_full_groups import read_table

TABLE = HERE / "RamifiedMirrorRoots.tsv"
LOAD = ["check-mirror-trace-powers.gp", "check-trace-form-classes.gp",
        "sextic_prime_witness.gp", "ramified_mirror_roots.gp"]


def pari(commands):
    source = ["default(factor_proven,1);", *(f'read("{name}");' for name in LOAD),
              *commands, 'print("DONE");']
    result = subprocess.run(["gp", "-fq", "-s", "512M"], cwd=HERE,
                            input="\n".join(source) + "\n", text=True,
                            capture_output=True, check=True)
    lines = result.stdout.splitlines()
    if result.stderr.strip() or len(lines) != len(commands) + 1 or lines[-1] != "DONE":
        raise RuntimeError("PARI verification failed. " + result.stderr[-1800:])
    return [json.loads(line) for line in lines[:-1]]


def independent_census():
    # Each row counts d, real cubics, low, high, true roots, fields with a root,
    # ninth powers, positive 3-ranks and the total number of reduced forms.
    expected = {7: [170, 162, 46, 116, 126, 130, 126, 56, 15576],
                13: [180, 158, 47, 111, 132, 134, 132, 58, 15432],
                19: [185, 173, 55, 118, 133, 139, 133, 63, 15596]}
    results = pari([f"print(ramified_small(10000,{q}));" for q in expected])
    for q, counts, passing, failing in results:
        assert counts == expected[q] and passing and failing
        assert 0 < sum(row[4] for row in passing[4]) < len(passing[4])
        assert failing[4] and all(row[4] == 0 for row in failing[4])
        print(f"q={q}: {counts[0]} eligible d, {counts[1]} independently listed "
              f"cubic fields, {counts[6]} ninth powers; examples d={passing[0]},{failing[0]}")
    mixed, = pari(["print(ramified_two_primes(10000));"])
    assert mixed == [79, 80, 68, 157, 114, 2]
    print("Both 7 and 13: 79 fields, 157 real cubics with both tame primes, "
          "114 cube trace classes; the pair misses a generator in 2 fields")


def affine_fractions(m, part):
    return 0 <= part <= m and (part == 0 or 3 * part == m or part == m)


def large_census():
    cases = read_table(HERE / "SexticFullGroups.tsv", False)
    with (HERE / "SexticPrimeWitnesses.tsv").open(encoding="utf-8") as stream:
        witnesses = list(csv.DictReader(stream, delimiter="\t"))
    selected = []
    commands = []
    for case, witness in zip(cases, witnesses, strict=True):
        assert int(witness["absD"]) == case.A
        q = int(witness["first_common"])
        if q not in (7, 13):
            continue
        assert case.v % q == 0 and (q == 7 or case.v % 7 != 0)
        selected.append((case, witness, q))
        args = (case.A, case.s, case.v, q, case.orders, case.forms)
        arguments = ",".join(map(str, args))
        commands.append(f"print([ramified_sextic({arguments}),ramified_directions({arguments})]);")
    assert len(selected) == 1640

    output = io.StringIO(newline="")
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(["absD", "q", "rank", "long_factors", "marked_lift_dimension",
                     "low", "low_marked", "low_cube", "high", "high_marked", "high_cube",
                     "counts_by_q_type"])
    sums = {7: [0]*12, 13: [0]*12}
    directions_count = 0
    independent = {7: 0, 13: 0}
    for (case, witness, q), (result, directions) in zip(selected, pari(commands), strict=True):
        A, prime, r, low, high, example, bins = result
        t = sum(n % 9 == 0 for n in case.orders)
        lift_names = ("lift_2", "lift_5", "lift_sum", "lift_difference")
        l = {0: 0, 1: 1, 4: 2}[sum(int(witness[k]) >= 2 for k in lift_names)]
        assert (A, prime, r) == (case.A, q, sum(n % 3 == 0 for n in case.orders))
        assert l <= t and len(bins) == 6
        roots, marked, true = [a+b for a, b in zip(low, high, strict=True)]
        assert bool(example) == bool(roots)
        is_cube = int(witness["first_noncube"]) != q
        is_ninth = is_cube and int(witness["first_cube_non_ninth"]) != q
        assert roots == 3**r * is_cube and true == 3**t * is_ninth
        assert marked in (0, 3**(r-2+l)) and (not true or marked)
        assert t != l or bool(marked) == is_ninth
        for j, group in enumerate((low, high)):
            assert group == list(map(sum, zip(*bins[3*j:3*j+3], strict=True)))
        assert all(0 <= b[2] <= b[1] <= b[0] for b in bins)
        assert directions[:2] == [A, q]
        directions_count += (directions[2][0][0]-1)//2
        for k, (size, at_three, at_q, joint) in enumerate(directions[2]):
            assert size == (3**r, 3**(r-2+l), 3**t)[k]
            assert all(size % n == 0 and n > 0 for n in (at_three, at_q, joint))
            tame = [bins[i][k]+bins[3+i][k] for i in range(3)]
            assert all(affine_fractions(sum(tame), m) for m in tame)
            assert all(affine_fractions(tame[i], bins[i][k]) for i in range(3))
            assert all(m in (0, at_q) for m in tame) and low[k] in (0, at_three)
            assert all(bins[i][k] in (0, joint) for i in range(3))
            if k == 0:
                assert 3*at_three == 3*at_q == size and size//joint in (3, 9)
                independent[q] += size == 9*joint
        # Exact observations on this finite family, independently of the affine bounds.
        assert 2*low[0] == high[0]
        assert all(3*(bins[i][0]+bins[3+i][0]) == roots for i in range(3))
        summary = [1, roots, marked, true, bool(roots), bool(marked), is_ninth,
                   low[0], high[0], t == l, bool(marked and not is_ninth),
                   bool(marked and t > l)]
        sums[q] = [a+b for a, b in zip(sums[q], summary, strict=True)]
        writer.writerow([A, q, r, t, l, *low, *high, json.dumps(bins, separators=(",", ":"))])
    assert sums == {7: [1113, 10359, 1158, 1018, 1003, 734, 716, 3453, 6906, 1054, 18, 28],
                    13: [527, 4734, 541, 484, 474, 349, 346, 1578, 3156, 514, 3, 4]}
    for q, s in sums.items():
        print(f"q={q}: {s[0]} fields, {s[1]} verified real cubics, {s[5]} marked "
              f"positives, {s[6]} ninth powers, {s[10]} false positives")
    assert directions_count == 8981 and independent == {7: 794, 13: 373}
    print(f"Checked {directions_count} unmarked real cubics; independent local "
          f"conditions in {independent[7]} fields at 7 and {independent[13]} at 13")
    return output.getvalue().encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-new", type=Path,
                        help="write the verified table to a new file")
    args = parser.parse_args()
    independent_census()
    data = large_census()
    if args.write_new:
        with args.write_new.open("xb") as stream:
            stream.write(data)
    else:
        assert TABLE.read_bytes() == data, "Published table differs from independent regeneration."
    print("PASS 535 small field-prime pairs and 1,640 sextic fields")


if __name__ == "__main__":
    main()
