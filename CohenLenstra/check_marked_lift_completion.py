"""Recover 3-primary types and test the remaining marked ideals by form powers."""

import csv
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_ramified_mirror_roots import pari
from check_sextic_full_groups import read_table


def at_three(n):
    depth = 0
    while n % 3 == 0:
        n //= 3
        depth += 1
    return depth, n


def partitions(total, length, minimum=1):
    if length == 0:
        if total == 0:
            yield ()
        return
    for part in range(minimum, total//length + 1):
        for rest in partitions(total-part, length-1, part):
            yield (part, *rest)


def completions(order, rank, depths):
    # All four projective lines in a plane are known. Any proper nonzero
    # subspace of the plane contains exactly one of those lines.
    low, high = min(depths), max(depths)
    assert low >= 1 and (low == high or depths.count(low) == 3)
    missing = at_three(order)[0] - low - high
    return [tuple(sorted((low, high, *parts)))
            for parts in partitions(missing, rank-2)]


def table(name):
    with (HERE / name).open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def verify():
    cases = read_table(HERE / "SexticFullGroups.tsv", False)
    witnesses = table("SexticPrimeWitnesses.tsv")
    root_rows = {int(r["absD"]): r for r in table("RamifiedMirrorRoots.tsv")}
    names = ("lift_2", "lift_5", "lift_sum", "lift_difference")
    forced_types, ambiguous = 0, {}
    decisions, expected, pending, exponents = {}, {}, [], Counter()
    direction_calls, signature_inputs = [], []
    for case, w in zip(cases, witnesses, strict=True):
        assert case.A == int(w["absD"])
        depths = [int(w[name]) for name in names]
        order = int(case.row["h"])
        full = tuple(sorted(at_three(n)[0] for n in case.orders if n % 3 == 0))
        choices = completions(order, len(full), depths)
        assert full in choices
        if len(choices) == 1:
            forced_types += 1
        else:
            t = sum(e >= 2 for e in full)
            assert [c for c in choices if sum(e >= 2 for e in c) == t] == [full]
            ambiguous[case.A] = (choices, t, full)

        if case.A not in root_rows:
            continue
        row = root_rows[case.A]
        q = int(row["q"])
        roots = int(row["low"]) + int(row["high"])
        marked = int(row["low_marked"]) + int(row["high_marked"])
        expected[case.A] = int(row["low_cube"]) + int(row["high_cube"]) > 0
        if not marked:
            decisions[case.A] = False
            continue
        rank, unit = at_three(roots)
        assert unit == 1 and rank <= 3
        chosen, = completions(order, rank, depths)
        long = [e for e in chosen if e >= 2]
        lift_dim = sum(e >= 2 for e in (min(depths), max(depths)))
        if len(long) == lift_dim:
            decisions[case.A] = True
            continue
        assert long and min(long) == max(long)
        exponent = at_three(order)[1] * 3**(long[0]-2)
        pending.append((case.A, q, exponent))
        exponents[(len(long), long[0])] += 1
        bins = json.loads(row["counts_by_q_type"])
        signatures = (q, rank, len(long), lift_dim, tuple((a,b) for a,b,_ in bins))
        args = ",".join(map(str, (case.A, case.s, case.v, q, case.orders, case.forms)))
        direction_calls.append(f"print(ramified_directions({args}));")
        signature_inputs.append((case.A, signatures))

    assert forced_types == 9169 and len(ambiguous) == 3
    print(f"Exactly {forced_types} types determined by rank, class number and four lifts.")
    for A, (choices, t, full) in ambiguous.items():
        print(f"absD={A}: exponent choices {choices}, second rank {t} selects {full}")
    assert len(pending) == 32 and len(decisions) == 1608
    commands = [f"print(qfbpow(qfbprimeform(-{A},{q}),{exponent})==Qfb(1,1,({A}+1)/4));"
                for A, q, exponent in pending]
    for (A, _, _), bit in zip(pending, pari(commands), strict=True):
        assert bit in (0, 1)
        decisions[A] = bool(bit)
    assert decisions == expected and sum(decisions.values()) == 1062
    assert sum(n for (t, _), n in exponents.items() if t == 1) == 31
    assert exponents[2,2] == 1
    print("1608 decisions from the marked readings and lift data. "
          "32 single quadratic-form powers settle the other 32, including all 21 false positives.")

    profiles = defaultdict(lambda: [[], []])
    for (A, part), (B, _, directions) in zip(signature_inputs, pari(direction_calls), strict=True):
        assert B == A
        key = (*part, tuple(map(tuple, directions)))
        profiles[key][int(expected[A])].append(A)
    mixed = [pair for pair in profiles.values() if all(pair)]
    assert len(profiles) == 18 and len(mixed) == 7
    assert any(1021150950415167931481559 in no and 1777975149661240288154511 in yes
               for no, yes in mixed)
    print("18 local profiles among the 32 cases, with opposite ninth-power answers in 7 profiles.")
    print("PASS 9172 full types and 1640 marked-prime decisions")


if __name__ == "__main__":
    verify()
