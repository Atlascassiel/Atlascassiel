"""Check 25 marked real quadratic digits against certified imaginary groups."""

import argparse
import ast
import csv
import subprocess
from collections import Counter
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def records(name):
    with (HERE / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def pair_digit(root_floor, a, mark):
    return (root_floor + mark) // (2 * a) + (root_floor - mark) // (2 * a)


def marked_terms(s, v, d):
    w = v // 3
    assert s > 1 and w > 1 and gcd(s, w) == gcd(s * w, 6) == 1
    assert d == s**6 - 56 * (s * v)**3 + 676 * v**6
    minus, plus = s**3 - 26 * v**3, s**3 + 26 * v**3
    assert minus**2 - d == 4 * (s * v)**3
    assert plus**2 - d == 4 * (3 * s * v)**3
    delta = 81 * d
    root_floor = isqrt(delta)
    digit_total = 0
    sign_total = 0
    marked = set()
    coefficients = set()
    middle = None
    for i in range(4):
        for j in range(4 - i):
            a = s**i * w**j
            assert a not in coefficients and 4 * a**2 < delta
            coefficients.add(a)
            sign = 1 if a % 3 == 1 else -1
            roots = {}
            for mark in (9 * minus, 9 * plus):
                for r in (mark % (2 * a), -mark % (2 * a)):
                    expected = pair_digit(root_floor, a, mark)
                    if r in roots:
                        assert roots[r] == expected
                    roots[r] = expected
            assert len(roots) == (1 if a == 1 else 4 if i and j else 2)
            for r, expected in roots.items():
                assert gcd(a, r) == 1
                b = root_floor - (root_floor - r) % (2 * a)
                m, remainder = divmod(delta - b**2, 4 * a)
                assert remainder == 0 and b > 0 and m > 0
                assert gcd(gcd(a, b), m) == 1 and abs(a - m) < b
                digit = (root_floor + b) // (2 * a)
                assert digit == expected and (a, r) not in marked
                marked.add((a, r))
                digit_total += sign * digit
                sign_total += sign
            if (i, j) == (1, 1):
                u, v_digit = (pair_digit(root_floor, a, mark)
                              for mark in (9 * minus, 9 * plus))
                assert abs(u - v_digit) <= 1
                shifted = sum(pair_digit(root_floor + 2 * a, a, mark)
                              for mark in (9 * minus, 9 * plus))
                assert 2 * sign * (shifted - u - v_digit) == 8 * sign
                middle = (a, u, v_digit)
    assert len(marked) == 25 and len(coefficients) == 10 and middle is not None
    return digit_total, digit_total - sign_total, middle


def certified_census():
    groups = {int(row["absD"]): tuple(ast.literal_eval(row["3_primary_factors"]))
              for row in records("SexticCubicMarks.tsv")}
    census = records("SexticNormCensus.tsv")
    assert len(census) == len(groups) == 46
    pair_differences = Counter()
    comparisons = Counter()
    example = None
    for row in census:
        s, v = int(row["s"]), int(row["v"])
        if v % 9 == 0 or v == 3:
            continue
        assert v % 3 == 0 and s % 3 and (s + v) % 5 == 0
        abs_d = int(row["absD"])
        assert abs_d % 3 == 0 and int(row["multiplicity"]) == 1
        full = 16 * int(row["S"])
        group = groups[abs_d]
        assert len(group) >= 2 and full % 9 == 0
        assert (full % 27 in (9, 18)) == (group == (3, 3))
        total, centered, (a, u, v_digit) = marked_terms(s, v, abs_d // 3)
        pair_differences[u - v_digit] += 1
        comparisons["fields"] += 1
        comparisons["elementary"] += group == (3, 3)
        comparisons["same mod 9"] += (total - full) % 9 == 0
        comparisons["same mod 27"] += (total - full) % 27 == 0
        comparisons["centered same mod 27"] += (centered - full) % 27 == 0
        if (s, v) == (29, 21):
            example = (abs_d, a, u, v_digit, total, centered, full, group)
    assert comparisons["fields"] == 30 and example is not None
    print("Finite census:", dict(comparisons))
    print("Middle digit differences:", dict(sorted(pair_differences.items())))
    abs_d, a, u, v_digit, total, centered, full, group = example
    print(f"D={-abs_d}, a={a}, pair=({u}, {v_digit}), group={group}")
    print(f"25-term sum={total} ({total % 27} mod 27), centered={centered}"
          f" ({centered % 27} mod 27), complete={full} ({full % 27} mod 27)")


def large_window():
    """Enumerate a second dyadic window with PARI; omit class-number computations."""
    script = r"""
default(factor_proven, 1);
{
  X = 10^24; v = 9;
  while(270*v^6 <= 2*X,
    if(v % 9 && v % 5,
      v3 = v^3;
      forstep(s = v, 12*v \ 5, 2,
        if(s % 3 && (s+v) % 5 == 0 && gcd(s,v) == 1,
          s3 = s^3; d = s3^2 - 56*s3*v3 + 676*v3^2;
          if(X < 3*d && 3*d <= 2*X && issquarefree(d),
            print(s, " ", v, " ", d)
          )
        )
      )
    );
    v += 6
  );
}
print("finished")
"""
    run = subprocess.run(["gp", "-fq"], input=script, capture_output=True,
                         text=True, check=True)
    lines = run.stdout.splitlines()
    if run.stderr.strip() or not lines or lines[-1] != "finished":
        raise RuntimeError(f"Incomplete PARI enumeration: {run.stderr[-500:]}")
    chosen = {}
    for line in lines[:-1]:
        s, v, d = map(int, line.split())
        assert 10**24 < 3*d <= 2*10**24
        if d not in chosen or (s, v) < chosen[d]:
            chosen[d] = s, v
    counts = Counter()
    differences = Counter()
    for d, (s, v) in chosen.items():
        total, _, (_, u, v_digit) = marked_terms(s, v, d)
        counts[total % 27] += 1
        differences[u - v_digit] += 1
    assert len(chosen) > 0 and sum(counts.values()) == len(chosen)
    print("10^24 < |D| <= 2*10^24:", len(chosen), "distinct fields;",
          len(lines) - 1 - len(chosen), "extra representations")
    print("25-term frequencies, residues 0..26:", [counts[i] for i in range(27)])
    print("Middle digit differences:", dict(sorted(differences.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true",
                        help="also enumerate the larger squarefree window using PARI/GP")
    options = parser.parse_args()
    certified_census()
    if options.sample:
        large_window()
