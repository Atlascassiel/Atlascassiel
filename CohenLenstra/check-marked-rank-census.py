"""Recompute marked lifts and higher-rank quotient counts in Vogel's census."""

import argparse
import csv
import hashlib
import io
import re
import subprocess
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path

from rankfourier import energy, marked
from rankquotients import fundamental_count, quotient_moments


LISTS = {
    3: (12749, "a849ede7287089dca7c431f0832caaf187ebaa7871867fdcc40a064fc44eb4ac"),
    5: (204, "64b6d866a9108f5c4129a9078a81056f672884264ce371bcf29cf694416f61a5"),
    7: (3, "cb038a08351891c54b824109421fe80a4880956c935d9ccc450397add889eac2"),
}


def inputs(directory):
    fields = []
    for p, (count, digest) in LISTS.items():
        data = (directory / f"p{p}-discriminants.txt").read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest, f"unexpected file for p={p}"
        lines = data.splitlines()
        assert len(lines) == count and all(re.fullmatch(rb"-[1-9][0-9]*", s) for s in lines)
        values = [int(s) for s in lines]
        assert values == sorted(set(values), reverse=True) and values[-1] > -(2**30)
        fields.extend((p, d, 3) for d in values)
    # The separate rank-four case in Vogel, section 5.5.
    fields.append((3, -653329427, 4))
    return fields


def checked_profiles(fields, gp):
    source = Path(__file__).with_name("check-marked-rank-forms.gp").read_text()
    commands = [source]
    for p, d, rank in fields:
        commands.append(f"iferr(marked_profile({p},{d},{rank}),err,print(err);quit(1))")
    result = subprocess.run([gp, "-qf"], input="\n".join(commands) + "\n",
                            text=True, capture_output=True, check=False)
    if result.returncode or result.stderr:
        raise RuntimeError(result.stderr + "\n" + result.stdout[-500:])
    rows = [tuple(map(int, s.split())) for s in result.stdout.splitlines()]
    assert [(row[0], row[1], len(row)-2) for row in rows] == fields
    assert all(min(row[2:]) >= 1 for row in rows)
    return rows


def verify_counts():
    for n in (1, 2, 3, 4, 8, 11, 100, 9999):
        direct = 0
        for m in range(1, n + 1):
            squarefree = all(m % (j*j) for j in range(2, isqrt(m) + 1))
            direct += squarefree and (m if m % 4 == 3 else 4*m) <= n
        assert fundamental_count(n) == direct


def report(rows):
    for bits in (24, 26, 28, 30):
        bound = 2**bits - 1
        total = fundamental_count(bound)
        for p in LISTS:
            exps = [row[2:] for row in rows if row[0] == p and len(row) == 5 and -row[1] <= bound]
            counts = Counter(sum(e >= 2 for e in es) for es in exps)
            histogram = [counts[s] for s in range(4)]
            print(f"|D| < 2^{bits}, p={p}, all fields={total}, rank three={len(exps)}, "
                  f"next ranks 0 to 3={histogram}")
            if bits == 30:
                coefficients, squared_error = energy(p, histogram)
                print(f"  rank-character means: {coefficients}; weighted squared error: {squared_error}")
                frequencies = Counter(tuple(sorted(es, reverse=True)) for es in exps)
                print(f"  exact p-parts (exponents): {sorted(frequencies.items())}")
                all_lift = [row[1] for row in rows if row[0] == p and len(row) == 5 and min(row[2:]) >= 2]
                print(f"  discriminants where all three classes lift: {all_lift}")
                for k in (1, 2, 3):
                    observed = Fraction(sum(counts[s]*marked(p, k, s) for s in counts), len(exps))
                    predicted = Fraction(marked(p, k, 3), p**(3*k))
                    print(f"  {k} marked lifts: observed {observed}, predicted {predicted}")
                for s in range(1, 4):
                    next_ranks = Counter(sum(e >= 3 for e in es) for es in exps
                                         if sum(e >= 2 for e in es) == s)
                    print(f"  after (3,{s}): {[next_ranks[t] for t in range(s+1)]}")
                shapes = Counter(tuple(sorted(row[2:], reverse=True)) for row in rows if row[0] == p)
                print(f"  surjections over all {total} fields, by target exponents "
                      f"(every other rank >= 3 target has zero): {quotient_moments(p, shapes, 3)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory holding the three census text files")
    parser.add_argument("--gp", default="gp", help="PARI/GP executable")
    parser.add_argument("--rank-four-manifest", type=Path, help="Vogel's optional larger TSV census")
    args = parser.parse_args()
    verify_counts()
    records = checked_profiles(inputs(args.directory), args.gp)
    assert records[-1] == (3, -653329427, 1, 1, 1, 1)
    report(records)
    if args.rank_four_manifest:
        data = args.rank_four_manifest.read_bytes()
        assert hashlib.sha256(data).hexdigest() == "2e728c4edc24bb1be4f571e77d91b691d73fd0d050421423c424db6d412ea1ed"
        ds = [int(row["D"]) for row in csv.DictReader(io.StringIO(data.decode("utf-8")), delimiter="\t")]
        fields = [(3,d,4) for d in ds if -2*10**10 < d < 0]
        assert len(fields) == len(set(fields)) == 62
        larger = checked_profiles(fields, args.gp)
        print("Rank-four types below 20 billion:",
              sorted(Counter(tuple(sorted(row[2:], reverse=True)) for row in larger).items()))
