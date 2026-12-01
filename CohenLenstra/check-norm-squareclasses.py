"""Count least-norm squareclass collisions from cubic Hessians, with integer arithmetic."""

from collections import Counter, defaultdict
from argparse import ArgumentParser
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path


negative_fundamentals = run_path(
    str(Path(__file__).with_name("check-cubic-collision-windows.py"))
)["negative_fundamentals"]


def marked_forms(low, high, fundamental):
    """One strictly reduced Hessian (a,b,c), b>0, for each inverse pair."""
    rows = defaultdict(list)
    for a in range(2, isqrt(high // 3) + 1):
        for A in range(1, isqrt(4 * a**3 // low) + 1):
            bound = isqrt(a) + A // 2 + 2
            for B in range(-bound, bound + 1):
                C, remainder = divmod(B*B - a, A)
                if remainder:
                    continue
                for E in range((B*C-a) // A + 1, (B*C-1) // A + 1):
                    b = B*C - A*E
                    c = C*C - B*E
                    d = 4*a*c - b*b
                    if c > a and low < d <= high and fundamental[d]:
                        rows[d].append((a, b))
    return rows


def squarefree_parts(bound):
    parts = list(range(bound + 1))
    for n in range(2, isqrt(bound) + 1):
        for multiple in range(n*n, bound + 1, n*n):
            parts[multiple] = multiple // (n*n)
    return parts


def census(low, high, fundamental, parts, report, full_codes=None):
    rows = marked_forms(low, high, fundamental)
    fields = sum(fundamental[low+1:high+1])
    marks = excess = norm_loss = label_loss = ties = divides = other = 0
    checksum = 0
    examples = {}
    pairs = []
    for d, forms in sorted(rows.items()):
        forms.sort()
        assert len(forms) == len(set(forms))
        power = 2*len(forms) + 1
        while power % 3 == 0:
            power //= 3
        assert power == 1
        counts = Counter(a for a, b in forms)
        labels = Counter(parts[a] for a, b in forms)
        marks += len(forms)
        excess += len(forms) - 1
        norm_loss += len(forms) - len(counts)
        label_loss += len(forms) - len(labels)
        codes = [(d*1009+a)*1009+b for a, b in forms]
        checksum += sum(codes)
        if full_codes is not None:
            full_codes.extend(codes)
        for (a, b), (j, t) in combinations(forms, 2):
            if parts[a] != parts[j]:
                continue
            g = gcd(a, j)
            u, v = isqrt(a//g), isqrt(j//g)
            assert a == g*u*u and j == g*v*v and gcd(u,v) == 1
            pairs.append([d, a, b, j, t])
            if a == j:
                kind = "equal"
                ties += 1
            elif u == 1:
                kind = "integer-square"
                divides += 1
            else:
                kind = "other-square"
                other += 1
            examples.setdefault(kind, [d, [a,b], [j,t], [u,v]])
    assert 0 <= norm_loss <= ties and norm_loss <= label_loss <= ties+divides+other
    if report:
        print(f"X=({low},{high}] fields={fields} marks={marks} excess={excess} "
              f"normLoss={norm_loss} labelLoss={label_loss} equalPairs={ties} "
              f"properSquareMultiples={divides} otherSquareRatios={other} checksum={checksum}")
    return examples, pairs, [low, high, fields, marks, checksum]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--pari-input", action="store_true",
                      help="emit a GP driver that checks every collision as an actual ideal")
    mode.add_argument("--full-pari-input", action="store_true",
                      help="emit a GP driver comparing every individual form in every field")
    args = parser.parse_args()
    windows = [(4096,8192), (8192,16384), (16384,32768), (32768,65536),
               (65536,131072), (131072,262144), (262144,524288)]
    fundamental = negative_fundamentals(windows[-1][1])
    parts = squarefree_parts(isqrt(windows[-1][1] // 3))
    examples = {}
    pairs = []
    totals = []
    if args.full_pari_input:
        print('read("check-norm-squareclasses.gp");')
    for low, high in windows:
        codes = [] if args.full_pari_input else None
        report = not (args.pari_input or args.full_pari_input)
        found, new_pairs, counts = census(low, high, fundamental, parts, report, codes)
        if codes is not None:
            chunks = []
            for index in range(0,len(codes),500):
                name = f"block_{index//500}"
                print(f"{name}={codes[index:index+500]};")
                chunks.append(name)
            vector = "concat([" + ",".join(chunks) + "])"
            print(f"iferr(check_full_window({counts},{vector}),err,print(\"FAILED \",err);quit(1));")
        pairs.extend(new_pairs)
        totals.append(counts)
        for kind, data in found.items():
            examples.setdefault(kind, data)
    assert set(examples) == {"equal", "integer-square", "other-square"}
    if args.full_pari_input:
        print('print("PASS every marked form and every quadratic base in all seven windows");')
        print("quit(0);")
    elif args.pari_input:
        print('read("check-norm-squareclasses.gp");')
        print(f"iferr(check_all({pairs},{totals[:2]}),err,print(\"FAILED \",err);quit(1));")
        print('print("PASS class groups, ideal factorizations and signed trace identities");')
        print("quit(0);")
    else:
        for kind, data in examples.items():
            print(kind, data)
        print("PASS marked Hessians, integer square ratios and duplicate weights")
