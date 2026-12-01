"""Prove an independent upper bound for every class number in the sextic census."""

import csv
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
from runpy import run_path


def main():
    folder = Path(__file__).resolve().parent
    certify = run_path(str(folder / "check-digit-class-bounds.py"))["certify"]
    certificates = []
    with (folder / "SexticNormCensus.tsv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            discriminant = int(row["absD"])
            order = 2 * int(row["S"])
            with redirect_stdout(StringIO()):
                result = certify(discriminant, order)[2]
            if result is None:
                raise ValueError(f"insufficient class-number bound at {-discriminant}")
            cutoff, upper = result
            if not order <= upper < 2 * order:
                raise ValueError(f"invalid index bound at {-discriminant}")
            certificates.append((Fraction(upper, order), discriminant, upper, order, cutoff))
    if len(certificates) != 46:
        raise ValueError("expected the 46 discriminants from the published census")
    ratio, discriminant, upper, order, _ = max(certificates)
    print(f"PASS {len(certificates)} integer bounds below twice the verified subgroup order")
    print(f"Largest ratio {upper}/{order} = {ratio} at D = {-discriminant}")
    print(f"Largest splitting cutoff {max(c[-1] for c in certificates)}")


if __name__ == "__main__":
    main()
