"""Check class-number valuation balances in imaginary quadratic fields."""

import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path
from runpy import run_path


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        exponent += 1
        n //= p
    return exponent


def field_check(numbers, p):
    counts = Counter(valuation(h, p) for h in numbers)
    size = len(numbers)
    prefix = Fraction(1)
    correction = Fraction(0)
    total = counts[0]
    print(f"p={p} valuations={sorted(counts.items())}")
    for k in range(1, max(counts) + 4):
        total += counts[k]
        modulus = p**k
        direct = sum(h % modulus == 0 and h % (modulus*p) != 0 for h in numbers)
        eligible = sum(h % (modulus*p) != 0 for h in numbers)
        assert (direct, eligible) == (counts[k], total)
        residual = Fraction(direct, size) - Fraction(eligible, modulus*size)
        contribution = -prefix * residual
        correction += contribution
        prefix *= 1 - Fraction(1, modulus)
        assert Fraction(counts[0], size) == prefix*Fraction(total, size) + correction
        if k <= 2:
            print(f"  k={k} conditional={direct}/{eligible} target=1/{modulus} "
                  f"scaled signed count={modulus*direct-eligible} "
                  f"trivial-frequency correction={float(contribution):+.8f}")
    return counts


def check(cutoff, rows):
    census = run_path(str(Path(__file__).with_name("check-sylow-drift.py")))
    fundamental = census["fundamental_sizes"](cutoff)
    by_size = census["reduced_class_numbers"](cutoff, fundamental)
    if rows:
        comparison = {}
        for line in rows.read_text(encoding="utf-8").splitlines():
            disc, number, *_ = line.split("|")
            size = -int(disc)
            if size <= cutoff:
                assert size not in comparison
                comparison[size] = int(number)
        assert comparison == by_size
        print(f"Independent field table agrees on {len(by_size)} class numbers")
    print(f"absolute discriminant <= {cutoff}: {len(by_size)} fields")
    numbers = list(by_size.values())
    for p in (3, 5, 7, 11):
        counts = field_check(numbers, p)
        if cutoff == 100000 and p == 3:
            assert counts == {0: 18892, 1: 7747, 2: 2771, 3: 828, 4: 144, 5: 10}
        if cutoff == 1000000 and p == 3:
            assert counts == {0: 182323, 1: 80115, 2: 28478, 3: 9849, 4: 2723, 5: 432, 6: 48}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, default=100000)
    parser.add_argument("--rows", type=Path, help="Independent D|h or D|h|group census to compare")
    args = parser.parse_args()
    if args.cutoff < 3:
        parser.error("The cutoff must include at least the field of discriminant -3.")
    check(args.cutoff, args.rows)
