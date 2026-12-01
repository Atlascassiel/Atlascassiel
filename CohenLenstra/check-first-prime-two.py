"""Check the finite certificates for the fixed prime 2 with standard Python."""

import argparse
import json
import runpy
from math import gcd
from pathlib import Path


here = Path(__file__).resolve().parent
power_of_x = runpy.run_path(str(here / "verify-diamond-certificates.py"))["power_of_x"]


def fixed_residue(row, n, modulus):
    powers = power_of_x(n, row["polynomial"], modulus)
    return sum(a * b for a, b in zip(powers, row["initial"], strict=True)) % modulus


def digit(row, p, n, exponent):
    """Return (T(n)/15)/p^exponent modulo p after testing exact divisibility."""
    divisor = p ** (exponent + 1)
    value = fixed_residue(row, n, divisor * p)
    assert value % divisor == 0
    return value // divisor * pow(15 // p, -1, p) % p


def check_period(row, p, residual_order, lift_order):
    polynomial = row["polynomial"]
    one = [1] + [0] * (len(polynomial) - 2)
    assert power_of_x(residual_order, polynomial, p) == one
    assert power_of_x(lift_order, polynomial, p**2) == one


def check_three(row):
    check_period(row, 3, 180, 540)
    assert 5 * 3**2 * (3**2 - 1) % 180 == 0
    assert 5 * (5**18 - 1) % 540 == 0
    for e in range(1, 6):
        for j in range(1, 19):
            value = digit(row, 3, 3**e * 5**j, e)
            assert value == pow(5, j, 3), (e, j, value)
    print("3-primary: all 90 required digits match 5^j mod 3; period 2 from e=4, period 18 in j.")


def check_five(row):
    check_period(row, 5, 2600, 13000)
    assert 5**2 * (5**4 - 1) % 2600 == 0
    assert pow(3, 300, 13000) == 1
    expected = [(4, 0), (3, 4), (0, 1), (1, 2), (4, 0), (3, 4), (0, 1)]
    for j, targets in enumerate(expected, start=1):
        values = tuple(digit(row, 5, 3**e * 5**j, j) for e in (1, 2))
        assert values == targets and any(values), (j, values)
    print("5-primary: all 14 required digits match; period 4 from j=4, and e advances by 300.")


def check_residues():
    units = range(1, 31)
    assert {pow(3, i, 31) for i in range(30)} == set(units)
    assert pow(2, 5, 31) == 1 and (3 + pow(3, -1, 31)) % 31 == 24
    for degree in (3, 5):
        assert {pow(a, degree, 31) for a in units}.isdisjoint({3, 28})
    assert (7**2 % 31) not in {0, 1, 2, 4}
    assert gcd(31, 15) == 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp-output", type=Path, help="also compare with the output from check-first-prime-two.gp")
    args = parser.parse_args()
    row = json.loads((here / "FirstPrimeTwoRecurrence.json").read_text())
    assert (row["base_prime"], row["level"], row["diamond"]) == (2, 31, 3)
    assert len(row["initial"]) == 54 and len(row["polynomial"]) == 55
    assert row["polynomial"][-1] == 1
    if args.gp_output:
        lines = args.gp_output.read_text(encoding="utf-8-sig").splitlines()
        for name in ("polynomial", "initial"):
            values = [json.loads(s.split("=", 1)[1]) for s in lines if s.startswith(name + "=")]
            assert values == [row[name]]
        assert sum(s.startswith("direct n=") for s in lines) == 6
        assert sum(s.startswith("example [e,j]") for s in lines) == 4
        assert lines[-1] == "level 13 degree-12 Frobenius traces -7, determinants 4096 in both character spaces"
        print("Both Hecke constructions, six direct class sums and four explicit fields verified.")
    check_residues()
    check_three(row)
    check_five(row)


if __name__ == "__main__":
    main()
