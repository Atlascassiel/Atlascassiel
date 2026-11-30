"""Verify the finite residue and period tests using only integer arithmetic."""

import json
import sys
from pathlib import Path


def product_mod(left, right, polynomial, modulus):
    """Multiply polynomials modulo a monic polynomial and an integer."""
    degree = len(polynomial) - 1
    product = [0] * (2 * degree - 1)
    right_terms = [(i, a) for i, a in enumerate(right) if a]
    lower_terms = [(i, a) for i, a in enumerate(polynomial[:-1]) if a]
    for i, a in enumerate(left):
        if a:
            for j, b in right_terms:
                product[i + j] += a * b
    for i in range(len(product) - 1, degree - 1, -1):
        coefficient = product[i] % modulus
        if coefficient:
            for j, a in lower_terms:
                product[i - degree + j] -= coefficient * a
    return [value % modulus for value in product[:degree]]


def power_mod(power, exponent, polynomial, modulus):
    degree = len(polynomial) - 1
    result = [1] + [0] * (degree - 1)
    while exponent:
        if exponent & 1:
            result = product_mod(result, power, polynomial, modulus)
        exponent //= 2
        if exponent:
            power = product_mod(power, power, polynomial, modulus)
    return result


def power_of_x(exponent, polynomial, modulus):
    polynomial = [value % modulus for value in polynomial]
    assert len(polynomial) >= 3 and polynomial[-1] == 1
    x = [0, 1] + [0] * (len(polynomial) - 3)
    return power_mod(x, exponent, polynomial, modulus)


def mass_digit(row, exponent):
    p = row["primary_prime"]
    k = p**exponent
    modulus = k * p**2
    coefficients = power_of_x(k, row["polynomial"], modulus)
    fixed = sum(a * b for a, b in zip(coefficients, row["initial"], strict=True))
    fixed %= modulus
    assert fixed % (p * k) == 0
    deck_size = (row["level"] - 1) // 2
    return (fixed // (p * k) * pow(deck_size // p, -1, p)) % p


def verify(row, expected):
    q, p, level = (row[name] for name in ("base_prime", "primary_prime", "level"))
    period, s = row["period"], row["s"]
    polynomial, initial = row["polynomial"], row["initial"]
    assert len(polynomial) == len(initial) + 1 and polynomial[-1] == 1
    assert initial[0] == 0 and polynomial[0] % p != 0
    assert (level - 1) % p == 0 and (level - 1) % (p * p) != 0
    assert pow(q, p, level) in {1, level - 1}
    assert pow(q, (p - 1) // 2, p) == p - 1

    # The identity verifies the stated period and Jordan-block exponent.
    residual = power_of_x(p**s * (p**period - 1), polynomial, p)
    assert residual == [1] + [0] * (len(initial) - 1)

    start = max(1, 2 * s)
    last = start + period - 1
    digits = [mass_digit(row, e) for e in range(1, last + 1)]
    assert digits == expected and all(digits)
    repeat = [mass_digit(row, e + period) for e in range(start, last + 1)]
    assert repeat == digits[start - 1 :]
    print(f"p={p}, q={q}, level={level}, degree={len(initial)}, "
          f"period={period}, s={s}, digits={digits}")


def successive_fixed_counts(block, p, last, period, s):
    polynomial, initial = block["polynomial"], block["initial"]
    degree = len(initial)
    assert len(polynomial) == degree + 1 and polynomial[-1] == 1
    assert polynomial[0] % p != 0 and initial[0] == 0
    residual = power_of_x(p**s * (p**period - 1), polynomial, p)
    assert residual == [1] + [0] * (degree - 1)
    modulus = p ** (last + 2)
    assert all(0 <= a < modulus for a in polynomial + initial)
    current = [0, 1] + [0] * (degree - 2)
    counts = []
    for _ in range(last):
        current = power_mod(current, p, polynomial, modulus)
        counts.append(sum(a * b for a, b in zip(current, initial, strict=True)) % modulus)
    return counts


def verify_odd(row, expected):
    p, level = row["primary_prime"], row["level"]
    period, s, last = row["period"], row["s"], row["last_exponent"]
    start = max(1, 2 * s)
    assert last == start + 2 * period - 1
    assert [b["two_level"] for b in row["blocks"]] == [1, 2, 4]
    assert pow(row["base_prime"], (p - 1) // 2, p) == p - 1
    assert pow(row["base_prime"], p, level) in {1, level - 1}
    counts = [successive_fixed_counts(b, p, last, period, s) for b in row["blocks"]]
    b = (level - 1) // 2
    digits = []
    for e, (u, v, w) in enumerate(zip(*counts, strict=True), start=1):
        fixed = (3 * u - 3 * v + w) % (p ** (e + 2))
        assert fixed % (p ** (e + 1)) == 0
        digits.append((fixed // (p ** (e + 1)) * pow(3 * (b // p), -1, p)) % p)
    assert digits[:len(expected)] == expected and all(digits)
    assert digits[start - 1 : start - 1 + period] == digits[-period:]
    print(f"odd trace p={p}, q={row['base_prime']}, level={level}, "
          f"period={period}, s={s}, digits={digits[:len(expected)]}", flush=True)


if __name__ == "__main__":
    expected_digits = {
        (7, 13, 29): [3, 2, 3, 2, 3],
        (11, 7, 23): [9, 1, 9],
        (13, 11, 53): [5, 10, 11, 12, 1, 10, 11],
    }
    rows = json.loads(Path(__file__).with_name("DiamondRecurrences.json").read_text())
    assert len(rows) == len(expected_digits)
    for row in rows:
        key = tuple(row[name] for name in ("primary_prime", "base_prime", "level"))
        verify(row, expected_digits.pop(key))
    assert not expected_digits
    if sys.argv[1:] == ["--odd"]:
        odd_expected = {
            5: [1, 1, 1, 1, 1],
            7: [3, 4, 3, 4, 3, 4, 3],
            11: [3, 10, 3, 10, 3],
            13: [5, 3, 7, 8, 5, 3, 7],
        }
        path = Path(__file__).with_name("DiamondOddRecurrences.json")
        for row in json.loads(path.read_text()):
            verify_odd(row, odd_expected.pop(row["primary_prime"]))
        assert not odd_expected
    elif sys.argv[1:]:
        raise SystemExit("usage: python verify-diamond-certificates.py [--odd]")
