"""Check the exact cyclic 17-primary occurrence certificate with integers."""

import json
from pathlib import Path
from runpy import run_path


def main():
    folder = Path(__file__).resolve().parent
    counts = run_path(str(folder / "verify-diamond-certificates.py"))["successive_fixed_counts"]
    row = json.loads((folder / "PrimeSeventeenRecurrence.json").read_text())
    p, q, level = (row[k] for k in ["primary_prime", "base_prime", "level"])
    s, period, last = (row[k] for k in ["s", "period", "last_exponent"])
    assert (p, q, level, s, period, last) == (17, 23, 103, 2, 30, 63)
    assert pow(q, 17, level) in {1, 102} and pow(q, 8, 17) == 16
    deck_size = (level - 1) // 2
    digits = []
    for e, fixed in enumerate(counts(row, p, last, period, s), start=1):
        residue = fixed % (p ** (e + 2))
        assert residue % (p ** (e + 1)) == 0
        digit = residue // (p ** (e + 1)) * pow(deck_size // p, -1, p) % p
        digits.append(digit)
    expected = [16,1,16,3,3,6,3,8,2,1,1,2,13,5,4,3,5,9,16,3,2,16,15,6,1,5,6,6,1,4,16,1,16]
    assert digits[:33] == expected and digits[3:33] == digits[33:] and all(digits)
    print("p=17, q=23, level=103, degree=786, s=2, period=30")
    print("Every required digit and an additional complete period passed.")


if __name__ == "__main__":
    main()
