"""Verify the all-exponent certificates for the local behavior at two."""

import json
from pathlib import Path
from runpy import run_path


def main():
    folder = Path(__file__).resolve().parent
    fixed_counts = run_path(str(folder / "verify-diamond-certificates.py"))[
        "successive_fixed_counts"
    ]
    expected = {
        (11, "split"): [1, 2, 1, 2, 1, 2, 1, 2, 1],
        (17, "ramified-2"): [1, 2, 1, 2, 1, 2, 1],
        (59, "ramified-3"): [1, 1, 1, 1, 1, 1],
    }
    rows = json.loads((folder / "TwoAdicThreeRecurrences.json").read_text())
    for row in rows:
        q, mode = row["base_prime"], row["mode"]
        period, s, last = row["period"], row["s"], row["last_exponent"]
        start = max(1, 2 * s)
        assert last == start + 2 * period - 1 and q % 3 == 2
        split = mode == "split"
        assert (q % 4 == 1) == (mode == "ramified-2")
        expected_levels = [(56, 1)] if split else [(14, 1), (28, 15), (28, 1), (56, 29)]
        assert [(b["level"], b["kernel"]) for b in row["blocks"]] == expected_levels
        weights = [1] if split else [4, -2, -2, 1]
        denominator = 3 if split else 12
        counts = [fixed_counts(b, 3, last, period, s) for b in row["blocks"]]
        digits = []
        for e, terms in enumerate(zip(*counts, strict=True), start=1):
            fixed = sum(w * v for w, v in zip(weights, terms, strict=True))
            fixed %= 3 ** (e + 2)
            assert fixed % (3 ** (e + 1)) == 0
            digits.append((fixed // (3 ** (e + 1)) * pow(denominator // 3, -1, 3)) % 3)
        assert digits[: start + period - 1] == expected.pop((q, mode))
        assert all(digits) and digits[start - 1 : start + period - 1] == digits[-period:]
        print(f"{mode}, q={q}, s={s}, period={period}, digits={digits[:start+period-1]}")
    assert not expected


if __name__ == "__main__":
    main()
