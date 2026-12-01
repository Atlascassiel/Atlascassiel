"""Check the continued-fraction digit at each principal cube against its generator."""

from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path


forms = run_path(str(Path(__file__).with_name("check-norm-squareclasses.py")))


def primitive_cube_root(d, a, b):
    """Lift the split part twice and retain the original root at ramified primes."""
    e = d % 2
    r = gcd(a, d)
    s = a // r
    z = (b - e) // 2
    u = z
    c = (e + d) // 4
    for modulus in (s*s, s**3):
        u = (u - (u*u + e*u + c)*pow(2*u+e, -1, modulus)) % modulus
    n = r*s**3
    root = (z + r * ((u-z)*pow(r, -1, s**3) % s**3)) % n
    B = 2*root + e
    assert (B*B+d) % (4*n) == 0
    return B, n


def next_digit(B, n, d):
    cap = isqrt(4*n // d)
    num, den = B, 2*n
    p0, p, q0, q = 0, 1, 1, 0
    while den:
        digit, rem = divmod(num, den)
        if digit*q + q0 > cap:
            x = B*q - 2*n*p
            assert q > 0 and x != 0 and gcd(p, q) == 1 and gcd(q, n) == 1
            assert x*x + d*q*q == 4*n
            reciprocal = Fraction(2*n, q*abs(x))
            assert reciprocal == Fraction(num, den) + Fraction(q0, q)
            assert 0 <= reciprocal - digit < 2
            assert reciprocal**2 * (d*x*x*q*q) == d*4*n*n
            return digit, abs(x), q
        p0, p = p, digit*p + p0
        q0, q = q, digit*q + q0
        num, den = den, rem
    raise AssertionError("A nonidentity cubic class cannot have a terminal approximation")


def census():
    limits = (2, 4, 8, 16)
    high = 524288
    fundamental = forms["negative_fundamentals"](high)
    totals = {t: [0, 0, 0] for t in limits}
    marks = rank_one_or_more = rank_two_or_more = 0
    example = None
    for k in range(12, 19):
        lo = 2**k
        for d, ideals in forms["marked_forms"](lo, 2*lo, fundamental).items():
            digits = []
            for a, b in ideals:
                B, n = primitive_cube_root(d, a, b)
                digit, x, v = next_digit(B, n, d)
                digits.append(digit)
                if (d, a, b) == (6583, 28, 5):
                    example = [d, a, b, B, n, x, v, digit]
            marks += len(digits)
            rank_one_or_more += 1
            rank_two_or_more += len(digits) >= 4
            for t in limits:
                removed = sum(a*a > t*t*d for a in digits)
                kept = len(digits) - removed
                missing_first = kept == 0
                missing_second = len(digits) >= 4 and kept <= 1
                assert removed >= missing_first and removed >= 3*missing_second
                counts = totals[t]
                counts[0] += removed
                counts[1] += missing_first
                counts[2] += missing_second
    assert marks == 67151 and example is not None
    print("fields, marks, rank >= 1, rank >= 2",
          [sum(fundamental[4097:]), marks, rank_one_or_more, rank_two_or_more])
    for t in limits:
        print("cutoff, removed marks, missed rank >= 1, missed rank >= 2", [t, *totals[t]])
    print("worked [d,a,b,B,n,abs(x),v,next digit]", example)
    print("PASS exact generator, complete quotient and rank cutoff at every mark")


def find_missed_fields():
    for lo, t in ((2**19, 8), (2**23, 16)):
        high = 2*lo
        fundamental = forms["negative_fundamentals"](high)
        rows = forms["marked_forms"](lo, high, fundamental)
        missed = []
        for d, ideals in sorted(rows.items()):
            if len(ideals) < 4:
                continue
            marks = []
            for a, b in sorted(ideals):
                B, n = primitive_cube_root(d, a, b)
                h, x, v = next_digit(B, n, d)
                marks.append((a, b, h, x, v))
            if sum(h*h <= t*t*d for a, b, h, x, v in marks) <= 1:
                missed.append((d, marks))
        expected_first = 787355 if t == 8 else 12966639
        assert missed[0][0] == expected_first
        print("window, cutoff, missed rank-two-or-higher fields, first witness",
              lo, high, t, len(missed), missed[0])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--find-missed-fields", action="store_true",
                        help="search two larger intervals for fixed-cutoff counterexamples")
    if parser.parse_args().find_missed_fields:
        find_missed_fields()
    else:
        census()
