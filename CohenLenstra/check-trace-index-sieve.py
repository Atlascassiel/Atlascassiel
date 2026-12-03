"""Check the trace-index sieve with integer arithmetic and independent residue counts."""

from collections import Counter
from fractions import Fraction
from itertools import product


def quartic(m, n, h):
    norm = m*m - m*n + n*n
    trace = 2*m**3 - 3*m*m*n - 3*m*n*n + 2*n**3
    return norm**2 - 4*h*trace + 18*h*h*norm - 27*h**4


def check_local_counts():
    pairs_checked = 0
    for q in (5, 7, 11, 13, 17, 19):
        chi = 1 if q % 3 == 1 else -1
        modulus = q*q
        for h in (1, 8, q**3):
            hits = sum(quartic(m, n, h) % modulus == 0
                       for m in range(modulus) for n in range(modulus))
            if h % q:
                expected = 4*q*q - (chi+3)*q
            else:
                lines = 2*q-1 if chi == 1 else 1
                expected = lines*q*q
            assert hits == expected, (q, h, hits, expected)
            pairs_checked += modulus**2
        for n in range(q):
            if n in (0, 3, q-3):
                continue
            roots = [m for m in range(q) if quartic(m, n, 1) % q == 0]
            for m in roots:
                lifts = sum(quartic(m+q*i, n, 1) % modulus == 0 for i in range(q))
                assert lifts == 1
    return pairs_checked


def check_prime_power_cover():
    cases = 0
    primitive_cases = 0
    for p, max_exponent in ((2, 10), (3, 7), (5, 5), (7, 4)):
        for k in range(1, max_exponent+1):
            modulus = p**k
            cover_modulus = p**((k+3)//4)
            for n, h in product((0, 1, 3, -3, p), (1, p**3)):
                classes = {m % cover_modulus for m in range(modulus)
                           if quartic(m, n, h) % modulus == 0}
                assert len(classes) <= 4, (p, k, n, h, classes)
                cases += 1
                if p >= 5:
                    finer_modulus = p**((k+2)//3)
                    finer = {m % finer_modulus for m in range(modulus)
                             if (m % p or n % p or h % p) and quartic(m, n, h) % modulus == 0}
                    assert len(finer) <= 4, (p, k, n, h, finer)
                    primitive_cases += 1
    return cases, primitive_cases


def divisor_case(factors, root_degree):
    index = 1
    for prime, exponent in factors.items():
        index *= prime**exponent
    upper = 1 << (index-1).bit_length()
    if any(p > 3 and p**root_degree > upper for p in factors):
        return "large prime"
    divisor = 1
    for p in sorted(factors):
        if p <= 3:
            continue
        divisor *= p
        if divisor**root_degree >= upper:
            # Each of the last prime and the preceding product is at most the threshold.
            assert divisor**root_degree <= upper**2
            return "squarefree divisor"
    cube_root = 1
    for p, e in factors.items():
        cube_root *= p**(e//3)
    assert index % cube_root**3 == 0
    assert (36*cube_root**3)**root_degree*upper**2 >= index**root_degree
    return "cube divisor"


def check_divisor_cases(root_degree):
    counts = Counter()
    for powers in product((0, 1, 2, 3, 5, 8, 13), repeat=4):
        factors = {p: e for p, e in zip((2, 3, 5, 7), powers) if e}
        counts[divisor_case(factors, root_degree)] += 1
    assert len(counts) == 3
    return dict(counts)


if __name__ == "__main__":
    pairs = check_local_counts()
    covers, primitive_covers = check_prime_power_cover()
    cases = check_divisor_cases(8)
    endpoint_cases = check_divisor_cases(5)
    cutoff = Fraction(2, 5)
    assert Fraction(7, 12) + Fraction(25, 24)*cutoff == 1
    assert Fraction(1, 3) + Fraction(5, 3)*cutoff == 1
    assert Fraction(7, 12) + Fraction(25, 24)*Fraction(2, 25) == Fraction(2, 3)
    assert Fraction(7, 12) + Fraction(29, 30)*cutoff == Fraction(97, 100)
    print(f"Both local formulas agreed on {pairs:,} trace pairs at six primes.")
    print(f"The four-class cover held in {covers} prime-power cases.")
    print(f"The stronger primitive cover held in {primitive_covers} cases above 3.")
    print(f"All divisor choices checked: {cases}. Both exponents meet at 2/5.")
    print(f"Endpoint divisor choices checked: {endpoint_cases}. First exponent at 2/5 is 97/100.")
