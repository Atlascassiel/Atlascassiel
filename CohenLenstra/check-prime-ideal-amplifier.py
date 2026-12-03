"""Check the local error product and the character-sum calculation using exact integers."""

from fractions import Fraction
from itertools import combinations
from math import comb, factorial, isqrt, log, pi


def primes_through(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p) // p + 1)
    return [p for p in range(2, limit + 1) if prime[p]]


def field_mask(limit):
    squarefree = bytearray(b"\x01") * (limit + 1)
    for p in primes_through(isqrt(limit)):
        squarefree[p*p::p*p] = bytes(limit // (p*p))
    return [d for d in range(5, limit + 1)
            if (d % 4 == 3 and squarefree[d])
            or (d % 4 == 0 and d // 4 % 4 in (1, 2) and squarefree[d // 4])]


def coefficients(positive, negative):
    """Elementary symmetric sums of positive ones and negative ones, with any zeros omitted."""
    n, signed = positive + negative, positive - negative
    coeff = [1]
    for j in range(n):
        numerator = signed * coeff[j] - (n - j + 1) * (coeff[j-1] if j else 0)
        value, remainder = divmod(numerator, j + 1)
        assert not remainder
        coeff.append(value)
    return coeff


def check_amplifier():
    comparisons = lower_bounds = 0
    for n in range(1, 49):
        for neg in range(n + 1):
            signed = n - 2*neg
            for j, value in enumerate(coefficients(n-neg, neg)):
                direct = sum((-1)**i * comb(neg, i) * comb(n-neg, j-i)
                             for i in range(max(0, j-n+neg), min(j, neg)+1))
                assert value == direct
                comparisons += 1
                if j and 4*n*j <= signed*signed:
                    assert abs(value) * 2**j * factorial(j) >= abs(signed)**j
                    lower_bounds += 1
    primes = (3, 5, 7, 11, 13)
    for d in range(5, 129):
        signs = []
        for p in primes:
            z = pow(-d, (p-1)//2, p)
            signs.append(-1 if z == p-1 else z)
        actual = coefficients(signs.count(1), signs.count(-1))
        for j in range(len(actual)):
            total = 0
            for subset in combinations(signs, j):
                term = 1
                for s in subset:
                    term *= s
                total += term
            assert total == actual[j]
    print("coefficient comparisons", comparisons, "lower-bound checks", lower_bounds)


def fixed_height_errors():
    for T in (2, 3, 5, 10, 16, 31):
        gain = Fraction(1)
        for p in primes_through(T):
            split = Fraction(p, 2*(p+1))
            ramified_usable = Fraction(p, (p+1)**2)
            factor = 1 - (1 - Fraction(1, p)) * (split + ramified_usable)
            assert factor == Fraction(1, 2) + Fraction(2, (p+1)**2)
            gain *= factor
        before = 100/(2*pi*T)
        print(f"T={T} mean multiplier factor={float(gain):.9f} "
              f"rank-two absolute error in percentage points {before:.7f} -> {before*float(gain):.7f}")


def split_window(X):
    Y = int(log(X)**2)
    primes = [p for p in primes_through(Y) if 2*p > Y]
    squares = [{i*i % p for i in range(1, p)} for p in primes]
    ratio = Fraction(7, 5)
    z = Fraction(Y)
    grids = []
    while 4*z*z <= 2*X:
        primes_here = [p for p in primes_through(int(z)) if p > z/ratio and p > 2]
        grids.append([(p, {i*i % p for i in range(1, p)}) for p in primes_here])
        z *= ratio
    none = insufficient_product = failing_grid = total = 0
    for d in field_mask(2*X):
        if d <= X:
            continue
        product = 1
        for p, residues in zip(primes, squares):
            if -d % p in residues:
                product *= p
        total += 1
        none += product == 1
        insufficient_product += product*product < 2*X
        failing_grid += any(all(-d % p not in residues for p, residues in grid) for grid in grids)
    print(f"X={X} Y={Y} primes={len(primes)} fields={total} no split={none} "
          f"split product below sqrt(2X)={insufficient_product}")
    print(f"  single-prime grid intervals={len(grids)} fields missing a split prime in some interval={failing_grid}")


if __name__ == "__main__":
    check_amplifier()
    fixed_height_errors()
    for X in (4096, 65536, 262144):
        split_window(X)
