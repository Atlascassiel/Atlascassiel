"""Check the randomized sieve on full residue boxes with exact rational weights."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def check(m, k, primes, weight):
    zeros = {}
    for q in primes:
        roots = sum((pow(x, 2*m, q) - (k+2)*pow(x, m, q) + 1) % q == 0 for x in range(q))
        local = set()
        for a, b in product(range(q), repeat=2):
            u, v = pow(a, m, q), pow(b, m, q)
            if (u*u - (k+2)*u*v + v*v) % q == 0:
                local.add((a, b))
        assert len(local) == 1 + (q-1)*roots
        zeros[q] = local

    averaged = Fraction()
    for count in range(len(primes)+1):
        for chosen in combinations(primes, count):
            probability = (1-weight)**count * weight**(len(primes)-count)
            survivors = prod(q*q - (len(zeros[q]) if q in chosen else 1) for q in primes)
            averaged += probability * survivors

    modulus = prod(primes)
    histogram = [0] * (len(primes)+1)
    for a, b in product(range(modulus), repeat=2):
        if any(a % q == b % q == 0 for q in primes):
            continue
        hits = sum((a % q, b % q) in zeros[q] for q in primes)
        histogram[hits] += 1
    weighted = sum(Fraction(n)*weight**i for i, n in enumerate(histogram))
    predicted = prod(q*q - (1-weight)*len(zeros[q]) - weight for q in primes)
    assert averaged == weighted == predicted
    print(f"m={m} k={k} primes={primes} weight={weight} histogram={histogram} total={weighted}")


if __name__ == "__main__":
    check(3, 1, (7, 11, 29), Fraction(1, 3))
    check(5, 105, (17, 19), Fraction(2, 5))
    check(9, 105, (11, 13, 17), Fraction(1, 7))
