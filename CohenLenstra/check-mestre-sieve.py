"""Reconstruct the decic over Q and verify irreducibility and the sieve's local counts."""

from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from pathlib import Path
from runpy import run_path


def primitive_decic():
    specialize = run_path(str(Path(__file__).with_name("check-five-class-certificate.py")))["specialize"]
    differences = [specialize(Fraction(j))[0] for j in range(11)]
    coefficients, basis = [Fraction(0)] * 11, [Fraction(1)]
    for j in range(11):
        for index, entry in enumerate(basis):
            coefficients[index] += differences[0] * entry
        differences = [b - a for a, b in zip(differences, differences[1:])]
        following = [Fraction(0)] * (len(basis) + 1)
        for index, entry in enumerate(basis):
            following[index] -= j * entry / (j + 1)
            following[index + 1] += entry / (j + 1)
        basis = following
    for s in (Fraction(12), Fraction(-1, 2), Fraction(10, 1331)):
        assert sum(coef * s**i for i, coef in enumerate(coefficients)) == specialize(s)[0]
    denominator = lcm(*(x.denominator for x in coefficients))
    integers = [int(denominator * x) for x in coefficients]
    content = reduce(gcd, integers)
    return [x // content for x in integers]


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def remainder(left, right, p):
    result = trim([x % p for x in left])
    while len(result) >= len(right):
        offset = len(result) - len(right)
        multiple = result[-1] * pow(right[-1], -1, p)
        for i, coefficient in enumerate(right):
            result[offset + i] = (result[offset + i] - multiple * coefficient) % p
        trim(result)
    return result


def product_mod(a, b, modulus, p):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return remainder(result, modulus, p)


def power_mod(base, exponent, modulus, p):
    result = [1]
    while exponent:
        if exponent % 2:
            result = product_mod(result, base, modulus, p)
        base = product_mod(base, base, modulus, p)
        exponent //= 2
    return result


def irreducibility(coefficients):
    p = 103
    modulus = [x % p for x in coefficients]
    assert modulus == [73, 8, 49, 29, 101, 73, 6, 59, 5, 35, 38]
    x, frobenius = [0, 1], [0, 1]
    for j in range(1, 11):
        frobenius = power_mod(frobenius, p, modulus, p)
        if j in (2, 5):
            difference = frobenius.copy() + [0, 0]
            difference[1] = (difference[1] - 1) % p
            a, b = modulus, trim(difference)
            while b:
                a, b = b, remainder(a, b, p)
            assert len(a) == 1
    assert frobenius == x


def homogeneous(coefficients, a, b, q):
    terms = (c * pow(a, i, q) * pow(b, 10 - i, q) for i, c in enumerate(coefficients))
    return sum(terms) % q


def local_counts(coefficients):
    tested = []
    for q in (13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73):
        if not coefficients[-1] % q:
            continue
        roots = sum(homogeneous(coefficients, a, 1, q) == 0 for a in range(q))
        expected = 1 + (q - 1) * roots
        for k in (1, 3):
            actual = sum(homogeneous(coefficients, a, 1331 * e**k, q) == 0
                         for e in range(q) for a in range(q))
            assert actual == expected
        tested.append((q, roots, expected))
    assert len(tested) >= 10
    print("Prime, roots and pair counts for both powers:", tested)


if __name__ == "__main__":
    coefficients = primitive_decic()
    irreducibility(coefficients)
    local_counts(coefficients)
    print("Independent degree-ten irreducibility and homogeneous local density checks passed.")
