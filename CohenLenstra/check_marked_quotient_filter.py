"""Check the positive marked-quotient filter by exact rational arithmetic."""

import itertools
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_sextic_full_groups import read_table


def primary_shape(orders, p):
    out = []
    for n in orders:
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        if v:
            out.append(v)
    return tuple(out)


@cache
def injections(source, target, p):
    count = 1
    for j, b in enumerate(source):
        dimension = sum(h >= b for h in target)
        if j >= dimension:
            return 0
        possibilities = p**sum(min(b, h) for h in target)
        count *= (possibilities//p**dimension)*(p**dimension-p**j)
    return count


def brute_quotients(source, target, p):
    """Count onto maps by forming subgroups of a small target, then divide by Aut."""
    sides = [p**b for b in target]
    points = list(itertools.product(*(range(n) for n in sides)))
    choices = [[y for y in points if all(p**a*v % n == 0 for n, v in zip(sides, y))]
               for a in source]
    onto = 0
    for generators in itertools.product(*choices):
        image = {tuple(0 for _ in sides)}
        for a, y in zip(source, generators):
            image = {tuple((u+k*v) % n for u, v, n in zip(x, y, sides))
                     for x in image for k in range(p**a)}
        onto += len(image) == len(points)
    quotient, rest = divmod(onto, injections(target, target, p))
    assert rest == 0
    return quotient


def coefficients(p, d, L):
    polynomial = [Fraction(0)]*d + [Fraction(1)]
    for j in range(1, L+1):
        n = p**j
        for _ in range(2):
            output = [Fraction()]*(len(polynomial)+1)
            for i, value in enumerate(polynomial):
                output[i] -= value/(n-1)
                output[i+1] += n*value/(n-1)
            polynomial = output
    return polynomial


def measures(shape, target, p):
    kernels, rest = divmod(injections(target, shape, p), injections(target, target, p))
    assert rest == 0
    if not kernels:
        return 0, Fraction()
    level = max(target, default=0)+1
    size = p**sum(min(level, a) for a in shape)
    z = Fraction(p**sum(target), size)
    assert (z == 1) == (shape == target)
    return kernels, z


def check_target(population, target, p):
    N, d = sum(population.values()), len(target)
    constant = Fraction(p**(sum(target)*d), injections(target, target, p))
    L, scale = 0, 1
    while N*constant >= scale**2:
        L += 1
        scale *= p**L-1
    coefficients_at_level = coefficients(p, d, L)
    moments = [Fraction()] * len(coefficients_at_level)
    total = Fraction()
    for shape, multiplicity in population.items():
        n, z = measures(shape, target, p)
        if not n:
            continue
        value = n*z**d*prod(((p**j*z-1)/(p**j-1))**2 for j in range(1, L+1))
        indicator = int(shape == target)
        assert indicator <= value <= indicator + constant/scale**2
        total += multiplicity*value
        for k in range(len(moments)):
            moments[k] += multiplicity*n*z**k
    assert total == sum(c*m for c, m in zip(coefficients_at_level, moments))
    assert 0 <= total-population[target] <= N*constant/scale**2 < 1
    assert total.numerator//total.denominator == population[target]
    return L, total, N*constant/scale**2


def main():
    controls = ((), (1,), (2,), (1, 1), (2, 1))
    for p in (2, 3):
        for source, target in itertools.product(controls, repeat=2):
            n, _ = measures(source, target, p)
            assert n == brute_quotients(source, target, p)
    print("PASS 50 small quotient counts by direct enumeration of onto maps")
    kernels, z = measures((1,)*6, (1, 1), 3)
    control = kernels*z**2*prod(((3**j*z-1)/(3**j-1))**2 for j in (1, 2, 3))
    assert (kernels, z) == (11011, Fraction(1, 81))
    assert 0 < control < Fraction(27, 16*416**2)
    print("Rank-six control with a positive residual:", control)
    cases = read_table(HERE/"SexticFullGroups.tsv", False)
    for p in (3, 5, 7, 11):
        shapes = Counter(primary_shape(case.orders, p) for case in cases)
        targets = set(shapes) | {(), (1,), (2,), (1, 1), (3, 3, 3, 3)}
        for target in sorted(targets):
            L, total, bound = check_target(shapes, target, p)
            if target == (1, 1):
                print("prime", p, "C_p x C_p", "fields", shapes[target], "L", L,
                      "excess", f"{float(total-shapes[target]):.12g}",
                      "certified total error <=", str(bound))
        print("PASS all", len(targets), "target counts at prime", p)
    print("PASS integer recovery from sums of marked prime moments")


if __name__ == "__main__":
    main()
