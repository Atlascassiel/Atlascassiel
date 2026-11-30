"""Exact finite tests for cyclic companion traces and joint cumulant inversion."""

from collections import Counter
from cmath import exp as cexp
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, exp, factorial, gcd, isqrt, prod, sqrt


def cyclic_companions(p, orders, level):
    """Represent each surjection to a cyclic target modulo its automorphisms."""
    degree = p**level
    ranges = [range(0, degree, degree // gcd(degree, n)) for n in orders]
    seen = set()
    kernels = []
    for coeffs in product(*ranges):
        if coeffs in seen or all(c % p == 0 for c in coeffs):
            continue
        kernels.append(coeffs)
        for u in range(1, degree):
            if u % p:
                seen.add(tuple(u * c % degree for c in coeffs))
    return kernels


def trace_distribution(p, exponents, depth):
    orders = tuple(p**e for e in exponents)
    result = Counter()
    levels = range(1, depth + 1)
    companions = [cyclic_companions(p, orders, a) for a in levels]
    checks = 0
    for x in product(*(range(n) for n in orders)):
        trace = 0
        row = []
        for a in levels:
            degree = p**a
            for coeffs in companions[a - 1]:
                v = sum(c * u for c, u in zip(coeffs, x))
                trace += degree * (v % degree == 0)
                trace -= (degree // p) * (v % (degree // p) == 0)
            sizes = tuple(gcd(n, degree) for n in orders)
            in_kernel = all(u % m == 0 for u, m in zip(x, sizes))
            assert trace == prod(sizes) * in_kernel - 1
            checks += 1
            row.append(trace)
        result[tuple(row)] += 1
    return result, checks


def independent_sum(left, right):
    result = Counter()
    for x, nx in left.items():
        for y, ny in right.items():
            result[tuple(a + b for a, b in zip(x, y))] += nx * ny
    return result


@cache
def partitions(n):
    if n == 0:
        return ((),)
    result = []
    for previous in partitions(n - 1):
        result.append(previous + ((n - 1,),))
        for i, block in enumerate(previous):
            result.append(previous[:i] + (block + (n - 1,),) + previous[i + 1 :])
    return tuple(result)


def coefficient(partition):
    k = len(partition)
    return (-1)**(k - 1) * factorial(k - 1)


def audit_reconstruction(p, groups, depth, max_factors):
    distribution = Counter({(0,) * depth: 1})
    comparisons = 0
    for exponents in groups:
        group, count = trace_distribution(p, exponents, depth)
        distribution = independent_sum(distribution, group)
        comparisons += count
    denominator = sum(distribution.values())

    @cache
    def raw(levels):
        numerator = sum(n * prod(v[a - 1] for a in levels) for v, n in distribution.items())
        return Fraction(numerator, denominator)

    @cache
    def hom_sum(levels):
        if not levels:
            return len(groups)
        marks = levels + (levels[-1],)
        cumulant = Fraction(0)
        lower = Fraction(0)
        for part in partitions(len(marks)):
            blocks = [tuple(marks[i] for i in block) for block in part]
            coef = coefficient(part)
            cumulant += coef * prod(raw(block) for block in blocks)
            if len(blocks) > 1:
                surviving = tuple(sorted(a for block in blocks for a in block[:-1]))
                lower += coef * hom_sum(surviving)
        return cumulant - lower

    targets = 0
    for r in range(1, max_factors + 1):
        for levels in combinations_with_replacement(range(1, depth + 1), r):
            exact = sum(p**sum(min(e, a) for e in group for a in levels) for group in groups)
            assert hom_sum(levels) == exact, (p, levels, hom_sum(levels), exact)
            targets += 1
    return comparisons, targets


def ordinary_cumulants(dependent):
    """Four cubic companions, with either one quadratic relation or no relation."""
    aggregate = Counter()
    for signs in product((0, 1), repeat=4):
        if dependent and sum(signs) % 2:
            continue
        rotations = Counter({(0,): 1})
        for inert in signs:
            local = Counter({(0,): 3}) if inert else Counter({(2,): 1, (-1,): 2})
            rotations = independent_sum(rotations, local)
        aggregate.update(rotations)
    total = sum(aggregate.values())
    moments = [Fraction(sum(n * t**a for (t,), n in aggregate.items()), total) for a in range(9)]
    kappa = [0]
    for a in range(1, 9):
        lower = sum(comb(a - 1, k - 1) * kappa[k] * moments[a - k] for k in range(1, a))
        kappa.append(moments[a] - lower)
    return kappa[1:]


def check_prime_pool():
    """Stress the split selection with every possible exceptional quadratic sign."""
    characters = (1, 2, 4, 7)

    def splits(element, character):
        return (element & character).bit_count() % 2 == 0

    repaired = 0
    for exceptional in range(8):
        counts = {g: (1 if splits(g, exceptional) else 63) for g in range(8)}

        def fraction(char, pool):
            return Fraction(sum(n for g, n in pool.items() if splits(g, char)), sum(pool.values()))

        rare = [c for c in characters if fraction(c, counts) < Fraction(1, 4)]
        assert rare == ([exceptional] if exceptional in characters else [])
        pool = counts if not rare else {g: n for g, n in counts.items() if splits(g, rare[0])}
        repaired += bool(rare)
        assert all(fraction(c, pool) >= Fraction(1, 2) for c in characters)

        # For three draws, count the exact probability of missing any field in
        # two independent ways. The second sum never enumerates prime lists.
        missing = sum(
            prod(pool[g] for g in draws)
            for draws in product(pool, repeat=3)
            if any(all(not splits(g, c) for g in draws) for c in characters)
        )
        exact = Fraction(missing, sum(pool.values()) ** 3)
        inclusion = Fraction(0)
        for mask in range(1, 2 ** len(characters)):
            subset = [c for i, c in enumerate(characters) if mask >> i & 1]
            mass = sum(n for g, n in pool.items() if all(not splits(g, c) for c in subset))
            inclusion += (-1)**(len(subset) - 1) * Fraction(mass, sum(pool.values()))**3
        assert exact == inclusion <= sum((1 - fraction(c, pool))**3 for c in characters)
    print(f"prime-pool controls: 8 sign laws, {repaired} single-field restrictions")


def check_bounded_skew():
    ds = (-116, -327, -87, -436, -4027)
    masks = (1, 2, 4, 7, 8)
    for subset in range(1 << len(ds)):
        disc, character = 1, 0
        for i, d in enumerate(ds):
            if subset >> i & 1:
                disc *= d
                character ^= masks[i]
        assert (character == 0) == (disc > 0 and isqrt(disc)**2 == disc)

    distribution = Counter()
    for signs in range(16):
        local = Counter({(0,): 1})
        for mask, torsion in zip(masks, (3, 3, 3, 3, 9)):
            if (signs & mask).bit_count() % 2:
                block = Counter({(0,): torsion})
            else:
                block = Counter({(torsion - 1,): 1, (-1,): torsion - 1})
            local = independent_sum(local, block)
        distribution.update(local)
    total = sum(distribution.values())
    moments = [Fraction(sum(n * t**k for (t,), n in distribution.items()), total) for k in (1, 2, 3)]
    assert moments == [0, 8, 32]

    # Independent repetitions of the finite model test the Fourier coefficient.
    # They are a probability control, separate from the actual prime-pool census.
    expected = -exp(-0.5) * 4 / 6
    errors = []
    for repetitions in (256, 4096, 65536):
        scale = sqrt(8 * repetitions)
        phi = sum(n * cexp(1j * t / scale) for (t,), n in distribution.items()) / total
        measured = scale * (phi**repetitions).imag
        errors.append(abs(measured - expected))
    assert errors[2] < errors[1] < errors[0] and errors[2] < 0.00002, errors
    print(f"bounded sine control: moments {list(map(int, moments))}, final error {errors[-1]:.8f}")
    for a, coefficient in ((0, 1), (Fraction(1, 48), 2), (Fraction(1, 24), 3)):
        masses = (Fraction(1, 2) + 3 * a, Fraction(1, 2) - 4 * a, a)
        values = (1, 3, 9)
        assert sum(masses) == 1 and sum(w * t for w, t in zip(masses, values)) == 2
        third = sum(w * (t - 1) * (t - 2) for w, t in zip(masses, values)) / 2
        assert 2 * third == coefficient


if __name__ == "__main__":
    suites = [
        (3, [(), (1,), (1, 1), (2, 1), (3,)], 3, 6),
        (5, [(), (1, 1), (2,), (2, 1)], 2, 6),
        (7, [(), (1,), (2,), (1, 1)], 2, 6),
    ]
    for suite in suites:
        counts = audit_reconstruction(*suite)
        print(f"p={suite[0]}: {counts[0]} quotient-trace checks, {counts[1]} target sums recovered")
    independent = ordinary_cumulants(False)
    dependent = ordinary_cumulants(True)
    assert independent[:7] == dependent[:7]
    correction = dependent[7] - independent[7]
    assert correction == 2520
    field_product = prod([-116, -327, -87, -436])
    assert isqrt(field_product)**2 == field_product
    print(f"dependent-sign control: orders 1 to 7 agree, order 8 differs by {correction}")
    check_prime_pool()
    check_bounded_skew()
