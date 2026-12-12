"""Finite checks for ShortSlopeLists.md. Only integer and rational arithmetic."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json

if not __debug__:
    raise SystemExit("Run without -O")


def convolution(left, right, p):
    out = Counter()
    for u, x in left.items():
        for v, y in right.items():
            out[u*v % p] += x*y
    return out


def power_count(p, h, r):
    weights = Counter(range(1, h+1))
    products = Counter({1: 1})
    for _ in range(r):
        products = convolution(products, weights, p)
    assert sum(products.values()) == h**r
    moment = (p-1)*sum(x*x for x in products.values())-h**(2*r)
    # Independent evaluation as the trace of (T*T)^r off the constants.
    ratios = Counter(i*pow(j, -1, p) % p for i, j in product(weights, repeat=2))
    trace = Counter({1: 1})
    for _ in range(r):
        trace = convolution(trace, ratios, p)
    assert (p-1)*trace[1]-h**(2*r) == moment
    assert 0 <= moment <= (p-2)*h**(2*r)
    if h**r <= 100000:
        direct = Counter()
        for row in product(weights, repeat=r):
            v = 1
            for a in row:
                v = v*a % p
            direct[v] += 1
        assert direct == products
    return Fraction(moment, h**(2*r))


def raw_counts(p):
    # Keep (1,1,1) at d=7. At p use h=1 and slope index j=l^3.
    # The finite weight is 1 inside a box, except at the integer origin.
    radius = 1
    while (radius+1)**3 <= (7*p)**2:
        radius += 1
    bucket = [[] for _ in range(7)]
    for x in range(-radius, radius+1):
        bucket[x % 7].append(x)
    by_index = Counter()
    at_zero = 0
    units = list(range(1, p))
    for group in bucket:
        for x, y, z in product(group, repeat=3):
            if x == y == z == 0:
                continue
            if not x % p:
                if y % p == z % p == 0:
                    at_zero += 1
            elif (y*z-x*x) % p == 0:
                l = y*pow(x, -1, p) % p
                by_index[pow(l, 3, p)] += 1
    # Independently count each line by fixing the first coordinate.
    for l in units:
        total = 0
        for group in bucket:
            residues = Counter(x % p for x in group)
            total += sum(residues[l*x % p]*residues[x*pow(l, -1, p) % p] for x in group)
        assert total-1 == by_index[pow(l, 3, p)]+at_zero
    return by_index, at_zero


def list_test(p, h, values, moment, r):
    units = range(1, p)
    actual = values[1]
    sums = []
    skipped = 0
    for a in units:
        row = [(1+n*a) % p for n in range(h+1)]
        assert row.count(1) == 1 and len(set(row)) == h+1
        assert (0 in row) == (-pow(a, -1, p) % p <= h)
        skipped += int(0 in row)
        block = sum(values[j] for j in row[1:])
        sums.append(block)
        full = Fraction(sum(values[j] for j in row if j), len(row)-row.count(0))
        test = Fraction(actual+block, h+(0 not in row))
        assert full == test
    assert skipped == h
    assert sum(sums) == h*(sum(values.values())-actual)
    # Certify the operator bound via the r-th power of the variance ratio.
    seq = [values[(1+a) % p] for a in units]

    def variance(xs):
        return (p-1)*sum(x*x for x in xs)-sum(xs)**2

    before = variance(seq)
    after = variance(sums)
    assert after**r <= moment*(h*h*before)**r
    return dict(skipped=skipped, raw_min=min(sums), raw_max=max(sums),
                variance_ratio=str(Fraction(after, h*h*before) if before else 0))


def checks():
    examples = {}
    counters = Counter()
    for p in (5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107):
        counts, at_zero = raw_counts(p)
        counters['lines'] += p-1
        for h in sorted({2, p//3, p//2}):
            r = 4
            moment = power_count(p, h, r)
            sample = list_test(p, h, counts, moment, r)
            for values in [Counter({1: p**2}), Counter({p-1: p**2}),
                           Counter({j: min(counts[j], 2) for j in range(1, p)})]:
                list_test(p, h, values, moment, r)
            counters['list_checks'] += 4*(p-1)
            counters['skip_zero'] += 4*h
            counters['product_moments'] += 1
            if p in (11, 47, 107) and h == p//3:
                examples[str(p)] = dict(h=h, common_origin=at_zero, at_one=counts[1],
                                        mean=str(Fraction(sum(counts.values()), p-1)),
                                        trace_ratio=str(moment), **sample)
    return dict(counts=counters, examples=examples)


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2, sort_keys=True))
