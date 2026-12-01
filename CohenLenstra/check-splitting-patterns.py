"""Check splitting-pattern counts using the output of check-splitting-patterns.gp."""

import argparse
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product, zip_longest
from math import exp, isqrt, log, perm
from pathlib import Path
from random import Random
from statistics import mean


def primes_between(lo, hi):
    sieve = bytearray([1]) * (hi + 1)
    sieve[:2] = b"\x00\x00"
    for d in range(2, isqrt(hi) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes((hi - d*d)//d + 1)
    return [p for p in range(lo + 1, hi + 1) if sieve[p]]


def fundamental_discriminants(bound):
    squarefree = bytearray([1]) * (bound + 1)
    for d in range(2, isqrt(bound) + 1):
        square = d*d
        squarefree[square::square] = bytes(bound//square)
    return {-n for n in range(1, bound + 1)
            if (squarefree[n] and -n % 4 == 1) or
            (n % 4 == 0 and squarefree[n//4] and -(n//4) % 4 in (2, 3))}


def read_census(path):
    fields, cubics = {}, []
    reference = complete = None
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        parts = line.split("|")
        if parts[0] == "PRIMES":
            reference = int(parts[1]), tuple(literal_eval(parts[2]))
        elif parts[0] == "FIELD":
            d, h = int(parts[1]), int(parts[2])
            shape = tuple(literal_eval(parts[3]))
            assert d not in fields and all(e > 0 for e in shape)
            assert shape == tuple(sorted(shape, reverse=True))
            assert h % 3**sum(shape) == 0 and h % 3**(sum(shape) + 1) != 0
            fields[d] = shape
        elif parts[0] == "CUBIC":
            cubics.append((int(parts[1]), int(parts[2])))
        elif parts[0] == "COMPLETE":
            complete = tuple(map(int, parts[1:]))
        elif line.strip():
            raise ValueError(f"Unrecognized census record: {parts[0]}")
    assert complete is not None and reference is not None
    assert complete[:3] == (reference[0], len(fields), len(cubics))
    assert complete[3] == sum(bool(s) for s in fields.values())
    bound, probes = reference
    assert set(fields) == fundamental_discriminants(bound)
    assert probes == tuple(primes_between(bound, 2*bound)[:len(fields).bit_length()-1])
    multiplicities = Counter(d for d, _ in cubics)
    assert multiplicities.keys() <= fields.keys()
    assert all(multiplicities[d] == (3**len(s)-1)//2 for d, s in fields.items())
    for d, word in cubics:
        estimate = sum((pow(d, (q-1)//2, q) == 1) << i for i, q in enumerate(reference[1]))
        assert word == estimate
    return fields, multiplicities, reference


def partitions(total, upper=None):
    if total == 0:
        yield ()
        return
    for first in range(min(total, upper or total), 0, -1):
        for parts in partitions(total-first, first):
            yield (first,) + parts


def quotient_exists(source, target):
    return all(a >= b for a, b in zip_longest(source, target, fillvalue=0))


def surjections(source, target, p):
    def torsion(j):
        return p**sum(min(e, j) for e in source)
    result = 1
    for i, degree in enumerate(target):
        result *= max(0, torsion(degree) - p**i * torsion(degree-1))
    return result


def corner_expansion(shape):
    padded = shape + (0,)
    corners = [i for i, v in enumerate(padded) if i == 0 or v < padded[i-1]]
    for size in range(len(corners) + 1):
        for subset in combinations(corners, size):
            raised = tuple(v + int(i in subset) for i, v in enumerate(padded))
            yield tuple(v for v in raised if v), (-1)**size


def check_corners():
    shapes = [s for n in range(11) for s in partitions(n)]
    targets = [s for n in range(7) for s in partitions(n)]
    cases = 0
    for target in targets:
        expansion = list(corner_expansion(target))
        assert len({shape for shape, _ in expansion}) == len(expansion)
        for source in shapes:
            value = 0
            for shape, sign in expansion:
                assert shape == tuple(sorted(shape, reverse=True))
                has = quotient_exists(source, shape)
                assert has == (surjections(source, shape, 3) > 0)
                value += sign * has
            assert value == int(source == target)
            cases += 1
    return cases


def check_character_expansion(primes):
    cases = 0
    for ds in [(-4, -8, -20, -40), (-3, -4, -7, -8), (-8, -15, -24)]:
        width = len(ds)
        signs = [[1 if pow(d, (q-1)//2, q) == 1 else -1 for d in ds] for q in primes]
        exact = Counter(tuple(row) for row in signs)
        traces = {}
        for m in range(1 << width):
            indexes = [j for j in range(width) if m >> j & 1]
            value = 1
            for j in indexes:
                value *= ds[j]
            traces[m] = sum(1 if pow(value, (q-1)//2, q) == 1 else -1 for q in primes)
        for word in product((-1, 1), repeat=width):
            total = 0
            for m, trace in traces.items():
                sign = 1
                for j in range(width):
                    if m >> j & 1:
                        sign *= word[j]
                total += sign * trace
            assert total == (1 << width) * exact[word]
            cases += 1
    return cases


def compound_small(mass, bins):
    jumps = Counter(mass)
    answer = [exp(-sum(count for w, count in jumps.items() if w)/bins)]
    for j in range(1, 5):
        answer.append(sum(w*count*answer[j-w] for w, count in jumps.items() if 0 < w <= j)/(bins*j))
    return answer


def check_balanced_word_counts():
    size = 5
    cases = 0
    for k in range(5):
        for plus in sorted({k//2, k-k//2}):
            word = (True,)*plus + (False,)*(k-plus)
            for splits in range(size+1):
                independent = product(range(size), repeat=k)
                distinct = permutations(range(size), k)
                for draws, expected in [(independent, splits**plus * (size-splits)**(k-plus)),
                                        (distinct, perm(splits, plus)*perm(size-splits, k-plus))]:
                    matched = sum(tuple(q < splits for q in row) == word for row in draws)
                    assert matched == expected
                    cases += 1
    return cases


def exact_balanced_mean(fields, multiplicities, bound):
    """Sum the exact word probabilities for every cubic and every probe prime."""
    nfields = sum(-d <= bound for d in fields)
    k = nfields.bit_length()-1
    width = k//2
    ds = [d for d in multiplicities if -d <= bound]
    primes = primes_between(bound, 2*bound)
    total = len(primes)
    split = [0]*len(ds)
    for q in primes:
        column = splitting_columns(ds, (q,))[q]
        assert 2 not in column
        split = [a + bit for a, bit in zip(split, column)]
    weights = [multiplicities[d] for d in ds]
    numerators = [sum(m*a**h * (total-a)**(k-h) for m, a in zip(weights, split))
                  for h in (width, k-width)]
    low, high = (Fraction(n, total**k) for n in numerators)
    average = (low+high)/2
    paired = sum(m*(a*(total-a))**width for m, a in zip(weights, split))
    assert average == Fraction(paired, total**(2*width) * 2**(k % 2))
    reference = Fraction(sum(weights), 2**k)
    loss_bound = Fraction(width * sum(m*(2*a-total)**2 for m, a in zip(weights, split)),
                          2**k * total**2)
    assert 0 <= reference-average <= loss_bound
    distinct = [Fraction(sum(m*perm(a, h)*perm(total-a, k-h) for m, a in zip(weights, split)),
                         perm(total, k)) for h in (width, k-width)]
    print(f"Exact balanced-word cubic means X={bound} probe primes={total}")
    print(f"  {width} plus={float(low):.10f} {k-width} plus={float(high):.10f} "
          f"paired={float(average):.10f} census mean={reference} ({float(reference):.10f})")
    print(f"  exact nonnegative paired loss={float(reference-average):.10f} "
          f"quadratic upper bound={float(loss_bound):.10f}")
    print(f"  distinct primes: {width} plus={float(distinct[0]):.10f} "
          f"{k-width} plus={float(distinct[1]):.10f}")


def splitting_columns(ds, primes):
    columns = {}
    for q in primes:
        squares = bytearray(q)
        for j in range(1, (q+1)//2):
            squares[j*j % q] = 1
        squares[0] = 2
        columns[q] = bytes(squares[d % q] for d in ds)
    return columns


def experiment(fields, multiplicities, bound, trials, *, probe_floor=None):
    ds = [d for d in fields if -d <= bound]
    k = len(ds).bit_length()-1
    bins = 1 << k
    scale = len(ds)/bins
    low = bound if probe_floor is None else probe_floor
    primes = primes_between(low, 2*low)
    rng = Random(9173 + bound)
    if probe_floor is None:
        lists = [rng.choices(primes, k=k) for _ in range(trials)]
    else:
        lists = [rng.sample(primes, k) for _ in range(trials)]
    columns = splitting_columns(ds, sorted({q for qs in lists for q in qs}))
    jumps = [multiplicities[d] for d in ds]
    targets = [(), (1,), (2,), (1, 1), (2, 1)]
    qualifying = [[i for i, d in enumerate(ds) if quotient_exists(fields[d], s)] for s in targets]
    balanced = [w for w in range(bins) if w.bit_count() == k//2]
    empirical, estimates, balanced_void, quadratic_void = [], [], [], []
    ramified = []
    for qs in lists:
        words = [0]*len(ds)
        for q in qs:
            words = [2*w + bit if w >= 0 and bit != 2 else -1 for w, bit in zip(words, columns[q])]
        counts = [0]*bins
        for w, m in zip(words, jumps):
            if w >= 0:
                counts[w] += m
        ramified.append(words.count(-1))
        histogram = Counter(counts)
        assert sum(counts) == sum(m for w, m in zip(words, jumps) if w >= 0)
        assert sum(histogram.values()) == bins
        empirical.append([histogram[j]/bins for j in range(5)])
        balanced_void.append(sum(counts[w] == 0 for w in balanced)/len(balanced))
        empty = {s: 1 - len({words[i] for i in ids if words[i] >= 0})/bins
                 for s, ids in zip(targets, qualifying)}
        quadratic_void.append(empty[()])
        assert empty[(1,)] == histogram[0]/bins and min(empty.values()) > 0
        def estimate(shape):
            return -sum(sign*log(empty[h]) for h, sign in corner_expansion(shape))/scale
        estimates.append((1+log(empty[(1,)])/scale, estimate((1,))))
    baseline = compound_small(jumps, bins)
    obs = [mean(row[j] for row in empirical) for j in range(5)]
    def freq(shape):
        return Fraction(sum(fields[d] == shape for d in ds), len(ds))
    print(f"X={bound} fields={len(ds)} cubics={sum(jumps)} k={k} patterns={bins} lists={trials}")
    mode = "with replacement" if probe_floor is None else "without replacement"
    print(f"  probe primes ({low},{2*low}] {mode}, mean ramified fields={mean(ramified):.3f}")
    print("  counts 0..4, observed", *(f"{v:.7f}" for v in obs))
    print("  compound prediction  ", *(f"{v:.7f}" for v in baseline))
    print(f"  balanced patterns per list={len(balanced)} empty fraction={mean(balanced_void):.7f}")
    print(f"  all quadratic fields, empty fraction={mean(quadratic_void):.7f} prediction={exp(-scale):.7f}")
    for j, target in enumerate([(), (1,)]):
        samples = [row[j] for row in estimates]
        print(f"  {target!s} exact={freq(target)} ({float(freq(target)):.7f}) "
              f"mean estimate={mean(samples):.7f} mean absolute error={mean(abs(s-float(freq(target))) for s in samples):.7f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("--trials", type=int, default=96)
    args = parser.parse_args()
    assert args.trials > 0
    data, cubics, reference = read_census(args.rows)
    print("Cubic signs independently verified", sum(cubics.values())*len(reference[1]))
    print("Partition indicator cases", check_corners())
    print("Exact joint character identities", check_character_expansion(reference[1]))
    print("Balanced-word counts by direct enumeration", check_balanced_word_counts())
    for cutoff in sorted({min(10000, reference[0]), reference[0]}):
        experiment(data, cubics, cutoff, args.trials)
        exact_balanced_mean(data, cubics, cutoff)
    experiment(data, cubics, reference[0], args.trials, probe_floor=isqrt(reference[0]))
