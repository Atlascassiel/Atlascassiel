"""Exact arithmetic for the rank reconstruction bound. Uses Python's standard library."""

from fractions import Fraction as F
from itertools import product
from math import prod


def rank_ratio(p, r):
    return F(p, (p ** (r + 1) - 1) ** 2)


def zero_mass_interval(p, terms=28):
    upper = prod(1 - F(1, p**j) for j in range(1, terms + 1))
    return upper * (1 - F(1, (p - 1) * p**terms)), upper


def measure(p, counts):
    total = sum(counts)
    source = [F(n, total) for n in counts] + [F(0)]
    model_lower, model_upper = zero_mass_interval(p)
    relative = F(1)
    lower = upper = prefix = F(0)
    cubic, marked, defects = [], [], []
    for r in range(len(counts)):
        assert source[r] / relative == source[0] + prefix
        q = p ** (r + 1)
        observed = (q - 1) * source[r + 1]
        uniform = F(p, q) * source[r] + (1 - F(1, q)) * source[r + 1]
        error = observed - uniform
        next_relative = relative * rank_ratio(p, r)
        innovation = F(q, (q - 1) ** 2) * error
        assert innovation == source[r + 1] - rank_ratio(p, r) * source[r]
        prefix += innovation / next_relative
        lower += max(0, source[r] - model_upper * relative)
        upper += max(0, source[r] - model_lower * relative)
        cubic.append(observed)
        marked.append(uniform)
        defects.append(error)
        relative = next_relative
    assert source[0] + prefix == 0
    mass = sum(cubic)
    assert sum(marked) == 1
    assert mass == sum((p**r - 1) * source[r] for r in range(len(counts)))
    assert sum(defects) == mass - 1
    assert sum((p**r - 1) * u for r, u in enumerate(marked)) == mass / p
    error_norm = sum(map(abs, defects))
    for cutoff_rank in range(1, len(counts) + 1):
        missing = sum(max(0, -e) for e in defects[:cutoff_rank])
        tail_bound = mass / (p * (p**cutoff_rank - 1))
        assert error_norm <= mass - 1 + 2 * (missing + tail_bound)
    bound = (1 - model_lower) * error_norm
    if counts[0] != total:
        assert upper <= (1 - model_upper) * error_norm
    else:
        assert lower == 1 - model_upper and upper == bound and error_norm == 1
    normalized_tv = (sum(abs(c / mass - u) for c, u in zip(cubic, marked)) / 2
                     if mass else None)
    return mass, normalized_tv, lower, upper, bound


def main():
    cases = 0
    for p in (3, 5, 7):
        for counts in product(range(4), repeat=4):
            if sum(counts):
                measure(p, counts)
                cases += 1
    print("Finite laws validated:", cases)
    # The last row is Mosunov's rank-summary table, consistent with
    # Mosunov and Jacobson Tables 7--9. Rank-two shape rows differ by 10.
    samples = [(10000, [2002, 1034, 7]), (40000, [7733, 4357, 70]),
               (2**40, [188414187788, 139513153577, 6260628955, 23481723, 6627])]
    for cutoff, counts in samples:
        mass, discrepancy, lower, upper, bound = measure(3, counts)
        assert discrepancy is not None and upper - lower < F(1, 10**12)
        print(f"X={cutoff} fields={sum(counts)} doubled cubic mass={mass}")
        print(f"cubic-to-uniform TV={float(discrepancy):.10f} "
              f"rank TV={float((lower + upper) / 2):.10f} "
              f"certified upper bound<{(bound*10**9).__ceil__()/10**9:.9f}")
    print("PASS: exact recurrence, rank reconstruction and total variation bounds")


if __name__ == "__main__":
    main()
