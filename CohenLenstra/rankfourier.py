"""Character sums of the rank orbits of square matrices over a prime field."""

from fractions import Fraction
from itertools import product
from math import prod


def marked(p, k, s):
    """Number of ordered independent k-tuples in dimension s."""
    return prod(p**s - p**i for i in range(k))


def orbit_size(p, r, k):
    return marked(p, k, r)**2 // marked(p, k, k)


def rank_character(p, r, k, s):
    """Average rank-k additive character at a map of nullity s."""
    value = Fraction()
    for i in range(k + 1):
        codim = k - i
        subspaces = marked(p, i, k) // marked(p, i, i)
        mobius = (-1)**codim * p**(codim*(codim-1)//2)
        value += subspaces * mobius * p**(r*i) * Fraction(marked(p, i, s), marked(p, i, r))
    return value / marked(p, k, r)


def energy(p, histogram):
    """Check both sides of Parseval using the frequencies within one history."""
    r = len(histogram) - 1
    size = sum(histogram)
    observed = [Fraction(h, size) for h in histogram]
    model = [Fraction(orbit_size(p, r, r-s), p**(r*r)) for s in range(r+1)]
    coeffs = [sum(observed[s]*rank_character(p, r, k, s) for s in range(r+1))
              for k in range(1, r+1)]
    lhs = sum((f-q)**2/q for f, q in zip(observed, model))
    rhs = sum(orbit_size(p, r, k)*coeffs[k-1]**2 for k in range(1, r+1))
    assert lhs == rhs
    return coeffs, lhs


def matrix_rank(entries, p, r):
    rows = [list(entries[i*r:(i+1)*r]) for i in range(r)]
    dim = 0
    for col in range(r):
        pivot = next((i for i in range(dim, r) if rows[i][col] % p), None)
        if pivot is None:
            continue
        rows[pivot], rows[dim] = rows[dim], rows[pivot]
        inverse = pow(rows[dim][col], -1, p)
        for i in range(dim+1, r):
            mult = rows[i][col]*inverse % p
            rows[i] = [(a-mult*b) % p for a, b in zip(rows[i], rows[dim])]
        dim += 1
    return dim


def exhaustive(p, r):
    counts = [[[0]*p for s in range(r+1)] for k in range(r+1)]
    for entries in product(range(p), repeat=r*r):
        k = matrix_rank(entries, p, r)
        trace = 0
        for rank in range(r+1):
            counts[k][r-rank][trace % p] += 1
            if rank < r:
                trace += entries[rank*(r+1)]
    for k in range(r+1):
        for s in range(r+1):
            bins = counts[k][s]
            assert sum(bins) == orbit_size(p, r, k) and len(set(bins[1:])) == 1
            assert Fraction(bins[0]-bins[1], sum(bins)) == rank_character(p, r, k, s)
    print(f"All {p**(r*r)} matrices passed at p={p}, dimension={r}.")


if __name__ == "__main__":
    for prime, dim in ((2, 3), (3, 3), (5, 2), (7, 2)):
        exhaustive(prime, dim)
    for prime in (2, 3, 5, 7):
        for dim in range(9):
            counts = [orbit_size(prime, dim, dim-s) for s in range(dim+1)]
            for k in range(dim+1):
                observed = Fraction(sum(n*marked(prime, k, s) for s, n in enumerate(counts)), sum(counts))
                assert observed == Fraction(marked(prime, k, dim), prime**(dim*k))
            assert energy(prime, counts)[1] == 0
            energy(prime, [2**s for s in range(dim+1)])
    print("Marked moments and both sides of Parseval passed at every tested dimension.")
