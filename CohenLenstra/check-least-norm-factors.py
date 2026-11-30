"""Exhaust the coefficient residues used in the least-norm prime factor estimate."""

from collections import Counter


def local_counts(prime):
    modulus = prime**2
    triples = Counter()
    for a in range(modulus):
        for b in range(modulus):
            for c in range(modulus):
                leading = b * b - a * c
                if leading % prime == 0 and leading % modulus != 0:
                    triples[a % prime, b % prime, c % prime] += 1

    counts = Counter()
    for (a, b, c), multiplicity in triples.items():
        for d in range(prime):
            middle = b * c - a * d
            if middle % prime == 0:
                continue
            assert a % prime != 0
            roots = sum(
                ((a * t + 3 * b) * t * t + 3 * c * t + d) % prime == 0
                for t in range(prime)
            )
            local_cube = pow(a * middle, (prime - 1) // 3, prime) == 1
            predicted = 1 if prime % 3 == 2 else 3 if local_cube else 0
            assert roots == predicted
            # The unused second digit of d can take every value.
            counts[roots] += prime * multiplicity

    total = prime**4 * (prime - 1) ** 3
    assert sum(counts.values()) == total
    expected = (0, total, 0) if prime % 3 == 2 else (total // 3, 0, 2 * total // 3)
    actual = (counts[3], counts[1], counts[0])
    assert actual == expected
    print(f"q={prime}, residue tuples={prime**8}, good={total}, split/mixed/inert={actual}")


if __name__ == "__main__":
    for prime in (5, 7, 11, 13):
        local_counts(prime)
