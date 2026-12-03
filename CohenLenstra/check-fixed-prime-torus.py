"""Independent finite-field certificates using only Python's standard library."""

from collections import Counter
from cmath import exp
from itertools import permutations, product
from math import gcd, isqrt, pi


def trim(coefficients, prime):
    result = [value % prime for value in coefficients]
    while result and result[-1] == 0:
        result.pop()
    return result


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def remainder(polynomial, divisor, prime):
    result = trim(polynomial, prime)
    inverse = pow(divisor[-1], -1, prime)
    while len(result) >= len(divisor):
        offset = len(result) - len(divisor)
        factor = result[-1] * inverse % prime
        for i, value in enumerate(divisor):
            result[offset + i] -= factor * value
        result = trim(result, prime)
    return result


def gcd_degree(first, second, prime):
    while second:
        first, second = second, remainder(first, second, prime)
    return len(first) - 1


def power_mod(base, exponent, modulus, prime):
    answer = [1]
    while exponent:
        if exponent % 2:
            answer = remainder(multiply(answer, base), modulus, prime)
        exponent //= 2
        if exponent:
            base = remainder(multiply(base, base), modulus, prime)
    return answer


def splitting_matches(polynomial, prime, pattern):
    f = trim(polynomial, prime)
    if len(f) != sum(pattern) + 1:
        return False
    derivative = trim([i * f[i] for i in range(1, len(f))], prime)
    if gcd_degree(f, derivative, prime):
        return False
    # The gcd with X^(q^k)-X counts all roots in F_(q^k).
    x_power = [0, 1]
    for k in range(1, max(pattern) + 1):
        x_power = power_mod(x_power, prime, f, prime)
        difference = x_power + [0] * max(0, 2 - len(x_power))
        difference[1] -= 1
        expected = sum(degree for degree in pattern if k % degree == 0)
        if gcd_degree(f, trim(difference, prime), prime) != expected:
            return False
    return True


def polynomials(a):
    u, v = [0, -9, 0, 1], [-3, 0, 3]
    cubic = [3 * (a + 1), 27, a - 3, 9]
    nonic = [0] * 10
    for k, coefficient in enumerate(cubic):
        term = [1]
        for factor in [u] * k + [v] * (3 - k):
            term = multiply(term, factor)
        for j, value in enumerate(term):
            nonic[j] += coefficient * value
    return cubic, nonic


def primes_through(bound):
    return [q for q in range(2, bound + 1)
            if all(q % d for d in range(2, isqrt(q) + 1))]


def check_primes():
    quartic = [63396, 5832, 504, -8, 1]
    assert splitting_matches(quartic, 11, [4])
    cubic, nonic = polynomials(55)
    assert splitting_matches(cubic, 17, [3])
    assert splitting_matches(cubic, 53, [1, 1, 1])
    assert splitting_matches(nonic, 53, [1, 1, 1, 3, 3])
    assert splitting_matches(nonic, 5, [3, 6])
    witnesses = {}
    for q in primes_through(2500):
        if q < 5:
            continue
        for a in range(q):
            if (q, a) in {(5, 1), (7, 2)}:
                continue
            if splitting_matches(polynomials(a)[1], q, [3, 6]):
                witnesses[q] = a
                break
        else:
            raise AssertionError(f"Missing local witness at {q}")
    assert len(witnesses) == 365
    largest = max(witnesses, key=witnesses.get)
    assert (largest, witnesses[largest]) == (431, 15)
    print(f"{len(witnesses)} primes passed; largest least residue 15 at 431")


def check_group():
    cycle_types = Counter()
    for shifts in product(range(3), repeat=3):
        if sum(shifts) % 3:
            continue
        for perm in permutations(range(3)):
            unseen = set(product(range(3), repeat=2))
            lengths = []
            while unseen:
                point = next(iter(unseen))
                length = 0
                while point in unseen:
                    unseen.remove(point)
                    block, index = point
                    point = (perm[block], (index + shifts[block]) % 3)
                    length += 1
                lengths.append(length)
            cycle_types[tuple(sorted(lengths))] += 1
    assert cycle_types == {
        (1,) * 9: 1, (1, 1, 1, 3, 3): 6, (3, 3, 3): 20,
        (1, 1, 1, 2, 2, 2): 9, (3, 6): 18,
    }
    print("54 permutations checked; 18 have cycle lengths 3 and 6")


def check_sieve():
    for q in primes_through(71):
        if q < 5:
            continue
        def form(m, n):
            return m**4 - 8*m**3*n + 504*m**2*n**2 + 5832*m*n**3 + 63396*n**4
        roots = sum(form(a, 1) % q == 0 for a in range(q))
        pairs = sum(form(m, e**3) % q == 0 for m, e in product(range(q), repeat=2))
        assert pairs == (q - 1) * roots + 1
    print("quartic sieve residue counts agreed at the 18 primes from 5 through 71")


def check_local_counts():
    residues = {}
    for q in (11, 13, 23, 31, 43, 53, 101, 257):
        good = {a for a in range(q) if splitting_matches(polynomials(a)[1], q, [3, 6])}
        residues[q] = good
        roots = [exp(2j * pi * a / q) for a in range(q)]
        transforms = [sum(roots[h * a % q] for a in good) for h in range(q)]
        error = abs(sum(abs(value)**2 for value in transforms) - q * len(good))
        assert error < 1e-6
        peak = max(abs(value) for value in transforms[1:]) / q**0.5
        print(f"prime {q}: {len(good)} residues, largest normalized nonzero Fourier coefficient {peak:.4f}")

    p, q = 23, 31
    modulus = p * q
    joint = {a for a in range(modulus) if a % p in residues[p] and a % q in residues[q]}
    assert len(joint) == len(residues[p]) * len(residues[q])
    for step, shift in ((1, 0), (5, 18), (37, 112)):
        assert gcd(step, modulus) == 1
        for n in (1, 27, 901, 2407):
            observed = sum((step * i + shift) % modulus in joint for i in range(n))
            full, partial = divmod(n, modulus)
            expected = full * len(joint) + sum(
                (step * i + shift) % modulus in joint for i in range(partial)
            )
            assert observed == expected
    for a, b in product(residues[p], residues[q]):
        r = (a * q * pow(q, -1, p) + b * p * pow(p, -1, q)) % modulus
        assert r in joint
        for h in range(modulus):
            p_phase = h * a * pow(q, -1, p) % p
            q_phase = h * b * pow(p, -1, q) % q
            assert (h * r - q * p_phase - p * q_phase) % modulus == 0
    print(f"{len(joint)} joint residues at 23 and 31; every Chinese-remainder Fourier phase checked exactly")


if __name__ == "__main__":
    check_group()
    check_sieve()
    check_primes()
    check_local_counts()
