"""Exact finite checks for the congruence of twisted traces at prime powers."""

from itertools import product
from random import Random


def multiply(a, b, modulus):
    columns = list(zip(*b, strict=True))
    return [[sum(x * y for x, y in zip(row, col, strict=True)) % modulus
             for col in columns] for row in a]


def power(a, n, modulus):
    result = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    while n:
        if n & 1:
            result = multiply(result, a, modulus)
        n //= 2
        if n:
            a = multiply(a, a, modulus)
    return result


def swap_symmetric(rng):
    u, v = [[[rng.randrange(-8, 9) for _ in range(2)] for _ in range(2)] for _ in range(2)]
    return [u[0] + v[0], u[1] + v[1], v[0] + u[0], v[1] + u[1]]


def check_words():
    count = 0
    for p, e in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (5, 1), (7, 1)]:
        length = p**e
        visited = set()
        for word in product((0, 1), repeat=length):
            if word in visited:
                continue
            orbit = {word[i:] + word[:i] for i in range(length)}
            visited.update(orbit)
            t = sum(word)
            if t:
                assert length % len(orbit) == 0 and t % (length // len(orbit)) == 0
                h = next(i for i in range(e + 1) if p**i == len(orbit))
                assert all(m * t + h >= m + e for m in range(1, 5))
                count += 1
        assert len(visited) == 2**length
    return count


def check_scalar_orbits():
    rng = Random(71023)
    orbit_tests = prime_residues = 0
    for p, r, d in product([3, 5, 7], [1, 2], [1, 2, 3]):
        for _ in range(3):
            f = [[p**r * rng.randrange(-4, 5) + int(i == j) * (1 - 2 * i)
                  for j in range(2)] for i in range(2)]
            q = f[0][0] * f[1][1] - f[0][1] * f[1][0]
            first_digits = None
            for e in range(1, 5):
                modulus = p ** (r + d + e)
                k = p**e
                fk = power(f, k, modulus)
                trace = fk[0][0] + fk[1][1]
                digits = []
                for b in range(p**d):
                    u = 1 + p**r * b
                    mass = (1 + pow(u*u*q, k, modulus) - pow(u, k, modulus)*trace) % modulus
                    assert mass % p ** (r + e) == 0
                    digits.append(mass // p ** (r + e))
                assert sorted(digits) == list(range(p**d))
                mod_p = [v % p for v in digits]
                if first_digits is None:
                    first_digits = mod_p
                assert mod_p == first_digits
                orbit_tests += 1

    # The actual odd-trace mass at three is (q^k+1)/3. All reduced
    # prime residue classes q = -1 mod 3 enter with the same density.
    for d in range(1, 8):
        for e in range(1, 7):
            modulus = 3 ** (e + d + 1)
            seen = set()
            for b in range(3**d):
                q = -1 + 3*b
                numerator = (pow(q, 3**e, modulus) + 1) % modulus
                assert numerator % 3 ** (e + 1) == 0
                digit = numerator // 3 ** (e + 1)
                assert digit % 3 == b % 3
                seen.add(digit)
                prime_residues += 1
            assert len(seen) == 3**d
    return orbit_tests, prime_residues


def main():
    rng = Random(29011)
    tests = sharp = noncommuting = 0
    for p, m, e in product([2, 3, 5, 7, 11, 13, 17], range(1, 4), range(1, 7)):
        modulus = p ** (m + e + 1)
        for _ in range(10):
            b, delta = swap_symmetric(rng), swap_symmetric(rng)
            a = [[b[i][j] + p**m * delta[i][j] for j in range(4)] for i in range(4)]
            noncommuting += multiply(a, b, modulus) != multiply(b, a, modulus)
            ak, bk = (power(matrix, p**e, modulus) for matrix in (a, b))
            for shift in [0, 2]:
                # Identity or the matrix that exchanges the two 2-dimensional blocks.
                difference = sum(ak[(i + shift) % 4][i] - bk[(i + shift) % 4][i]
                                 for i in range(4))
                assert difference % (p ** (m + e)) == 0
                sharp += difference % modulus != 0
                tests += 1

    # Without commutation with the trace multiplier the stronger congruence can fail.
    # These matrices also give an entrywise counterexample to divisibility by 9.
    b, a = [[1, 0], [0, -1]], [[1, 3], [0, -1]]
    ak, bk = power(a, 3, 9), power(b, 3, 9)
    assert (ak[0][1] - bk[0][1]) % 9 == 3
    assert noncommuting > 0 and sharp > 0
    print(f"{check_words()} nonzero binary orbits, {tests} trace tests, "
          f"{noncommuting} noncommuting matrix pairs, {sharp} sharp tests")
    orbit_tests, prime_residues = check_scalar_orbits()
    print(f"{orbit_tests} full scalar orbits, {prime_residues} prime-class tests at three")
    print("Both negative controls passed.")


if __name__ == "__main__":
    main()
