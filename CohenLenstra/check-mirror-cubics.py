"""Verify the marked imaginary/real mirror pair by rational and finite-field arithmetic."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm
from pathlib import Path
from runpy import run_path


def sibling(name):
    return run_path(str(Path(__file__).with_name(name)))


points = sibling("check-five-class-certificate.py")
poly = sibling("check-mestre-sieve.py")


def valuation(x, p):
    assert x
    n, d = abs(x.numerator), x.denominator
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def three_adic_cubes(f, ys):
    vf, precision = valuation(f, 3), 80
    assert vf % 2 == 0
    scale = Fraction(3) ** (vf // 2)
    modulus = 3**precision
    u = points["residue"](f / scale**2, modulus)
    assert u % 3 == 1
    root = 1
    for _ in range(7):
        root = (root - (root * root - u) * pow(2 * root, -1, modulus)) % modulus
    assert root * root % modulus == u
    branches = []
    for sign in (1, -1):
        readings = []
        for yi in ys:
            a = sign * scale * root - yi
            v = valuation(a, 3)
            assert precision + vf // 2 >= v + 2
            unit = points["residue"](a / Fraction(3)**v, 9)
            assert v % 3 == 0 and unit in (1, 8)
            readings.append((v, unit))
        branches.append(readings)
    return branches


def radical_products(f, xs, ys):
    cubics = []
    for e in product(range(3), repeat=5):
        if next((v for v in e if v), 0) != 1:
            continue
        a, b, c = Fraction(1), Fraction(0), Fraction(1)
        for exponent, xi, yi in zip(e, xs, ys):
            for _ in range(exponent):
                a, b, c = b * f - a * yi, a - b * yi, c * xi
        assert a * a - f * b * b == c**3 and b
        # The monic depressed cubic has coefficients -3c, -2a.
        assert -4 * (-3*c)**3 - 27 * (-2*a)**2 == -108 * f * b*b > 0
        cubics.append((e, a, b, c))
    assert len(cubics) == (3**5 - 1)//2
    return cubics


def finite_splitting(f, xs, ys, cubics):
    signatures = [[] for _ in cubics]
    observed_primes = []
    for q in range(7, 5000, 6):
        if any(q % i == 0 for i in range(2, isqrt(q)+1)):
            continue
        if any(x.denominator % q == 0 for x in [f, *xs, *ys]):
            continue
        fq = points["residue"](f, q)
        if pow(fq, (q-1)//2, q) != 1:
            continue
        y = next(t for t in range(q) if t*t % q == fq)
        alphas = [(y - points["residue"](yi, q)) % q for yi in ys]
        if not all(alphas) or any(points["residue"](xi, q) == 0 for xi in xs):
            continue
        observed_primes.append(q)
        for sig, (e, a, b, c) in zip(signatures, cubics):
            if points["residue"](b, q) == 0:
                sig.append(None)  # The displayed cubic has repeated roots modulo q.
                continue
            g = [points["residue"](-2*a, q), points["residue"](-3*c, q), 0, 1]
            xq = poly["power_mod"]([0, 1], q, g, q) + [0, 0]
            xq[1] -= 1
            left, right = g, poly["trim"]([t % q for t in xq])
            while right:
                left, right = right, poly["remainder"](left, right, q)
            roots = len(left) - 1
            aq = 1
            for alpha, exponent in zip(alphas, e):
                aq = aq * pow(alpha, exponent, q) % q
            assert roots == (3 if pow(aq, (q-1)//3, q) == 1 else 0)
            sig.append(roots)
        if all(0 in sig for sig in signatures) and all(
                any(x is not None and y is not None and x != y for x, y in zip(a, b))
                for a, b in combinations(signatures, 2)):
            print("All 121 cubics irreducible and distinguished in pairs by splitting at", observed_primes)
            return
    raise AssertionError("did not distinguish all cubic fields")


def verify():
    s = Fraction(10, 323433)
    f, xs, ys = points["specialize"](s)
    xs, ys = xs[:5], ys[:5]
    assert f < 0 and valuation(f, 2) == -9
    for x in xs:
        cube = x**3
        n = points["odd_part"](gcd(abs(f.numerator), abs(cube.numerator)))
        d = points["odd_part"](lcm(f.denominator, cube.denominator))
        assert points["integer_cube"](n) and points["integer_cube"](d)
    rows = []
    for q, y, zeta in [(13,3,3), (97,39,35), (103,16,56), (127,28,107), (163,71,104)]:
        assert y*y % q == points["residue"](f, q)
        rows.append([points["cubic_log"]((y-points["residue"](v,q)) % q,q,zeta) for v in ys])
    assert rows == [[2,1,1,2,2], [2,1,2,1,1], [2,1,0,2,0], [2,2,1,2,1], [2,2,1,2,0]]
    assert points["det_mod_3"](rows) == 2
    print("Five independent cube ideals. At 3 the two branches have (valuation, unit mod 9)",
          three_adic_cubes(f, ys))
    finite_splitting(f, xs, ys, radical_products(f, xs, ys))


if __name__ == "__main__":
    verify()
