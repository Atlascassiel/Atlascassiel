"""Exact checks of the local and rectangular lattices in PairLatticeBound.md."""

from dataclasses import dataclass
from itertools import product
from math import gcd, isqrt, prod


def odd_primes(value):
    value = abs(value)
    if value == 0:
        raise ValueError("factorization of zero")
    while value % 2 == 0:
        value //= 2
    p = 3
    while p * p <= value:
        if value % p == 0:
            yield p
            while value % p == 0:
                value //= p
        p += 2
    if value > 1:
        yield value


def local_cosets(k, m, n, f, q):
    """A coset is a tuple of linear congruences ax+by=c mod q."""
    if m % q == 0:
        return [((1, 0, a),) for a in range(q)
                if (4 * n*n * pow(a, k, q) - f*f) % q == 0]
    if n % q == 0:
        return [((0, 1, b),) for b in range(q)
                if (4 * m*m * pow(b, k, q) - f*f) % q == 0]
    if f % q:
        raise ValueError("prime outside the modulus")
    lines = [((-slope, 1, 0),) for slope in range(q)
             if (m*m * pow(slope, k, q) - n*n) % q == 0]
    return lines or [((1, 0, 0), (0, 1, 0))]


def direct(k, m, n, f, q, a, b):
    return ((m % q or (f*f - 4*n*n * pow(a, k, q)) % q == 0)
            and (n % q or (f*f - 4*m*m * pow(b, k, q)) % q == 0)
            and (f % q or (n*n * pow(a, k, q) - m*m * pow(b, k, q)) % q == 0))


def add_multiple(u, factor, v):
    return (u[0] + factor*v[0], u[1] + factor*v[1])


def cross(u, v):
    return u[0]*v[1] - u[1]*v[0]


@dataclass(frozen=True)
class Coset:
    shift: tuple = (0, 0)
    u: tuple = (1, 0)
    v: tuple = (0, 1)

    @property
    def determinant(self):
        return abs(cross(self.u, self.v))

    def contains(self, point, homogeneous=False):
        w = point if homogeneous else add_multiple(point, -1, self.shift)
        return cross(w, self.v) % self.determinant == 0 and cross(self.u, w) % self.determinant == 0

    def restrict(self, equation, q):
        a, b, c = equation
        evaluate = lambda w: (a*w[0] + b*w[1]) % q
        pivot, other = self.u, self.v
        if not evaluate(pivot):
            pivot, other = other, pivot
        if not evaluate(pivot):
            return self if evaluate(self.shift) == c % q else None
        inverse = pow(evaluate(pivot), -1, q)
        shift = add_multiple(self.shift, (c-evaluate(self.shift))*inverse % q, pivot)
        free = add_multiple(other, -evaluate(other)*inverse % q, pivot)
        return Coset(shift, (q*pivot[0], q*pivot[1]), free)


def combine(k, m, n, f):
    cosets = [Coset()]
    primes = list(odd_primes(m*n*f))
    for q in primes:
        combined = []
        for previous, equations in product(cosets, local_cosets(k, m, n, f, q)):
            new = previous
            for equation in equations:
                new = new.restrict(equation, q)
                if new is None:
                    break
            if new is not None:
                combined.append(new)
        cosets = combined
    return primes, cosets


def shortest(box, A, B):
    # The rectangle metric is ordinary Euclidean length after scaling by B,A.
    dot = lambda u, v: B*B*u[0]*v[0] + A*A*u[1]*v[1]
    u, v = box.u, box.v
    while True:
        if dot(v, v) < dot(u, u):
            u, v = v, u
        size, inner = dot(u, u), dot(u, v)
        if abs(2*inner) <= size:
            return u, size
        v = add_multiple(v, -((2*inner + size)//(2*size)), u)


def check_local():
    cells = origin_only = mixed = 0
    for q in (3, 5, 7, 11, 13, 17, 19):
        for k in (3, 5, 7, 9):
            for m, n, f in product(range(q), repeat=3):
                if (m == 0 and n == 0) or m*n*f % q:
                    continue
                cosets = local_cosets(k, m, n, f, q)
                assert len(cosets) <= k
                if cosets and len(cosets[0]) == 2:
                    origin_only += 1
                if not f and (not m or not n):
                    mixed += 1
                for a, b in product(range(q), repeat=2):
                    covered = any(all((i*a+j*b-c) % q == 0 for i, j, c in cs) for cs in cosets)
                    assert covered == bool(direct(k, m, n, f, q, a, b))
                    cells += 1
    return cells, origin_only, mixed


def check_rectangles():
    tests = coset_count = points = shortest_checks = 0
    for k in (3, 5, 7):
        for m, n in product(range(1, 7), repeat=2):
            if gcd(m, n) != 1:
                continue
            for f in (-105, -49, -12, -1, 7, 15, 30, 55, 63):
                qs, cosets = combine(k, m, n, f)
                rad = prod(qs)
                A, B = 8+m, 11+n
                count = 0
                for a, b in product(range(1, A+1), range(1, B+1)):
                    expected = all(direct(k, m, n, f, q, a, b) for q in qs)
                    assert any(cs.contains((a, b)) for cs in cosets) == expected
                    count += expected
                points += count
                for cs in cosets:
                    assert cs.determinant % rad == 0
                    w, size = shortest(cs, A, B)
                    assert cs.contains(w, homogeneous=True)
                    for q in qs:
                        assert m % q or w[0] % q == 0
                        assert n % q or w[1] % q == 0
                        assert f % q or (n*n*pow(w[0],k,q)-m*m*pow(w[1],k,q)) % q == 0
                    limx, limy = isqrt(size-1)//B, isqrt(size-1)//A
                    if (2*limx+1)*(2*limy+1) <= 10000:
                        for i, j in product(range(-limx,limx+1), range(-limy,limy+1)):
                            if (i or j) and (B*i)**2+(A*j)**2 < size:
                                assert not cs.contains((i, j), homogeneous=True)
                        shortest_checks += 1
                tests += 1
                coset_count += len(cosets)
    return tests, coset_count, points, shortest_checks


if __name__ == "__main__":
    print("local residue cells / origin-only systems / overlapping systems", check_local())
    print("rectangles / affine lattices / covered points / shortest checks", check_rectangles())
