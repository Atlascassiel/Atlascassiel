"""Count vectors in five ternary lattices and compare with binary quadratic forms."""

from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
from runpy import run_path


forms = run_path(str(Path(__file__).with_name("check-order-characters.py")))
# Store the diagonal a,b,c followed by the off-diagonal entries d,e,f.
lattices = {
    2: (12, (3, 3, 3, -1, 1, 1)),
    3: (6, (3, 4, 4, 0, 0, -2)),
    5: (3, (3, 7, 7, 1, 1, -3)),
    7: (2, (4, 7, 8, 0, -2, 0)),
    13: (1, (7, 8, 15, 2, 1, 4)),
}


def representation_counts(gram, limit):
    a, b, c, d, e, f = gram
    determinant = a*b*c + 2*d*e*f - a*f*f - b*e*e - c*d*d
    xmax = isqrt(limit * (b*c-f*f) // determinant)
    ymax = isqrt(limit * (a*c-e*e) // determinant)
    counts = [0] * (limit+1)
    for x in range(-xmax, xmax+1):
        for y in range(-ymax, ymax+1):
            linear = e*x + f*y
            constant = a*x*x + 2*d*x*y + b*y*y
            disc = linear*linear + c*(limit-constant)
            if disc < 0:
                continue
            root = isqrt(disc)
            zmin = -((linear+root) // c)
            zmax = (-linear+root) // c
            value = c*zmin*zmin + 2*linear*zmin + constant
            step = c*(2*zmin+1) + 2*linear
            for _ in range(zmin, zmax+1):
                counts[value] += 1
                value += step
                step += 2*c
    assert counts[0] == 1
    return counts


def symbol(d, q):
    if d % q == 0:
        return 0
    if q == 2:
        return 1 if d % 8 in (1, 7) else -1
    return 1 if pow(d, (q-1)//2, q) == 1 else -1


def verify(limit):
    factors = forms["smallest_prime_factors"](limit)
    classes = forms["class_numbers"](limit)
    theta = {q: representation_counts(g, limit) for q, (_, g) in lattices.items()}
    hits = {q: 0 for q in lattices}
    missed = fields = 0
    for n in range(3, limit+1):
        d = -n
        if forms["prime_discriminants"](d, factors) is None:
            continue
        units = 3 if d == -3 else 2 if d == -4 else 1
        first = None
        for q, (w, _) in lattices.items():
            multiplier = 1 - symbol(d, q)
            assert units*theta[q][n] == w*multiplier*classes[d], (d, q)
            if multiplier and first is None:
                first = q
        fields += 1
        if first is None:
            missed += 1
        else:
            hits[first] += 1
    density = prod(Fraction(q, 2*(q+1)) for q in lattices)
    height_density = prod(Fraction((q-1)**2, 2*(q*q+q+1)) for q in lattices)
    print(f"X={limit} fields={fields} first hits={list(hits.values())} missed={missed}")
    print(f"Density of misses by discriminant={density}, by class number={height_density}")


if __name__ == "__main__":
    verify(40000)
