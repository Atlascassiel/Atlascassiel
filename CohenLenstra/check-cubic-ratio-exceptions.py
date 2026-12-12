"""Verify the exceptional-ratio count, exponents, and an actual quadratic-field datum."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import json
import runpy


def cube_exponents(n):
    result = {}
    p = 2
    while p*p <= n:
        exponent = 0
        while n % p == 0:
            exponent += 1
            n //= p
        if exponent % 3:
            result[p] = exponent % 3
        p += 1
    if n > 1:
        result[n] = 1
    return result


def cube_ratio(a, b):
    # Positive, cube-free representative of b/a. A minus sign is itself a cube.
    return prod(p**((b.get(p, 0)-a.get(p, 0)) % 3) for p in a.keys() | b.keys())


def check_collisions(limit):
    factors = [cube_exponents(i) for i in range(1, limit+1)]
    counts = Counter(cube_ratio(a, b) for a in factors for b in factors)
    values = Counter(prod(p**v for p, v in table.items()) for table in factors)
    assert sum(counts.values()) == limit**2
    assert max(counts.values()) == counts[1] == sum(n*n for n in values.values())
    return dict(limit=limit, pairs=limit**2, represented_ratio_classes=len(counts),
                identity_and_maximum=counts[1])


def check_field():
    ideals = runpy.run_path(str(Path(__file__).with_name("check-small-ideal-classes.py")))
    D = 45131
    parity = D % 2
    constant = (D+parity**2)//4
    assert ideals["fundamental"](D)

    # Algebraic integers use the integral basis (1,omega), with omega^2=omega-constant.
    def times(left, right):
        x, y = left
        a, b = right
        return x*a-constant*y*b, x*b+y*a+parity*y*b

    def coordinates(trace, imaginary):
        x, remainder = divmod(trace-parity*imaginary, 2)
        assert remainder == 0
        return x, imaginary

    def generator_belongs_to_cube(alpha, norm, middle):
        # The reduced ideal I=(norm,t+omega) satisfies I*conj(I)=(norm).
        # alpha is in I^3 iff alpha*(t+conj(omega))^k / norm^k is integral at k=1,2,3.
        t = ((middle-parity)//2) % norm
        value = alpha
        for _ in range(3):
            x, y = times(value, (t+parity, -1))
            if x % norm or y % norm:
                return False
            value = x//norm, y//norm
        return True

    norms = (69, 87, 93)
    middles = (31, 43, 37)
    real = (-431, -1609, -1003)
    imag = (5, -1, -7)
    alpha = [coordinates(w, q) for w, q in zip(real, imag)]
    oriented = []
    for y, m, w, q, element in zip(norms, middles, real, imag, alpha):
        assert w*w + D*q*q == 4*y**3
        signs = [b for b in (m, -m) if generator_belongs_to_cube(element, y, b)]
        assert len(signs) == 1
        b = signs[0]
        ideal = y, ((b-parity)//2) % y
        a, middle, c = ideals["reduced_form"](D, parity, ideal)
        assert a == y and middle == b and abs(b) < a < c and gcd(gcd(a,b),c) == 1
        oriented.append(ideal)

    def conjugate(ideal):
        a, t = ideal
        return a, (-parity-t) % a

    fourth = ideals["primitive_product"](parity, constant, oriented[1], conjugate(oriented[0]))
    fourth_reduced = ideals["reduced_form"](D, parity, fourth)
    assert fourth_reduced[0] == 111 and abs(fourth_reduced[1]) == 71
    u, v = 780, 6
    beta = coordinates(u, v)
    assert u*u+D*v*v == 4*prod(norms)
    assert times(times(alpha[0], alpha[1]), alpha[2]) == times(times(beta,beta),beta)
    n = []
    for y, w, q in zip(norms, real, imag):
        value, rem = divmod(v*w-u*q, 2*y)
        assert rem == 0 and value != 0
        n.append(value)
    M = prod(imag)-v**3
    assert M == -181
    for j in range(3):
        k, ell = (j+1)%3, (j+2)%3
        assert imag[j]*n[k]*n[ell]-v*n[j]**2 == norms[j]*M
    es = []
    for j, k in combinations(range(3), 2):
        ell = 3-j-k
        E = imag[j]*n[k]**3-imag[k]*n[j]**3
        assert E and E % 181 == 0
        assert n[ell]*E == M*(norms[j]*n[k]**2-norms[k]*n[j]**2)
        # Norm of the linear element in Q(alpha), alpha^3 = q_j^2 q_k.
        assert (imag[j]*n[k])**3-imag[j]**2*imag[k]*n[j]**3 == imag[j]**2*E
        es.append(E)
    return dict(discriminant=-D, ordered_norms=[111,*norms], fourth_reduced=list(fourth_reduced),
                u=u, v=v, w=list(real), q=list(imag), n=n, M=M, pair_eliminants=es)


if __name__ == "__main__":
    threshold_power = Fraction(48, 49)
    assert threshold_power/48 == 1-threshold_power == Fraction(1,49)
    assert Fraction(1,49)-Fraction(1,14) < 0
    assert (1-threshold_power)/4 == Fraction(1,196)
    assert (1-threshold_power)/80 == Fraction(1,3920)
    assert Fraction(3,2)/2/49/4 == Fraction(3,784)
    # Count all forbidden 7-adic classes by fixing v,a,b modulo 49 and lifting c.
    p = 7
    units = [n for n in range(p*p) if n % p]
    cubes = {n**3 % p for n in range(1,p)}
    forbidden = 0
    for a in units:
        for b in units:
            if b*pow(a,-1,p) % p in cubes:
                continue
            for v in units:
                first = v**3 * pow(a*b,-1,p) % p
                forbidden += sum((a*b*c-v**3) % (p*p) != 0 for c in range(first,p*p,p))
    assert Fraction(forbidden,p**8) == Fraction(2*(p-1)**4,3*p**5)
    output = dict(forbidden_classes_modulo_49=forbidden, bad_part_cutoff_power=str(threshold_power), field=check_field(),
                  collisions=[check_collisions(B) for B in (16, 64, 180)])
    print(json.dumps(output, indent=2))
