"""Check the line stabilizers and the splitting distributions of class-two covers."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd


def check_lines(p, exponent):
    modulus = p**exponent
    units = [u for u in range(modulus) if gcd(u, modulus) == 1]
    vectors = list(product(range(modulus), repeat=2))
    primitive = [(a, b) for a, b in vectors if gcd(gcd(a, b), modulus) == 1]
    lines = {
        min((u*a % modulus, u*b % modulus) for u in units)
        for a, b in primitive
    }
    assert len(lines) == modulus + modulus//p
    invertible = sum(
        gcd(a*d - b*c, modulus) == 1
        for a, b in primitive for c, d in primitive
    )
    assert invertible == p**(4*(exponent-1))*(p*p-1)*(p*p-p)
    assert invertible//len(lines) == p**(3*(exponent-1)+1)*(p-1)**2

    # In the cosets of <first basis vector, reflection> choose representatives
    # (0,y,z). Left multiplication by (a,b,t) sends y to b+y. Moving its
    # first coordinate to zero adds half a(b+y) to its central coordinate.
    half = pow(2, -1, modulus)
    domain = [(y, z) for y in range(modulus) for z in range(modulus)]
    def act(element, point):
        a, b, t, sign = element
        y, z = point
        if sign:
            y = -y
        return ((b+y) % modulus, (t+z+a*y+half*a*b) % modulus)

    def mul(g, h):
        a, b, z, sign = g
        c, d, w, other = h
        if sign:
            c, d = -c, -d
        return ((a+c) % modulus, (b+d) % modulus,
                (z+w+half*(a*d-b*c)) % modulus, sign ^ other)

    generators = [(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)]
    # These three probe points already determine the affine map.
    probes = [(0,0),(1,0),(0,1)]
    images = set()
    group = list(product(range(modulus), range(modulus), range(modulus), range(2)))
    for g in group:
        signature = tuple(act(g, point) for point in probes)
        assert signature not in images
        images.add(signature)
        for h in generators:
            gh = mul(g, h)
            assert all(act(gh, x) == act(g, act(h, x)) for x in probes)
    fixed = sum(act(generators[-1], x) == x for x in domain)
    assert fixed == modulus
    assert (len(domain) - fixed)//2 == modulus*(modulus-1)//2
    print(f"m={modulus}: {len(lines)} lines, |GL2|={invertible}, "
          f"faithful degree={len(domain)}, reflection fixes {fixed}")


def evaluate(coefficients, x, p):
    result = 0
    for a in reversed(coefficients):
        result = (result*x+a) % p
    return result


def check_prime_profiles(p, dimension):
    roots = Counter()
    for coefficients in product(range(p), repeat=dimension):
        root_count = sum(evaluate(coefficients, x, p) == 0 for x in range(p))
        roots[root_count] += 1
    assert sum(roots.values()) == p**dimension
    for k in range(p+1):
        actual = sum(count*comb(z, k) for z, count in roots.items() if z >= k)
        assert actual == comb(p,k)*p**(dimension-min(k,dimension))
    assert bool(roots[2]) == (dimension > 2)
    if (p,dimension) == (5,4):
        assert Fraction(roots[2],p**dimension) == Fraction(24,125)
    print(f"p={p}, dimension={dimension}: exact split-block counts {dict(sorted(roots.items()))}")


def check_central_layers():
    for p in (3,5,7):
        for factors in product(range(1,5), repeat=3):
            a = sorted(factors, reverse=True)
            previous = 0
            for j in range(1,6):
                terms = [min(j,t) for t in a]
                order = sum(terms) + sum(min(s,t) for s,t in combinations(terms,2))
                rank = sum(t >= j for t in a)
                assert order - previous == rank*(rank+1)//2
                assert p**(order-previous) == (p**rank)*(p**comb(rank,2))
                previous = order
    print("All central-layer degree increments matched the triangular rank formula.")


if __name__ == "__main__":
    for p, exponent in [(3,1),(5,1),(7,1),(3,2),(5,2)]:
        check_lines(p, exponent)
    for p, d in [(3,2),(5,2),(5,4),(7,2),(7,4),(7,6)]:
        check_prime_profiles(p, d)
    check_central_layers()
