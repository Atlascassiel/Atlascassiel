"""Exact integer checks for the local cubic weight and its additive transform."""
from collections import Counter
from itertools import product
from math import gcd, prod
import json


def prime_data(p):
    roots = Counter(pow(x, 3, p) for x in range(1, p))
    inverses = {x: pow(x, -1, p) for x in range(1, p)}

    def pair(a, b):
        a, b = a % p, b % p
        return roots[b * inverses[a] % p] - 1 if a and b else 0

    def weights(v, a, b, c):
        v, a, b, c = (n % p for n in (v, a, b, c))
        raw = pair(a, b) if v and a and b and c and (a * b * c - v**3) % p == 0 else 0
        boundary = 0
        if v == 0:
            boundary = (c == 0) * pair(a, b) + (b == 0) * pair(a, c) + (a == 0) * pair(b, c)
        return raw, raw + boundary

    def predicted(t, u, w, z):
        _, completed = weights(-t * inverses[3], u, w, z)
        return p * p * completed - p * (pair(u, w) + pair(u, z) + pair(w, z))

    return pair, weights, predicted


def check_prime(p):
    pair, weights, predicted = prime_data(p)
    units = range(1, p)
    # Set the first input coordinate v=1. Summing that coordinate back over
    # its nonzero multiples changes a hyperplane incidence into a Fourier coefficient.
    points = [(x, y, pow(x * y, -1, p), pair(x, y)) for x, y in product(units, repeat=2)]
    assert sum(point[-1] for point in points) == 0
    # Compute the boundary incidences from points, independently of the dual formula.
    boundary = []
    for r in units:
        for spatial in [(1, r, 0), (1, 0, r), (0, 1, r)]:
            raw, completed = weights(0, *spatial)
            assert raw == 0
            boundary.append((*spatial, completed))
    assert sum(point[-1] for point in boundary) == 0
    directions = [(1, w, z) for w, z in product(range(p), repeat=2)]
    directions += [(0, 1, z) for z in range(p)] + [(0, 0, 1), (0, 0, 0)]
    categories = Counter()
    largest_raw = 0
    for u, w, z in directions:
        counts = [0] * p
        for x, y, s, weight in points:
            counts[(-u * x - w * y - z * s) % p] += weight
        correction = p * sum(weight for x, y, s, weight in boundary if (u*x + w*y + z*s) % p == 0)
        times = range(p) if (u or w or z) else (0, 1)
        for t in times:
            raw = p * counts[t]
            _, dual = weights(-t * pow(3, -1, p), u, w, z)
            assert raw == predicted(t, u, w, z), (p, t, u, w, z, raw)
            assert raw + correction == p*p * dual, (p, t, u, w, z, correction)
            if u and w and z:
                kind = 'singular_torus' if (t**3 + 27*u*w*z) % p == 0 else 'smooth_torus'
            else:
                kind = 'coordinate_boundary'
            categories[kind] += 1
            largest_raw = max(largest_raw, abs(raw))
    return dict(prime=p, projective_frequencies_and_origin=sum(categories.values()),
                cases=dict(sorted(categories.items())), max_abs_raw=largest_raw)


def check_composite(primes):
    # Work over the actual composite ring and compare with the local formulas.
    d = prod(primes)
    data = [prime_data(p) for p in primes]
    units = [a for a in range(d) if gcd(a, d) == 1]
    points = [(x, y, pow(x*y, -1, d), prod(pair(x, y) for pair, _, _ in data))
              for x, y in product(units, repeat=2)]
    # Ramanujan sum over v in (Z/dZ)^*: product of the elementary prime sums.
    unit_sum = [prod(p-1 if k % p == 0 else -1 for p in primes) for k in range(d)]
    frequencies = [(0, 0, 0, 0), (-3, 1, 1, 1), (0, 1, 1, 0), (1, 1, 1, 1)]
    for r in range(32):
        frequencies.append((r*r-3, 1+r, r*7, 13-r))
    for t, u, w, z in frequencies:
        raw = sum(weight * unit_sum[(t + u*x + w*y + z*s) % d] for x, y, s, weight in points)
        local_product = prod(predict(t, u, w, z) for _, _, predict in data)
        assert raw == local_product, (d, t, u, w, z, raw, local_product)
    return dict(squarefree_modulus=d, frequencies=len(set(frequencies)), normalized_torus_points=len(points))


def check_full_product(B=12):
    primes = (7, 13, 19, 31)
    pair = {p:prime_data(p)[0] for p in primes}
    total = Counter()
    for v, a, b, c in product(range(1, B+1), repeat=4):
        M = a*b*c-v**3
        if not M:
            continue
        good = [p for p in primes if M % p == 0 and M % (p*p) and (v*a*b*c) % p]
        factors = {p:pair[p](a, b) for p in good}
        full = prod(1+f for f in factors.values())
        terms = {1:1}
        for p, f in factors.items():
            terms.update({d*p:w*f for d, w in list(terms.items())})
        short = sum(w for d, w in terms.items() if d*d <= B**3)
        long = sum(w for d, w in terms.items() if d*d > B**3)
        assert full == short + long
        total.update(tuples=1, full=full, cutoff_including_one=short, tail=long)
    return dict(side=B, primes=list(primes), **total)


def check_auxiliary(primes, primary):
    # Every auxiliary triple modulo d is visited. Clear the denominators p-1
    # in the centered factors so this check uses integer arithmetic only.
    d = prod(primes)
    v, a, b, c = primary
    determinant = a*b*c-v**3
    assert all(determinant % p == 0 and determinant % (p*p) and v*a*b*c % p for p in primes)
    tables = []
    for p in primes:
        incident = bytearray(p**3)
        for i, j, k in product(range(p), repeat=3):
            incident[(i*p+j)*p+k] = int(i != 0 and
                (a*j*k-v*i*i) % p == 0 and (b*i*k-v*j*j) % p == 0 and
                (c*i*j-v*k*k) % p == 0)
        tables.append(incident)
    p, q = primes
    bins = [0]*4
    for i, j in product(range(d), repeat=2):
        row_p = ((i%p)*p + j%p)*p
        row_q = ((i%q)*q + j%q)*q
        for k in range(d):
            bins[tables[0][row_p+k%p] + 2*tables[1][row_q+k%q]] += 1
    scaled = sum(count * (p**3 * (flag&1) - (p-1)) * (q**3 * (flag>>1) - (q-1))
                 for flag, count in enumerate(bins))
    denominator = d**3 * (p-1) * (q-1)
    centered = prod(prime_data(p)[0](a, b) for p in primes)
    assert scaled == centered * denominator
    directions = prod(1+prime_data(p)[0](a, b) for p in primes)
    assert bins[3] == (p-1)*(q-1)*directions
    return dict(modulus=d, primary=list(primary), determinant=determinant, triples=d**3,
                both_incident=bins[3], mean_centered_product=centered)


def check_single_valuation():
    p = 7
    modulus = p*p
    pair, _, _ = prime_data(p)
    units = [a for a in range(modulus) if a % p]
    lifts = Counter()
    totals = Counter()
    for v, a, b in product(units, repeat=3):
        first = pow(v, 3, p) * pow(a*b, -1, p) % p
        for c in range(first, modulus, p):
            exponent = 'multiple_of_square' if (a*b*c-v**3) % modulus == 0 else 'divides_once'
            lifts[exponent] += 1
            totals[exponent] += pair(a, b)
    assert lifts['multiple_of_square'] == len(units)**3
    assert lifts['divides_once'] == (p-1)*len(units)**3
    assert all(value == 0 for value in totals.values())
    return dict(modulus=modulus, classes=dict(sorted(lifts.items())),
                centered_sums=dict(sorted(totals.items())))


if __name__ == '__main__':
    results = dict(primes=[check_prime(p) for p in (5, 7, 13, 19, 31, 37, 43)],
                   products=[check_composite((7, 13)), check_composite((7, 19))],
                   single_valuation=check_single_valuation(),
                   full_product=check_full_product(),
                   auxiliary=[check_auxiliary((7, 13), x) for x in ((1, 1, 1, 92), (1, 1, 79, 53))])
    print(json.dumps(results, indent=2))
