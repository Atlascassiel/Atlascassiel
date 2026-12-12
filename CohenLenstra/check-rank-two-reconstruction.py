"""Check the seven-integer reconstruction against reduced ideal arithmetic and certified PARI groups."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
import json
from math import gcd, isqrt, prod
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
ideals = runpy.run_path(str(ROOT / "check-small-ideal-classes.py"))
planes = runpy.run_path(str(ROOT / "check-residual-planes.py"))


def multiply(d, a, b):
    """Pairs encode twice the real and imaginary coefficients in Q(sqrt(-d))."""
    w, q = a
    u, v = b
    assert (w*u-d*q*v) % 2 == (w*v+u*q) % 2 == 0
    return (w*u-d*q*v)//2, (w*v+u*q)//2


def signed_root(d, y, w, q):
    """Return the middle coefficient b of (y,(b+sqrt(-d))/2) or reject."""
    ramified = gcd(y, q)
    if d % ramified or gcd(y//ramified, d) != 1:
        return None
    # All odd ramified primes have valuation one in a fundamental discriminant.
    if ramified % 4 == 0:
        return None
    h = y//ramified
    assert gcd(q, h) == gcd(ramified, h) == 1
    parity = d % 2
    t = ((w-parity*q)//2 * pow(q, -1, h)) % h
    # Set 2t+parity = 0 at the odd ramified primes, and t = -d/4 modulo 2 if ramified.
    odd = ramified//gcd(2, ramified)
    t += h*((-parity-2*t)*pow(2*h, -1, odd) % odd)
    if ramified % 2 == 0 and (t+d//4) % 2:
        t += odd*h
    middle = (2*t+parity+y) % (2*y) - y
    last, rem = divmod(middle*middle+d, 4*y)
    assert rem == 0 and (w-q*middle) % (2*y) == 0
    if not (0 < abs(middle) < y < last):
        return None
    return middle


def as_ideal(d, form):
    a, middle = form
    return a, ((middle-d%2)//2) % a


def compose(d, first, second):
    parity = d % 2
    ideal = ideals["primitive_product"](parity, (d+parity)//4, as_ideal(d, first), as_ideal(d, second))
    a, b, _ = ideals["reduced_form"](d, parity, ideal)
    return a, b


def inverse(form):
    return form[0], -form[1]


def line(form):
    return form[0], abs(form[1])


def reconstruct(data, *, canonical=False, max_abs_disc=None, require_largest=True):
    """The reverse test starts with just the seven integers, with no field or class as input."""
    v, a, b, c, x, y, z = data
    if v <= 0 or not all(data[1:]):
        return None
    if canonical and min(a, b, x) <= 0:
        return None
    m = a*b*c-v**3
    if not m:
        return None
    quadratics = (a*y*z-v*x*x, b*x*z-v*y*y, c*x*y-v*z*z)
    if any(value % m or value//m <= 1 for value in quadratics):
        return None
    norms = [value//m for value in quadratics]
    S = x**3*b*c + y**3*a*c + z**3*a*b
    T = x**3*y**3*c + x**3*z**3*b + y**3*z**3*a
    P = S*S - 6*v*v*x*y*z*S - 4*m*T + 3*v*(x*y*z)**2*(4*a*b*c-v**3)
    d, rem = divmod(-P, m**4)
    if rem or d <= 4 or (max_abs_disc and d > max_abs_disc) or 3*max(norms)**2 >= d:
        return None
    if not ideals["fundamental"](d):
        return None
    U = v*S - x*y*z*(2*a*b*c+v**3)
    assert U % (m*m) == 0
    u = U//(m*m)
    assert u*u + d*v*v == 4*prod(norms)
    oriented = []
    for norm, n, q in zip(norms, (x,y,z), (a,b,c)):
        w, rem = divmod(2*norm*n+u*q, v)
        assert rem == 0 and w*w+d*q*q == 4*norm**3
        middle = signed_root(d, norm, w, q)
        if middle is None:
            return None
        oriented.append((norm, middle))
    labels = [line(form) for form in oriented]
    assert len(set(labels)) == 3
    if canonical and labels != sorted(labels):
        return None
    if not require_largest:
        return d, tuple(sorted(labels))
    omitted = line(compose(d, oriented[1], inverse(oriented[0])))
    if omitted <= max(labels):
        return None
    return d, tuple(sorted([omitted, *labels]))


def cube_generator(d, form):
    # power_witness multiplies by the ideal at every step. Use the inverse ideal
    # to certify membership of the generator in the original ideal cubed.
    par = d % 2
    witness = ideals["power_witness"](d, par, (d+par)//4, as_ideal(d, inverse(form)), 3)
    assert witness is not None
    x, q = witness
    return 2*x+par*q, q


def forward(d, labels):
    """Obtain all admissible orientations from ideal composition and exact cube roots."""
    lower = labels[:3]
    norms = [a for a, _ in lower]
    P = prod(norms)
    beta_by_cube = {}
    for v in range(isqrt(4*P//d)+1):
        square = 4*P-d*v*v
        u0 = isqrt(square)
        if u0*u0 != square:
            continue
        for u in ({u0,-u0} if v else {u0}):
            beta = u, v
            beta_by_cube[multiply(d, multiply(d, beta, beta), beta)] = beta
    results = set()
    for f, g, h in permutations(lower):
        for s, t in product((-1, 1), repeat=2):
            F = f[0], f[1]*s
            G = g[0], g[1]*t
            H = inverse(compose(d, F, G))
            if line(H) != h:
                continue
            assert line(compose(d, G, inverse(F))) == labels[3]
            forms = (F, G, H)
            generators = [cube_generator(d, form) for form in forms]
            for signs in product((-1,1), repeat=3):
                alpha = [(w*sign, q*sign) for (w,q),sign in zip(generators, signs)]
                target = multiply(d, multiply(d, alpha[0], alpha[1]), alpha[2])
                if target not in beta_by_cube:
                    continue
                u, v = beta_by_cube[target]
                n = []
                for (norm,_), (w,q) in zip(forms, alpha):
                    value, rem = divmod(v*w-u*q, 2*norm)
                    assert not rem
                    n.append(value)
                results.add((v, *(q for _,q in alpha), *n))
    return sorted(results)


def classify(data):
    v, a, b, c, x, y, z = data
    if v == 0:
        return "v_zero"
    if a*b*c == v**3:
        return "det_zero"
    if not x*y*z:
        return "auxiliary_zero"
    return "nondegenerate"


def all_planes(d, labels):
    result = set()
    for a,b in combinations(labels,2):
        subgroup = {a,b,line(compose(d,a,b)),line(compose(d,a,inverse(b)))}
        assert len(subgroup) == 4 and subgroup.issubset(labels)
        result.add(tuple(sorted(subgroup)))
    size = 2*len(labels)+1
    assert 48*len(result) == (size-1)*(size-3)
    return sorted(result)


def compare(ds, certificate, samples):
    counts = Counter()
    canonical_by_tuple = {}
    rank_counts = Counter()
    unrestricted = Counter()
    by_triple = {}
    histogram = Counter()
    for d in ds:
        order, factors = certificate.get(d,(None,{}))
        labels = planes["order_three_lines"](d,order)
        if certificate:
            assert 2*len(labels)+1 == 3**len(factors[3])
        rows = all_planes(d, labels)
        rank_counts[len(rows)] += 1
        for plane in rows:
            canonical = {}
            for omitted in plane:
                triple = tuple(f for f in plane if f != omitted)
                data = forward(d, (*triple, omitted))
                kinds = set(map(classify, data))
                assert len(kinds) == 1, (d,plane,omitted)
                kind = kinds.pop()
                unrestricted[kind] += 1
                if omitted == plane[-1]:
                    counts[kind] += 1
                if kind != "nondegenerate":
                    assert all(reconstruct(t,require_largest=False) is None for t in data)
                    continue
                assert len(data) == 48
                accepted = []
                for t in data:
                    assert reconstruct(t,require_largest=False) == (d,triple), (d,plane,t)
                    assert reconstruct(t) == ((d,plane) if omitted == plane[-1] else None)
                    if reconstruct(t,canonical=True,require_largest=False):
                        accepted.append(t)
                assert len(accepted) == 1
                t = accepted[0]
                assert t not in by_triple
                canonical[omitted] = t
                by_triple[t] = (d,triple)
            histogram[len(canonical)] += 1
            if plane[-1] not in canonical:
                continue
            t = canonical[plane[-1]]
            assert t not in canonical_by_tuple
            canonical_by_tuple[t] = (d,plane)
            v,a,b,c,x,y,z = t
            if gcd(v,a*b*c) > 1:
                counts["det_shares_prime_with_v"] += 1
            if any(gcd(q,r[0])>1 for q,r in zip((a,b,c),plane)):
                counts["ramified_norm_and_coordinate"] += 1
            if len({r[0] for r in plane}) < 4:
                counts["least_norm_tie"] += 1
            if d in (45131,3321607,3640387) and -d not in samples:
                samples[-d] = dict(canonical=t, ordered_lines=plane)
    counts["fields"] = len(ds)
    counts["planes"] = sum(n*k for k,n in rank_counts.items())
    counts["raw_nondegenerate"] = 48*counts["nondegenerate"]
    counts["canonical_nondegenerate"] = len(canonical_by_tuple)
    assert sum(unrestricted.values()) == 4*counts["planes"]
    assert len(by_triple) == unrestricted["nondegenerate"] == sum(k*n for k,n in histogram.items())
    unrestricted["raw_nondegenerate"] = 48*len(by_triple)
    unrestricted["canonical_nondegenerate"] = len(by_triple)
    counts["all_omissions"] = dict(sorted(unrestricted.items()))
    counts["planes_by_nondegenerate_omission_count"] = dict(sorted(histogram.items()))
    return dict(sorted(counts.items())),canonical_by_tuple,by_triple


def in_box(t):
    return max(map(abs,t[:4])) <= 4 and max(map(abs,t[4:])) <= 15


def brute_box():
    """This direction does not use any list of fields or their ideal classes."""
    small = range(1,5)
    signed = (-4,-3,-2,-1,1,2,3,4)
    aux = [n for n in range(-15,16) if n]
    found, symmetric = {}, {}
    visited = 0
    for t in product(small, small, small, signed, range(1,16), aux, aux):
        visited += 1
        candidate = reconstruct(t, canonical=True, max_abs_disc=2**17, require_largest=False)
        if candidate is not None and candidate[0] > 2**10:
            symmetric[t] = candidate
            maximal = reconstruct(t, canonical=True, max_abs_disc=2**17)
            if maximal is not None:
                found[t] = maximal
    assert visited == 4**3 * 8 * 15 * 30**2
    return visited, found, symmetric


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", help="PARI/GP binary for bnfinit and bnfcertify on each selected field")
    args = parser.parse_args()
    pairs = planes["pairs"]
    fundamental = pairs["fundamentals"](2**17)
    small = []
    for k in range(10,17):
        for d, labels in pairs["marked_forms"](2**k, 2**(k+1), fundamental).items():
            if len(labels) >= 2:
                small.append(d)
    small.sort()
    large = [3321607,3640387]
    certificate = ideals["pari_groups"](args.gp, small+large) if args.gp else {}
    examples = {}
    small_stats, records, triples = compare(small,certificate,examples)
    large_stats, _, _ = compare(large,certificate,examples)
    visited, found, symmetric = brute_box()
    assert symmetric == {t:val for t,val in triples.items() if in_box(t)}
    assert found == {t:val for t,val in records.items() if in_box(t)}
    assert found
    report = dict(absolute_discriminant_interval_open_closed=[2**10,2**17], small=small_stats,
                  extra_absolute_discriminants=large, extra=large_stats,
                  certified_by_pari=len(certificate), examples=examples,
                  inverse_search=dict(visited=visited, matches=len(found), all_omissions=len(symmetric),
                                      first=sorted((d,t) for t,(d,_) in found.items())[:5]))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
