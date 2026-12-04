"""Generate a subgroup from bounded split primes and certify every odd-primary class-group shape."""

import argparse
from collections import Counter
import json
from math import gcd, isqrt
from pathlib import Path
import runpy


cyclicity = runpy.run_path(str(Path(__file__).with_name("check-split-prime-cyclicity.py")))
fundamental = cyclicity["fundamental"]
reduced_product = cyclicity["reduced_product"]
class_power = cyclicity["class_power"]
primes_through = cyclicity["primes_through"]
prime_divisors = cyclicity["prime_divisors"]
primary_from_orders = cyclicity["arithmetic"]["primary_from_orders"]
pari_groups = cyclicity["pari_groups"]
IDENTITY = (1, 0)


def split_subgroup(q, u, v, *, max_prime=None):
    """Use either root of each small split prime. No class number or group structure is supplied."""
    group = {IDENTITY}
    generators = []
    bound = isqrt(4*q) // 3
    if max_prime is not None:
        bound = min(bound, max_prime)
    for prime in primes_through(bound):
        if q % prime == 0:
            continue
        roots = [t for t in range(prime) if (t*t + u*t + v) % prime == 0]
        if not roots:
            continue
        assert len(roots) == 2
        chosen = reduced_product(q, u, v, IDENTITY, (prime, roots[0]))
        assert reduced_product(q, u, v, chosen, (prime, roots[1])) == IDENTITY
        if chosen in group:
            continue
        generators.append([prime, roots[0]])
        previous = group.copy()
        power = chosen
        while power not in previous:
            translate = {reduced_product(q, u, v, power, x) for x in previous}
            assert len(translate) == len(previous) and group.isdisjoint(translate)
            group.update(translate)
            power = reduced_product(q, u, v, power, chosen)
    return group, generators


def all_reduced_classes(q, u):
    """Enumerate primitive reduced forms independently to check every square in the field."""
    classes = set()
    for a in range(1, isqrt(q // 3) + 1):
        for b in range(-a+1, a+1):
            c, remainder = divmod(b*b + q, 4*a)
            if remainder or c < a or (c == a and b < 0) or gcd(gcd(a, b), c) != 1:
                continue
            t, parity = divmod(b-u, 2)
            assert parity == 0
            pair = (a, t % a)
            assert pair not in classes
            classes.add(pair)
    return classes


def subgroup_structure(q, u, v, group):
    order = len(group)
    primes = prime_divisors(order)
    element_orders = []
    for x in group:
        candidate = order
        for prime in primes:
            while candidate % prime == 0 and class_power(q, u, v, x, candidate // prime) == IDENTITY:
                candidate //= prime
        assert class_power(q, u, v, x, candidate) == IDENTITY
        element_orders.append(candidate)
    return primary_from_orders(element_orders)


def surjection_sums(shapes, p):
    factors = shapes.get(p, [])
    killed_by_p = p**len(factors)
    killed_by_square = 1
    for factor in factors:
        killed_by_square *= min(factor, p*p)
    return {f"C{p}": killed_by_p-1, f"C{p*p}": killed_by_square-killed_by_p,
            f"C{p} x C{p}": (killed_by_p-1)*(killed_by_p-p)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10000)
    parser.add_argument("--gp", help="run independent PARI certification for every field")
    args = parser.parse_args()
    if args.limit < 3:
        parser.error("the absolute discriminant limit must be at least 3")
    examples = {23, 84, 367, 4027, 12451}
    qs = sorted(examples | {q for q in range(3, args.limit+1) if fundamental(q)})
    expected = pari_groups(args.gp, qs) if args.gp else {}
    indices, counts, moments = Counter(), Counter(), Counter()
    sample, first_noncyclic = {}, {}
    for q in qs:
        u = q % 2
        v = (q+u*u) // 4
        group, generators = split_subgroup(q, u, v)
        shapes = {p: factors for p, factors in subgroup_structure(q, u, v, group).items() if p != 2}
        classes = all_reduced_classes(q, u)
        h = len(classes)
        assert group <= classes
        assert all(reduced_product(q, u, v, x, x) in group for x in classes)
        index, remainder = divmod(h, len(group))
        assert not remainder and index > 0 and index & (index-1) == 0
        if expected:
            pari_h, pari_shapes = expected[q]
            assert h == pari_h and shapes == {p: factors for p, factors in pari_shapes.items() if p != 2}
        if q in examples:
            sample[-q] = {"h": h, "subgroup_order": len(group), "index": index,
                          "enlarging_generators_prime_root": generators, "odd_shapes": shapes}
        if q > args.limit:
            continue
        indices[index] += 1
        counts.update(fields=1, all_class_squares=h, subgroup_elements=len(group),
                      nontrivial_odd_sylows=len(shapes), proper_subgroups=int(index>1))
        for p, factors in shapes.items():
            if len(factors) > 1:
                first_noncyclic.setdefault(" x ".join(map(str, factors)), -q)
        for p in (3, 5, 7):
            moments.update(surjection_sums(shapes, p))
    print(json.dumps({"through": args.limit, "pari_certified_including_examples": len(expected),
                      "uniform_sample": counts, "subgroup_index_histogram": dict(sorted(indices.items())),
                      "surjection_sums": moments, "first_noncyclic_odd_shapes": first_noncyclic,
                      "examples": sample}, indent=2))


if __name__ == "__main__":
    main()
