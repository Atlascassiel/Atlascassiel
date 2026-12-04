"""Classify cyclic odd Sylow groups using reduced forms and one split-prime witness."""

import argparse
from collections import Counter, defaultdict
from functools import cache
import json
from math import gcd, isqrt
from pathlib import Path
import runpy


arithmetic = runpy.run_path(str(Path(__file__).with_name("check-small-ideal-classes.py")))
fundamental = arithmetic["fundamental"]
primitive_product = arithmetic["primitive_product"]
reduced_form = arithmetic["reduced_form"]
prime_divisors = arithmetic["primes"]
pari_groups = arithmetic["pari_groups"]


def reduced_class_numbers(discriminants):
    """Count primitive reduced forms for all requested absolute discriminants."""
    counts = dict.fromkeys(discriminants, 0)
    maximum = max(counts)
    for a in range(1, isqrt(maximum // 3) + 1):
        for b in range(-a + 1, a + 1):
            # On the boundary a=c, retain only b>=0.
            first_c = a + int(b < 0)
            for c in range(first_c, (maximum + b*b) // (4*a) + 1):
                q = 4*a*c - b*b
                if q in counts and gcd(gcd(a, b), c) == 1:
                    counts[q] += 1
    assert min(counts.values()) >= 1
    return counts


def reduced_product(q, u, v, left, right):
    product = primitive_product(u, v, left, right)
    a, b, _ = reduced_form(q, u, product)
    t, remainder = divmod(b-u, 2)
    assert remainder == 0
    return a, t % a


def class_power(q, u, v, ideal, exponent):
    result = (1, 0)
    base = ideal
    while exponent:
        if exponent % 2:
            result = reduced_product(q, u, v, result, base)
        exponent //= 2
        if exponent:
            base = reduced_product(q, u, v, base, base)
    return result


@cache
def primes_through(bound):
    return tuple(l for l in range(2, bound+1)
                 if all(l % d for d in range(2, isqrt(l)+1)))


def cyclic_witness(q, h, p):
    """Return the first split prime surviving h/p, or None after exhausting the bound."""
    u = q % 2
    v = (q + u*u) // 4
    for l in primes_through(isqrt(4*q) // 3):
        if q % l == 0:
            continue
        roots = [t for t in range(l) if (t*t + u*t + v) % l == 0]
        if not roots:
            continue
        assert len(roots) == 2
        image = class_power(q, u, v, (l, roots[0]), h // p)
        conjugate = class_power(q, u, v, (l, roots[1]), h // p)
        assert reduced_product(q, u, v, image, conjugate) == (1, 0)
        if image != (1, 0):
            return {"prime": l, "root": roots[0], "power_class": image}
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10000)
    parser.add_argument("--gp", help="certify every field and compare its full Sylow structure with PARI/GP")
    args = parser.parse_args()
    if args.limit < 3:
        parser.error("the absolute discriminant limit must be at least 3")
    examples = {367, 4027, 4372, 12451}
    qs = sorted(examples | {q for q in range(3, args.limit+1) if fundamental(q)})
    counts = reduced_class_numbers(qs)
    expected = pari_groups(args.gp, qs) if args.gp else {}
    tested, shown = defaultdict(Counter), {}
    for q in qs:
        h = counts[q]
        if expected:
            assert h == expected[q][0], (q, h, expected[q][0])
        for p in prime_divisors(h):
            if p == 2:
                continue
            witness = cyclic_witness(q, h, p)
            cyclic = witness is not None
            if expected:
                assert cyclic == (len(expected[q][1][p]) == 1), (q, p, h, witness, expected[q])
            if q in examples:
                shown.setdefault(-q, {})[p] = {"class_number": h, "witness": witness}
            if q > args.limit:
                continue
            row = tested[p]
            row["p_divides_class_number"] += 1
            row["cyclic"] += cyclic
            row["noncyclic"] += not cyclic
            if cyclic:
                row["largest_first_witness_prime"] = max(row["largest_first_witness_prime"], witness["prime"])
            if h % (p*p) == 0 and h % (p**3) != 0:
                row["order_p_squared"] += 1
                row["cyclic_order_p_squared"] += cyclic
                row["elementary_order_p_squared"] += not cyclic
    output = {"through": args.limit, "fields_through_limit": sum(q <= args.limit for q in qs),
              "pari_certified": len(expected), "by_odd_prime": dict(sorted(tested.items())), "examples": shown}
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
