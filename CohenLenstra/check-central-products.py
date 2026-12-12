"""Exact local and finite-box checks for CentralProducts.md."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
import json


def prime_factors(n):
    answer = {}
    for p in range(2, isqrt(n)+1):
        while n % p == 0:
            answer[p] = answer.get(p, 0)+1
            n //= p
        if n == 1:
            break
    if n > 1:
        answer[n] = 1
    return answer


def check_local(p):
    counts = Counter()
    cubes = Counter(pow(i, 3, p) for i in range(1, p))
    for v, a, b, c in product(range(p), repeat=4):
        if (a*b*c-v**3) % p:
            counts['off'] += 1
        elif v == 0:
            counts['singular'] += 1
        else:
            assert a*b*c
            counts[cubes[b*pow(a, -1, p) % p]] += 1
    assert counts['singular'] == p**3-(p-1)**3
    assert sum(counts[i] for i in (0, 1, 3)) == (p-1)**3
    if p % 3 == 1:
        assert 3*counts[3] == (p-1)**3
        expectation = Fraction(1)+Fraction(5*counts[3], 3*p**4)
        assert expectation == 1+Fraction(5*(p-1)**3, 9*p**4)
    else:
        assert counts[1] == (p-1)**3
        expectation = Fraction(counts['off'], p**4)
        assert expectation == 1-Fraction(1, p)
    return dict(p=p, all_tuples=p**4, unit_determinant_zeros=(p-1)**3,
                residues_with_three_roots=counts[3], complete_majorant_mean=str(expectation))

def check_interval(B, y):
    # Toy cutoffs only. Use all b in [1,B]^4 and Z=3.
    # Both partitions are generated independently from the integer m.
    z = 3
    seen = skipped = vanishing = count = signed = absolute = large = 0
    small = Fraction(0)
    roots = {}
    by_h = Counter()
    for v, a, b, c in product(range(1, B+1), repeat=4):
        m = abs(a*b*c-v**3)
        if not m:
            continue
        seen += 1
        fac = prime_factors(m)
        active = [p for p in fac if p > z]
        if any(fac[p] > 1 or v % p == 0 for p in active):
            skipped += 1
            continue
        choices = {prod(p for p, take in zip(active, bits) if take)
                   for bits in product((0, 1), repeat=len(active))}
        left = {g for g in choices if B*B <= 2*g <= 4*B*B}
        ds = prod(p**k for p, k in fac.items() if p <= z)
        right = {m//(ds*h) for h in choices if B*B*ds*h <= 2*m <= 4*B*B*ds*h}
        assert left == right
        for g in left:
            d = m//(ds*g)
            assert d*g*ds == m and gcd(v, d) == 1
            by_h[d] += 1
            local = 1
            pweight = Fraction(1)
            qweight = 1
            for p in active:
                if d % p == 0:
                    continue
                if p not in roots:
                    roots[p] = Counter(pow(i, 3, p) for i in range(1, p))
                rho = roots[p][b*pow(a, -1, p) % p]
                local *= rho-1
                if p > y:
                    qweight *= 16
                elif p % 3 == 2:
                    pweight = Fraction(0)
                elif rho == 3:
                    pweight *= Fraction(8, 3)
            assert local**4 <= pweight**3*qweight
            signed += local
            absolute += abs(local)
            small += pweight
            large += qweight
            count += 1
            vanishing += int(local == 0)
    assert absolute**4 <= small**3*large
    assert absolute > 0 and vanishing > 0 and len(by_h) > 1
    return dict(B=B, small_cutoff=z, sieve_cutoff=y, tuples_nonzero_m=seen,
                discarded_above_cutoff=skipped, central_pairs=count, zero_terms=vanishing,
                distinct_rough_complements=len(by_h), signed_sum=signed,
                absolute_sum=absolute, small_sum=str(small), large_sum=large,
                fourth_power_left=absolute**4, fourth_power_right=str(small**3*large))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    local = [check_local(p) for p in (5, 7, 11, 13, 17, 19, 23, 29, 31)]
    print(json.dumps(dict(local=local, total=sum(r['all_tuples'] for r in local),
                          intervals=[check_interval(B, 13) for B in (8, 12, 16)]), indent=2))
