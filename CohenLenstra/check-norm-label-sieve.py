"""Verify the local norm obstruction and the exact finite Selberg weight identity."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


source = run_path(str(Path(__file__).with_name("check-norm-squareclasses.py")))


def prime_table(bound):
    flags = bytearray(b"\x01") * (bound + 1)
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((bound - p*p)//p + 1)
    return [p for p in range(2, bound + 1) if flags[p]]


def prime_factors(n, primes):
    factors = []
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        factors.append(n)
    return factors


def forbidden(h, p):
    return p > 2 and h % p != 0 and pow(h, (p-1)//2, p) == p-1


def without_small_primes(label, primes):
    for p in primes:
        if label % p == 0:
            label //= p
    return label


def check_fields():
    high = 524288
    fundamental = source["negative_fundamentals"](high)
    primes = prime_table(isqrt(high))
    parts = source["squarefree_parts"](isqrt(high//3))
    total = pairs = local_tests = full_loss = large_prime_loss = 0
    example = None
    for power in range(12,19):
        low = 2**power
        by_field = source["marked_forms"](low, 2*low, fundamental)
        for d, forms in sorted(by_field.items()):
            ramified = prime_factors(d, primes)
            labels = [parts[a] for a, b in forms]
            stripped = [without_small_primes(h, [2,3,5,7]) for h in labels]
            total += len(labels)
            full_loss += len(labels) - len(set(labels))
            large_prime_loss += len(labels) - len(set(stripped))
            for h in labels:
                assert not any(forbidden(h, p) for p in ramified)
                local_tests += sum(p > 2 and h % p != 0 for p in ramified)
            for i, j in combinations(range(len(labels)), 2):
                pairs += 1
                h = labels[i] * labels[j] // gcd(labels[i],labels[j])**2
                assert not any(forbidden(h,p) for p in ramified)
                if labels[i] != labels[j] and stripped[i] == stripped[j]:
                    assert h > 1 and without_small_primes(h,[2,3,5,7]) == 1
                    if example is None:
                        example = [d,forms[i],forms[j],h,ramified]
    assert total == 67151 and full_loss == 123 and large_prime_loss > full_loss
    assert forbidden(5,23) and not forbidden(2,23)
    print(f"marks={total} pairs={pairs} markResidueTests={local_tests} "
          f"fullLabelLoss={full_loss} lossAfterRemoving2_3_5_7={large_prime_loss}")
    print("example [d, forms, nonsquare norm, ramified primes]:", example)


def check_sieve(h, cutoff):
    primes = [p for p in prime_table(cutoff) if forbidden(h,p)]
    divisors = {1: ()}
    for p in primes:
        divisors.update({p*d: factors+(p,) for d, factors in tuple(divisors.items())
                         if p*d <= cutoff})
    G = sum(Fraction(1,d) for d in divisors)
    weights = {}
    for d, factors in divisors.items():
        rest = sum(Fraction(1,k) for k in divisors if k*d <= cutoff and gcd(d,k) == 1)
        weights[d] = (-1)**len(factors)*prod(Fraction(p+1,p) for p in factors)*rest/G
    assert weights[1] == 1 and all(abs(weight) <= 1 for weight in weights.values())
    local_mean = sum(weight*weights[e]/prod(p+1 for p in set(divisors[d]+divisors[e]))
                     for d, weight in weights.items() for e in weights)
    assert local_mean == 1/G
    for n in range(1,6*cutoff):
        bound = sum(weight for d,weight in weights.items() if n % d == 0)**2
        assert int(all(n % p for p in primes)) <= bound
    print(f"H={h} R={cutoff} supportedDivisors={len(divisors)} exactMainFactor={local_mean}")


if __name__ == "__main__":
    check_fields()
    for h, cutoff in [(2,60),(3,80),(5,100),(6,125)]:
        check_sieve(h, cutoff)
    print("PASS rational norm exclusions, discarded labels and exact Selberg majorants")
