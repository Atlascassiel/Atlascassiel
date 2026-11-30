"""Exact group counts with a torsion weight and a bound on the sum of squared ranks."""

import math
from fractions import Fraction
from itertools import islice


def counts_at_bounds(prime, bounds):
    largest = max(bounds)
    tails = [1] + [0] * largest
    counts = dict.fromkeys(bounds, 0)
    for r in range(1, math.isqrt(largest) + 1):
        square = r*r
        for n in range(square, largest+1):
            tails[n] += tails[n-square]
        reward = prime**r - 1
        for v in bounds:
            if square <= v:
                counts[v] += reward * sum(islice(tails, v-square+1))
    return counts


def direct_count(prime, bound):
    # Remove the highest column. Recursion enumerates all nonincreasing tails.
    def tails(budget, largest):
        result = 1
        for h in range(1, min(largest, math.isqrt(budget))+1):
            result += tails(budget-h*h, h)
        return result
    return sum((prime**r-1)*tails(bound-r*r,r) for r in range(1, math.isqrt(bound)+1))


def zeta_three_halves():
    # Integral tail with the first two Euler--Maclaurin corrections.
    n = 10000
    return sum(j**(-1.5) for j in range(1,n)) + 2/math.sqrt(n) + n**(-1.5)/2 + n**(-2.5)/8


def capacities(prime, v):
    """Enclose S(d)/d and the rank-one-compensation capacity for d=w(1)/p^v."""
    limit = prime**v
    cutoff = v
    heights = 0
    while prime**cutoff <= limit * 2**heights or cutoff == v:
        cutoff += 1
        while (heights+1)**3 <= 3*cutoff:
            heights += 1
    # At square weight n the number of distinct heights is at most (3n)^(1/3).
    # The lower bound p^n/2^floor((3n)^(1/3)) increases with n.
    def partitions(budget, maximum, columns, weight):
        if columns:
            yield columns, weight
        for h in range(1,min(maximum,math.isqrt(budget))+1):
            yield from partitions(budget-h*h,h,columns+(h,),weight+h*h)
    corrections = [Fraction(0), Fraction(0)]
    active = 0
    for columns,weight in partitions(cutoff-1,math.isqrt(cutoff-1),(),0):
        aut = prime**weight
        for left,right in zip(columns,columns[1:]+(0,)):
            for j in range(1,left-right+1):
                aut = aut // prime**j * (prime**j-1)
        if aut >= limit:
            continue
        surplus = Fraction(limit,aut)-1
        rank = columns[0]
        corrections[0] += (prime**rank-1)*surplus
        corrections[1] += (prime**rank-prime)*surplus
        active += 1
    terms = v+30
    upper = math.prod(1-Fraction(1,prime**j) for j in range(1,terms+1))
    lower = upper * (1-Fraction(1,(prime-1)*prime**terms))
    caps = []
    for constant in (lower,upper):
        caps.append((limit/constant-corrections[0],
                     limit*(Fraction(2-prime,1)/constant+prime-1)-corrections[1]))
    one, both = [tuple(sorted(pair)) for pair in zip(*caps)]
    assert 0 < both[0] <= both[1] <= one[0] <= one[1]
    assert one[1]-one[0] < Fraction(1,10**10)
    return active,one,both


if __name__ == "__main__":
    small = list(range(1, 81))
    for p in (3,5,7,11):
        counts = counts_at_bounds(p, small)
        assert all(counts[v] == direct_count(p,v) for v in small)
    print("320 exact counts agree with independent enumeration")
    a = math.log(3)
    A = math.sqrt(math.pi)*zeta_three_halves()/2
    c = A*math.sqrt(2/a)
    K = math.exp(-A*A/(4*a*a))/(2*math.pi*math.sqrt(2*a))
    bounds = (256, 1024, 4096, 16384, 65536)
    counts = counts_at_bounds(3,bounds)
    print(f"p=3, c={c:.10f}, K={K:.10f}, inverse constant={math.exp(-a/2)/K:.10f}")
    for v in bounds:
        # Integer numerator is exact. Only the asymptotic comparison is floating point.
        log_scale = a*math.sqrt(v) + c*v**0.25 - math.log(v)/4
        normalized = math.exp(math.log(counts[v])-log_scale)
        print(f"V={v:6}, log(C)={math.log(counts[v]):.8f}, C / leading term={normalized/K:.8f}")
    test_bounds = (12,36,72,108)
    exact = counts_at_bounds(3,test_bounds)
    for v in test_bounds:
        active,one,both = capacities(3,v)
        print(f"V={v:3}, active groups={active}, S/(d C(V))={float(one[0]/exact[v]):.8f}, "
              f"two-sided construction / S={float(both[0]/one[1]):.8f}")
