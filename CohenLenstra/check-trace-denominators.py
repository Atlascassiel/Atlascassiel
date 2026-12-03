"""Verify the local trace densities, allowed denominators and the Euler product."""

from fractions import Fraction
from math import isqrt, prod


def prime_factors(value):
    factors = {}
    p = 2
    while p*p <= value:
        while value % p == 0:
            factors[p] = factors.get(p, 0) + 1
            value //= p
        p += 1
    if value > 1:
        factors[value] = 1
    return factors


def valuation(value, p):
    exponent = 0
    while value % p == 0:
        exponent += 1
        value //= p
    return exponent


def passes_ideal(m, n, factors):
    norm = m*m-m*n+n*n
    for p,k in factors.items():
        if m % p == 0 and n % p == 0:
            return False
        if p == 3:
            if (2*k-valuation(norm,p)) % 3:
                return False
        elif p % 3 == 2:
            if k % 3:
                return False
        else:
            other = max(0, k-valuation(norm,p))
            if max(2*k,other) % 3 or max(2*other,k) % 3:
                return False
    return True


def local_density(p, e):
    y = Fraction(1,p)
    if p % 3 == 2:
        return 1-y*y
    t = 3*e//2
    allowed = (1-y)*sum((y**r for r in range(3,t+1,3)), Fraction())+y**(t+1)
    return (1-y)**2+2*(1-y)*allowed


def check_local_factors():
    for p,e in [(2,1),(5,1),(7,1),(7,2),(13,1),(19,1)]:
        t = 3*e//2
        modulus = p**(t+1) if p%3 == 1 else p
        if modulus <= 400:
            actual = sum(passes_ideal(m,n,{p:3*e})
                         for m in range(modulus) for n in range(modulus))
        else:
            # The split coordinates are independent. Count all residue pairs
            # by their truncated valuations, including the zero residue.
            counts = [modulus//p**r-modulus//p**(r+1) for r in range(t+1)]+[1]
            actual = 0
            for i,ci in enumerate(counts):
                for j,cj in enumerate(counts):
                    a,b = max(0,3*e-i),max(0,3*e-j)
                    # A valuation above t has the same decision as t+1.
                    if min(i,j)==0 and max(2*a,b)%3==0 and max(2*b,a)%3==0:
                        actual += ci*cj
        assert Fraction(actual,modulus**2) == local_density(p,e)
    for k,expected in [(1,0),(2,2),(3,6),(4,0),(5,2),(6,6)]:
        assert sum(passes_ideal(m,n,{3:k}) for m in range(3) for n in range(3))==expected


def denominator_census(height):
    counts = {}
    for h in range(1,height+1):
        factors = prime_factors(h)
        total = sum(passes_ideal(m,n,factors)
                    for m in range(-height,height+1) for n in range(-height,height+1))
        if total:
            counts[h] = total
    predicted = {k*d**3 for k in (1,9) for d in range(1,height+1) if k*d**3<=height}
    assert set(counts) == predicted
    return sum(counts.values()),sorted(counts)


def partial_product(bound):
    primes = [p for p in range(2,bound+1) if p != 3 and
              all(p % n for n in range(2,isqrt(p)+1))]
    factors = []
    for p in primes:
        # Terms beyond the cutoff contribute less than 1e-16 per prime.
        term = 1/p
        total = 1.0
        e = 1
        while term>1e-17:
            total += term*float(local_density(p,e))
            term /= p
            e += 1
        factors.append((1-1/p)*total)
    return 4*(8/9+2/(9*9**(1/3)))*prod(factors)


def check_cusp_coordinates():
    for q in (5,7,11):
        modulus = q**3
        inverse_three = pow(3,-1,modulus)
        images = set()
        forced = 0
        for i in range(q*q):
            a = 3+q*i
            inverse = pow(a+1,-1,modulus)
            v = (a-3)*inverse*inverse_three % modulus
            for j in range(q*q):
                r = q*j*inverse % modulus
                p = (v-r*r*inverse_three) % modulus
                constant = (2*r**3*inverse_three**3-r*v*inverse_three+r*inverse_three) % modulus
                assert p%q == constant%q == 0
                images.add((p,constant))
                if constant:
                    vp = valuation(p,q) if p else 3
                    vc = valuation(constant,q)
                    forced += 3*vp>2*vc and vc%3!=0
        assert len(images) == q**4
        assert forced == (q-1)*(q**3+q)


if __name__ == "__main__":
    check_local_factors()
    check_cusp_coordinates()
    print("Cusp coordinates give the predicted ramification counts modulo 5^3, 7^3 and 11^3.")
    print("Local densities agree with residue counts at 2, 3, 5, 7, 13 and 19.")
    for h in (16,36,80):
        count,allowed = denominator_census(h)
        print(f"Height {h}: {count} traces pass the ideal test; denominators {allowed}")
    print(f"Coefficient with Euler product truncated at 2000: {partial_product(2000):.8f}")
