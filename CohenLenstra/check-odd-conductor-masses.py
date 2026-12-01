"""Check local masses for primitive odd powers against exact residue counts."""

from collections import defaultdict
from fractions import Fraction as F


def power_state(p, e, y, a, x, D):
    if p == 2:
        if D % 4 != 1 and D % 16 not in (8, 12):
            return None
    elif D % (p*p) == 0:
        return None
    r = p if a % p == D % p == 0 else 1
    if r > 1 and a % (p*p) == 0:
        return None
    content = r**e
    if x % content or y % content:
        return None
    u, v = x//content, y//content
    if p == 2 and (u-(D%2)*v) % 2:
        return None
    if v % p == 0:
        if a % p == 0:
            return None
        if p == 2:
            if (u-(D%2)*v) % 4 == 0:
                return None
        elif u % p == 0:
            return None
    if D % p == 0:
        return 3 if p == 2 and D % 16 == 8 else 2
    if p == 2:
        return 0 if D % 8 == 1 else 1
    return 0 if pow(D, (p-1)//2, p) == 1 else 1


def predicted_masses(p, k, h):
    e = (k-1)//2
    base = 1-F(2,p*p)+F(1,p**3)
    if h == 0:
        mass, ramified = base, F((p-1)**2, p**3)
    else:
        unit = (1-F(1,p)) * (1-F(1,p*p))
        extra = (1-F(1,p)) * F(p**e,p*p) if h == e else F(0)
        mass, ramified = (unit+extra)/p**(2*h), (unit/(p+1)+extra)/p**(2*h)
    weights = [(mass-ramified)/2]*2
    return weights + ([ramified/2]*2 if p == 2 else [ramified])


def check_box(p, k, h):
    e, y = (k-1)//2, p**h
    period = y*y*(16 if p == 2 else p*p)
    roots = defaultdict(list)
    for x in range(period):
        roots[x*x % (y*y)].append(x)
    counts = [0]*(4 if p == 2 else 3)
    integral = 0
    for a in range(period):
        four_norm = 4*a**k
        for x in roots[four_norm % (y*y)]:
            integral += 1
            D = (x*x-four_norm)//(y*y)
            state = power_state(p,e,y,a,x,D)
            if state is not None:
                counts[state] += 1
    assert counts == [period**2*m for m in predicted_masses(p,k,h)]
    print("p/k/h/period/integral/accepted",p,k,h,period,integral,counts)
    return integral, period**2


def check_weight_averages():
    for k in (3,5,7,9,11,15,25,27):
        e = (k-1)//2
        for p in (2,3,5,7,11,17,31):
            # After e the local formula is constant after multiplication by y^2.
            total = [F(0)]*(4 if p == 2 else 3)
            for h in range(e+2):
                density = F(1,p**h) * (1 if h == e+1 else 1-F(1,p))
                for i,m in enumerate(predicted_masses(p,k,h)):
                    total[i] += density*p**(2*h)*m
            norm = (1-F(1,p*p))**2
            assert sum(total) == norm
            assert total[0] == total[1] == norm*F(p,2*(p+1))
            assert sum(total[2:]) == norm/(p+1)
            if p == 2:
                assert total[2] == total[3]


if __name__ == "__main__":
    cases = [(2,5,h) for h in range(4)] + [(3,5,h) for h in range(3)]
    cases += [(5,5,1),(2,7,2),(2,7,3),(2,7,4),(3,7,3)]
    cases += [(2,9,3),(2,9,4),(2,11,5),(3,15,1)]
    checked = [check_box(*row) for row in cases]
    check_weight_averages()
    print("PASS odd conductor masses",len(cases),
          sum(t[0] for t in checked),"integral pairs in",sum(t[1] for t in checked),
          "cells and 56 exact averaged distributions")
