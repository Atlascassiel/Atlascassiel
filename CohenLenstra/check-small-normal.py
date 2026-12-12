"""Exact small-box and exponent checks. Run python -I -B check-small-normal.py."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import gcd, isqrt
import json


def branch(j, t, a, b, z, h, P, p, x, y, w, k, l, m):
    assert k*p == t*z*x*x-j*y*w
    assert l*p == z*y*y-a*x*w
    assert m*p == z*w*w-b*x*y
    assert any((k, l, m))
    D0 = h*x*x+k*z*z
    assert D0*y*w+j*z*(l*w*w+m*y*y) == j*p*l*m
    assert t*z*D0 == j*(h*y*w+k*a*b)
    if not x*y*w:
        if not x:
            assert (z*(y*y if y else w*w)) % p == 0
        else:
            assert t*z*x*x % p == 0
        return "zero_coordinate"
    if not k:
        assert j*y*w == t*z*x*x
        return "first_zero"
    if not l*m:
        if not l:
            assert z*y*y % w == 0
        if not m:
            assert z*w*w % y == 0
        return "other_zero"
    A, B, C = j*z*k*m, h*k*x*x+k*k*z*z+j*j*l*m, j*z*k*l
    D = j*t*z*l*m*x*x
    disc = B*B-4*A*C
    assert A*y*y+B*y*w+C*w*w == D
    assert (2*A*y+B*w)**2-disc*w*w == 4*A*D
    if not disc:
        assert B % (2*j*z*k) == 0
        r = B//(2*j*z*k)
        assert r*r == l*m
        assert -h*k*x*x == (k*z-j*r)**2
        assert isqrt(-h*k)**2 == -h*k
        return "zero_discriminant"
    if D0 == 0:
        return "zero_dividend"
    assert t*z*D0 % j == 0
    assert P % h == 0 and (t*z*x*x-j*y*w)//k == p
    return "ordinary"


def census():
    vals = [i for i in range(-3, 4) if i]
    counts, examples = Counter(), {}
    total = 0
    normals = [n for n in product(range(-3, 4), repeat=3) if n > (0, 0, 0)]
    for j, t, a, b, z in product(vals, vals, vals, vals, (-2, -1, 1, 2)):
        P = j*a*b-t*z**3
        if not P:
            continue
        h = gcd(P, 9*j**4*t**6*z**13)
        assert 9*t**10*z**25 % h == 0
        p = P//h
        for x, y, w in normals:
            total += 1
            u, v, r = t*z*x*x-j*y*w, z*y*y-a*x*w, z*w*w-b*x*y
            if u % p or v % p or r % p:
                continue
            k, l, m = u//p, v//p, r//p
            name = branch(j, t, a, b, z, h, P, p, x, y, w, k, l, m)
            counts[name] += 1
            if name not in examples:
                examples[name] = dict(jtabz=[j,t,a,b,z], normal=[x,y,w],
                                      quotients=[k,l,m], h=h, signed_modulus=p)
    assert len(counts) == 6
    return dict(tested=total, admitted=sum(counts.values()), counts=counts, examples=examples)


def exponents(eps):
    beta = eps/100
    s = Q(25, 36)-eps+beta
    mu = 2-2*s-eps
    rho = 5-4*s-2*eps
    K = 1+beta+4*s-2*mu-rho
    I = 2+3*s-2*mu-rho
    upper = (1+beta+4*s-rho)/2
    assert K == 12*s-8+beta+4*eps and I == 11*s-7+4*eps
    assert min(mu, rho, K, I) > 0
    costs = dict(exact_a=3+s, exact_b=2+2*s, exact_c=1+3*s,
                 full=1+2*beta+4*s, line=2+7*beta/3+8*s/3,
                 zero_coordinate=1+2*beta+3*s, first_zero=1+2*beta+4*s,
                 other_zero=2*beta+2*s+1+3*s-mu,
                 small_box=2+2*beta+2*s+mu,
                 small_modulus_a=2*beta+2*s+(1+beta+4*s)/2,
                 small_modulus_b=1+beta+(1+beta+4*s+rho)/2,
                 zero_discriminant=2*beta+2*s+K/2+I+1+s,
                 zero_dividend=2*beta+2*s+K+2*I+upper,
                 ordinary=1+beta+2*s+K+2*I)
    assert costs["ordinary"] == 36*s-21+2*beta+12*eps
    assert all(u <= 4-eps/2 for u in costs.values())
    return dict(epsilon=str(eps), costs={key: str(v) for key, v in costs.items()})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    print(json.dumps(dict(normals=census(), affine_endpoints=[exponents(eps) for eps in
                          (Q(0), Q(1, 100))]), sort_keys=True, indent=2))
