"""Exact small-box and exponent checks. Run python -I -B check-paired-quotients.py."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import gcd, isqrt
from functools import lru_cache
import json


@lru_cache(None)
def square_root_part(p):
    """Largest positive S with S^2 dividing |p|."""
    assert p
    return max(i for i in range(1, isqrt(abs(p))+1) if p % (i*i) == 0)


def squarefree_part(v):
    return abs(v)//square_root_part(v)**2


failures = Counter()
witnesses = {}


def paired(j, t, a, b, z, h, p, x, y, w, k, l, r, tag):
    S = square_root_part(p)
    E = j*j*l*r-z*z*k*k
    assert p*p*E == x*(j*j*a*b*x*y*w-j*j*z*(a*w**3+b*y**3)
                       -t*t*z**4*x**3+2*t*j*z**3*x*y*w)
    if not x:
        return
    assert z*S*S*E % x == 0
    nonsingular = ((h*k*x*x+k*k*z*z+j*j*l*r)**2 != 4*(j*z*k)**2*l*r)
    ordinary = y*w*k*l*r and h*x*x+k*z*z and nonsingular
    for loss, name in [(1, "direct"), (z, "z_only"), (S*S, "square_only")]:
        if ordinary and loss*E % x:
            key = tag+"_"+name
            failures[key] += 1
            if key not in witnesses:
                witnesses[key] = dict(jtabz=[j,t,a,b,z], normal=[x,y,w],
                                      quotients=[k,l,r], h=h, p=p, S=S, E=E)
    if not (y*w*k*l*r):
        return
    D0 = h*x*x+k*z*z
    if D0:
        assert t*z*D0 % j == 0
        assert t*t*k*k*z**6 % gcd(x, j*j) == 0
        i = gcd(x, z*S*S)
        n = abs(x)//i
        c = gcd(n, j*j)
        assert E % n == 0 and z*z*k*k % c == 0
        modulus = n//c
        residue = (z*z*k*k//c)*pow(j*j//c, -1, modulus)
        assert (l*r-residue) % modulus == 0
        assert i*c == gcd(x, z*S*S*j*j)
        assert i*c <= S*S*gcd(x, t*t*z**7*k*k)
    else:
        assert (p*l*r) % z == 0 and h % gcd(z, p) == 0
        assert (l*r) % (abs(z)//gcd(z, h)) == 0


def branch(j, t, a, b, z, h, P, p, x, y, w, k, l, m):
    assert k*p == t*z*x*x-j*y*w
    assert l*p == z*y*y-a*x*w
    assert m*p == z*w*w-b*x*y
    assert any((k, l, m))
    paired(j, t, a, b, z, h, p, x, y, w, k, l, m, "box")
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
        assert t*k*l > 0 and isqrt(t*k*l)**2 == t*k*l
        assert squarefree_part(k) == squarefree_part(h)
        assert squarefree_part(l) == squarefree_part(m) == squarefree_part(t*h)
        assert j*r % square_root_part(k) == 0
        L, R = square_root_part(l), square_root_part(m)
        assert abs(2*A)//gcd(2*A, B) == R//gcd(L, R)
        assert abs(B)//gcd(2*A, B) == L//gcd(L, R)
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


def prime_powers():
    visited = 0
    for q, e, sign, t in product((2, 3, 5, 7, 11), range(1, 7), (-1, 1), (-1, 1)):
        n = q**e
        p = sign*n
        assert square_root_part(p) == q**(e//2)
        v = q**((e+1)//2)
        for z, x, y, w in [(1, v, -v, v), (q, 2*v, v, -v),
                            (n, n, n, 1), (-n, 2*n, -n, -1)]:
            j = a = 1
            h = 9*abs(z)**13
            b = h*p+t*z**3
            assert gcd(j*a*b-t*z**3, 9*j**4*t**6*z**13) == h
            u = t*z*x*x-j*y*w
            f = z*y*y-a*x*w
            g = z*w*w-b*x*y
            assert u % p == f % p == g % p == 0
            paired(j, t, a, b, z, h, p, x, y, w, u//p, f//p, g//p, "powers")
            visited += 1
    return visited


def exponents(eps):
    beta = eps/100
    s = Q(11, 14)-eps+beta
    mu = 2-2*s-eps
    # Substitute MV > B^(3-eps) S, then M > B^mu and S >= 1.
    K = 1+beta+4*s-mu-(3-eps)
    I = 2+3*s-mu-(3-eps)
    H = 1+beta+2*s+mu-(3-eps)
    # H is used only in the full product with net M exponent -1/2.
    assert min(mu, K, I) > 0
    costs = dict(exact_a=3+s, exact_b=2+2*s, exact_c=1+3*s,
                 P_zero=2+beta+2*s, full=2+beta+2*s,
                 line=1+beta+(2+beta+2*s)/3+2*(1+beta+2*s)/3,
                 small_box=2+2*beta+2*s+mu, small_product=1+beta+3-eps,
                 zero_coordinate=1+2*beta+3*s, first_zero=2+beta+2*s,
                 other_zero=1+2*beta+3*s,
                 ordinary_a=1+beta+mu+K+2*s-mu, ordinary_b=1+beta+mu+K+2*I,
                 zero_dividend=2*beta+s+mu+K/2+2*I+H,
                 zero_discriminant_a=2*beta+s+mu+I,
                 zero_discriminant_b=2*beta+s+1+s+I/2)
    assert costs["ordinary_a"] == 8*s-3+2*beta+2*eps
    assert costs["ordinary_b"] == 14*s-7+2*beta+5*eps == 4-9*eps+16*beta
    assert costs["zero_dividend"] == 12*s-6+7*beta/2+4*eps
    assert costs["zero_discriminant_b"] == 9*s/2-Q(1, 2)+2*beta+eps
    assert all(u <= 4-eps/2 for u in costs.values())
    return dict(epsilon=str(eps), costs={key: str(v) for key, v in costs.items()})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    box = census()
    more = prime_powers()
    assert failures["box_z_only"] and failures["powers_square_only"]
    assert Q(39, 14)-Q(1, 175) == Q(278, 100)
    print(json.dumps(dict(normals=box, prime_power_cases=more,
                          failed_shortcuts=failures, witnesses=witnesses,
                          affine_endpoints=[exponents(eps) for eps in
                                            (Q(0), Q(1, 100))]), sort_keys=True, indent=2))
