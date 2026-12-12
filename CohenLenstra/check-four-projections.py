"""Exact checks for FourProjections.md. Run python -I -B check-four-projections.py."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
import json


def cubic(a, v, w):
    return sum(t*x**3 for t, x in zip(a, w))-3*v*prod(w)


def shifts(a, x):
    return tuple(prod(a[:i]+a[i+1:])-x[i]**3 for i in range(4))


def check_projection(a, x, i):
    P = shifts(a, x)[i]
    G = cubic(a[:i]+a[i+1:], x[i], x[:i]+x[i+1:])
    assert P*a[i] == G


def tangent_tests():
    cnt, ex = Counter(), {}
    # Construct tangent points by rational parameters. Test all three transferred
    # roots, the difference quotient and the full integral symmetric equation.
    values = tuple(v for v in range(-3, 4) if v)
    for l, k, h in product(values, repeat=3):
        g = l*k*h
        for a, b, v in product(values, repeat=3):
            A, B, V = a*l**3, b*k**3, v*g
            C = 3*V-A-B
            if not C or C % h**3 or A*B*C == V**3:
                continue
            c = C//h**3
            short = l, k, h
            abc = a, b, c
            P = prod(abc)-v**3
            assert not cubic(abc, v, short)
            for t in (Q(-2), Q(1), Q(1, 2), Q(-1, 3)):
                n = Q(1)
                x, y, z = l*(n+t*(B-V)/g), k*(n-t*(A-V)/g), h*n
                d = t**3*(A-B)-3*g*t**2*n
                if any(q.denominator != 1 for q in (x, y, z, d)) or not d:
                    continue
                x, y, z, d = map(int, (x, y, z, d))
                a4, x4 = (a, b, c, d), (x, y, z, v)
                u = x, y, z
                up, down = [tuple(U+i*L for U, L in zip(u, short)) for i in (1, -1)]
                assert cubic(abc, v, up)-P*d == -3*g*t*t*P
                assert cubic(abc, v, up)+cubic(abc, v, down) == 2*P*d
                cnt["tangents"] += 1
                if (3*g*t*t).denominator != 1:
                    cnt["nonintegral_slope"] += 1
                    continue
                cnt["integral_slope"] += 1
                p, q = t.numerator, t.denominator
                assert 3*g % (q*q) == 0
                roots = ((-p*k, p*h, q), (p*l, -p*h, q), (-p*l, p*k, q))
                for i, root in enumerate(roots):
                    assert cubic(a4[:i]+a4[i+1:], x4[i], root) == 0
                    cnt["transferred"] += 1
                for i in range(4):
                    check_projection(a4, x4, i)
                if q > 1:
                    cnt["rational_slope_parameter"] += 1
                    ex.setdefault("fraction", dict(a=a4, x=x4, short=short, beta=str(t), roots=roots))
    return dict(counts=cnt, examples=ex)


def flex_tests():
    cnt = Counter()
    for l, k, a, v, z in product(range(-3, 4), repeat=5):
        if not l*k*a*z or a*l**3 % k**3:
            continue
        b, A, V = -a*l**3//k**3, a*l**3, v*l*k
        Y = Q(2)
        X = Y+Q(V*z, A)
        d = -Q((l*k*z)**3, A**2)
        if d.denominator > 1 or (l*X).denominator > 1:
            continue
        for c in (-2, -1, 1, 2):
            P = a*b*c-v**3
            if P:
                assert cubic((a, b, c), v, (l*X, k*Y, z)) == P*d
                assert d/a == (-Q(k*z, a*l))**3
                assert b/a == (-Q(l, k))**3
                cnt['flex'] += 1
    return cnt


def exhaustive():
    H = 4
    X = range(-H, H+1)
    A = [t for t in X if t]
    table = [(w, tuple(x**3 for x in w), 3*prod(w)) for w in product(X, repeat=4)]
    cnt = Counter()
    for av in product(A, repeat=4):
        n = prod(av)
        a, b, c, d = av
        for xvec, (i, j, k, m), mix in table:
            if n+mix != a*i+b*j+c*k+d*m:
                continue
            cnt['quartics'] += 1
            ps = shifts(av, xvec)
            for index in range(4):
                cnt['projected'] += 1
                check_projection(av, xvec, index)
                if not ps[index]:
                    cnt['zero_modulus'] += 1
                if not xvec[index]:
                    cnt['diagonal'] += 1
            assert a*ps[0]+b*ps[1]+c*ps[2] == d*(2*a*b*c+m)-mix
            assert (2*a*b*c+m)**3-27*m*(a*b*c)**2 == (8*a*b*c+m)*(a*b*c-m)**2
            if not any(ps[:3]):
                cnt["simultaneous_zero"] += 1
                assert not (8*a*b*c+m)*(a*b*c-m)
                if a*b*c != m:
                    cnt['second_branch'] += 1
            if not ps[3]:
                continue
            for idx in range(3):
                u = xvec[idx]
                l = abs(ps[idx])
                if not u*l:
                    continue
                j0 = (idx+1) % 3
                j1 = (idx+2) % 3
                M = d*av[j0]
                N = abs(M*av[j1]*u*l)
                rad, t = 1, N
                for p in range(2, l+H+1):
                    if t % p == 0:
                        rad *= p
                        while t % p == 0:
                            t //= p
                rad *= t
                rem = l
                while (g := gcd(M, rem)) > 1:
                    rem //= g
                full = l//rem
                assert N % (rad*full) == 0
                cnt['shared_test'] += 1
                if full > gcd(M, l):
                    cnt['higher_multiplicity'] += 1
    return dict(height=H, candidates=len(A)**4*len(table), counts=cnt)


def slab_tests():
    cnt = Counter()
    for i, h, f, t, c in product((-2, -1, 1, 2), repeat=5):
        a, b, r = f*h**3, f*i**3, Q(i, h)
        t = Q(t, h)
        v = a*r*t
        P = a*b*c-v**3
        for x, y, z in product((-2, 0, 1), repeat=3):
            G = cubic((a, b, c), v, (x, y, z))
            L = x+r*y+t*z
            square = (x-r*y)**2+(x-t*z)**2+(r*y-t*z)**2
            assert a*a*b*L*square == 2*(a*b*G-P*z**3)
            cnt['slab'] += 1
            if L == 0:
                cnt['plane'] += 1
            if square == 0:
                cnt['line'] += 1
    return cnt


def scale_tests():
    cnt = Counter()
    for s in (-6, -2, -1, 1, 2, 6):
        for a, b, c, v, x, y, z in product(range(-2, 3), repeat=7):
            m = a*b*c-v**3
            val = s*cubic((a, b, c), v, (x, y, z))
            if not a*b*c*m*val or val % m:
                continue
            j = val//m
            av, xv = (s*a, s*b, s*c, j), (s*x, s*y, s*z, s*v)
            assert shifts(av, xv) == (s*s*(j*b*c-s*x**3), s*s*(j*a*c-s*y**3),
                                      s*s*(j*a*b-s*z**3), s**3*m)
            for i in range(4):
                check_projection(av, xv, i)
            cnt['scaled'] += 1
    return cnt


def exponents():
    e = [0]*4
    rows = []
    for i, u in enumerate((5, 2, 2, 2)):
        S = sum(e)
        coeff = [3*t for t in e]
        width = [S-t for t in e]
        vec = width[:i]+width[i+1:]
        assert sum(vec) == 2*S and width[i] == S and coeff[i] == 0
        if i:
            assert S+sum(sorted(vec)[1:])-2*S == 5
            assert 3*S-2*(S+u) >= 1
        rows.append(dict(phase=i+1, coefficient=coeff, vector=width, cost=2*S))
        e[i] = u
    radius = min(min(3*x, sum(e)-x) for x in e)
    assert 4*radius-2*sum(e) == 2
    return dict(rows=rows, last_gain=2)


if __name__ == '__main__':
    assert __debug__
    print(json.dumps(dict(tangent=tangent_tests(), flex=flex_tests(),
                          quartic=exhaustive(), scale=scale_tests(), slab=slab_tests(), bounds=exponents()),
                     indent=2, sort_keys=True))
