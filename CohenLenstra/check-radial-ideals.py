"""Regroup the Gaussian sums and test the finite equality rule on ideal data.
Run python -I -B check-radial-ideals.py from this directory.
"""
from collections import Counter
from decimal import Decimal as Z, getcontext
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from pathlib import Path
import json
import runpy

R = runpy.run_path(str(Path(__file__).resolve().parent / "check-rank-two-reconstruction.py"))
ideals = R["ideals"]
getcontext().prec = 44
PI = Z("3.14159265358979323846264338327950288419716939937510")
LIMIT = 24
SMALL = 3


def direct(t):
    # The argument t is at least 1/2 in this call.
    return 2*sum((-PI*k*k*t/2).exp()-2*(-2*PI*k*k*t).exp() for k in range(1, 14))


@lru_cache(None)
def weight(d, n):
    t = 2*Z(n)/Z(d).sqrt()
    w = direct(t) if t >= Z("0.5") else 1-2*(2/t).sqrt()*sum(
        (-PI*k*k/(2*t)).exp()-(-2*PI*k*k/t).exp() for k in range(1, 14))
    assert 0 < w <= 1
    return w


def representatives(d, form, limit):
    """Enumerate primitive elements of the conjugate ideal modulo sign."""
    a, b = form
    c, rem = divmod(d+b*b, 4*a)
    assert not rem
    bound = isqrt(d*limit**2)//2
    # 4a*N = (2a*x-b*y)^2+d*y^2
    found = set()
    for y in range(isqrt(4*a*bound//d)+1):
        R0 = isqrt(4*a*bound-d*y*y)
        for x in range(-((R0-b*y)//(2*a)), (R0+b*y)//(2*a)+1):
            if (y == 0 and x <= 0) or gcd(x, y) != 1:
                continue
            n = a*x*x-b*x*y+c*y*y
            assert 1 <= n <= bound
            g, i, j = ideals["extended_gcd"](y, x)
            assert g == 1
            r = (i*(2*a*x-b*y)+j*(b*x-2*c*y)+n) % (2*n)-n
            assert (r*r+d) % (4*n) == 0
            assert (n, r) not in found
            found.add((n, r))
            reduced = ideals["reduced_form"](d, d % 2, R["as_ideal"](d, (n, r)))
            assert reduced[:2] == form, (d, form, n, r, reduced)
    return sorted(found)


def test_pairs(d, rows, counts, examples):
    for i, k in combinations_with_replacement(range(len(rows)), 2):
        f, (a, b), (w, q) = rows[i]
        g, (A, B), (u, v) = rows[k]
        N = a*A
        T = (w*u+d*q*v)//2
        H = (q*u-w*v)//2
        assert T*T+d*H*H == 4*N**3
        roots = []
        for s in range(-SMALL, SMALL+1):
            if H != s*(3*N-d*s*s):
                continue
            factor = N-d*s*s
            assert T*T == (4*N-d*s*s)*factor**2
            if not factor:
                counts["singular_roots_skipped"] += 1
                continue
            l, rem = divmod(T, factor)
            assert not rem and l*l+d*s*s == 4*N
            gamma = (l, s)
            assert R["multiply"](d, R["multiply"](d, gamma, gamma), gamma) == (T, H)
            roots.append(s)
        assert bool(roots) == (f == g), (d, f, g, roots)
        assert len(roots) <= 1
        if not roots:
            counts["distinct_classes"] += 1
        elif i != k:
            assert roots[0]
            counts["same_class_different_ideals"] += 1
            if "repeat" not in examples:
                examples["repeat"] = dict(D=-d, reduced=f, ideals=[[a, b], [A, B]],
                                          generators=[[w, q], [u, v]], T=T, H=H,
                                          N=N, s=roots[0])
        else:
            counts["identical_ideal"] += 1


def triple(d, chosen):
    norms = [item[0][0] for item in chosen]
    alpha = [item[1] for item in chosen]
    P = norms[0]*norms[1]*norms[2]
    multiply = R["multiply"]
    target = multiply(d, multiply(d, alpha[0], alpha[1]), alpha[2])
    found = []
    for v in range(isqrt(4*P//d)+1):
        root = isqrt(4*P-d*v*v)
        if root*root + d*v*v != 4*P:
            continue
        for u in sorted({root, -root} if v else {root}):
            beta = u, v
            cube = multiply(d, multiply(d, beta, beta), beta)
            if cube == target or cube == (-target[0], -target[1]):
                found.append((u, v, cube == target))
    assert len(found) == 1
    u, v, same_sign = found[0]
    if not same_sign:
        alpha[0] = tuple(-c for c in alpha[0])
    if not v:
        return "v_zero"
    q = [g[1] for g in alpha]
    m = q[0]*q[1]*q[2]-v**3
    if not m:
        return "m_zero"
    n = []
    for Y, (w, a) in zip(norms, alpha):
        z, rem = divmod(v*w-u*a, 2*Y)
        assert not rem
        n.append(z)
    if not all(n):
        return "coordinate_zero"
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        assert q[i]*n[j]*n[k]-v*n[i]**2 == m*norms[i]
        H, rem = divmod(q[i]*alpha[j][0]-alpha[i][0]*q[j], 2)
        assert not rem
        assert m*H == q[j]*n[i]**3-q[i]*n[j]**3
        assert all(H != s*(3*norms[i]*norms[j]-d*s*s) or norms[i]*norms[j] == d*s*s
                   for s in range(-SMALL, SMALL+1))
    a, b, c = q
    x, y, z = n
    S = x**3*b*c+y**3*a*c+z**3*a*b
    T = x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
    N = x*y*z
    F = S*S-6*v*v*N*S-4*m*T+3*v*N*N*(4*a*b*c-v**3)
    assert F == -d*m**4 and u*m*m == v*S-N*(2*a*b*c+v**3)
    return "recovered"


def test_triples(d, labels, rows, counts):
    options = {f: [(form, alpha) for g, form, alpha in rows if f == g]
               for f, _, _ in rows}
    for plane in R["all_planes"](d, labels):
        counts["planes"] += 1
        for omitted in plane:
            f, g, h = [label for label in plane if label != omitted]
            choices = []
            for sign in (1, -1):
                G = g[0], g[1]*sign
                H = R["inverse"](R["compose"](d, f, G))
                if R["line"](H) == h:
                    choices.append((f, G, H))
            assert len(choices) == 1
            classes = choices[0]
            counts["omissions"] += 1
            for chosen in product(*(options[f] for f in classes)):
                counts[triple(d, chosen)] += 1


def census():
    counts = Counter()
    examples = {}
    pairs = R["planes"]["pairs"]
    flags = pairs["fundamentals"](2**17)
    fields = []
    for i in range(10, 17):
        table = pairs["marked_forms"](2**i, 2**(i+1), flags)
        fields.extend(d for d, labels in table.items() if len(labels) >= 2)
    assert len(fields) == 310
    worst = Z(0)
    masses = {}
    for d in sorted(fields)+[3321607, 3640387]:
        labels = R["planes"]["order_three_lines"](d, None)
        counts["fields"] += 1
        rows = []
        for a, b in labels:
            for sign in (1, -1):
                form = a, sign*b
                ideals_in_class = representatives(d, form, LIMIT)
                counts["classes"] += 1
                counts["primitive_ideals"] += len(ideals_in_class)
                mass = sum(weight(d, n) for n, _ in ideals_in_class)
                assert 0 < 1-mass < Z("1e-14")
                if 1-mass > worst:
                    worst = 1-mass
                    examples["largest_deficit"] = dict(D=-d, form=form, count=len(ideals_in_class),
                                                       mass=str(mass))
                if d == 45131:
                    masses[str(form)] = str(mass)
                for n, r in ideals_in_class:
                    if 4*n*n <= SMALL*SMALL*d:
                        gen = R["cube_generator"](d, (n, r))
                        assert gen[0]**2+d*gen[1]**2 == 4*n**3
                        rows.append((form, (n, r), gen))
        test_pairs(d, rows, counts, examples)
        test_triples(d, labels, rows, counts)
    return dict(counts=counts, examples=examples, max_observed_deficit=str(worst),
                masses_at_minus_45131=masses, digits=getcontext().prec,
                weight_limit=LIMIT, equality_test_limit=SMALL)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print(json.dumps(census(), indent=2, sort_keys=True))
