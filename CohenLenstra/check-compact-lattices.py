"""Exact checks for CompactLattices.md. Run python -I -B check-compact-lattices.py."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parent
radial = runpy.run_path(str(root / "check-radial-ideals.py"))
R = radial["R"]
factors = runpy.run_path(str(root / "check-conductor-rays.py"))["factors"]
L = 3


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def length(a):
    return max(map(abs, a))


def generators(d, chosen):
    ys = tuple(u[0][0] for u in chosen)
    alpha = tuple(u[1] for u in chosen)
    mul = R["multiply"]
    target = mul(d, mul(d, *alpha[:2]), alpha[2])
    for v in range(isqrt(4*prod(ys)//d)+1):
        a = isqrt(4*prod(ys)-d*v*v)
        if a*a+d*v*v != 4*prod(ys):
            continue
        for u in (a, -a):
            beta = u, v
            cube = mul(d, mul(d, beta, beta), beta)
            if cube == target:
                return ys, beta, alpha
            if cube == (-target[0], -target[1]):
                return ys, beta, ((-alpha[0][0], -alpha[0][1]), *alpha[1:])
    raise ValueError((d, chosen))


def data(d, chosen):
    ys, (u, v), alpha = generators(d, chosen)
    q = tuple(a for w, a in alpha)
    m = prod(q)-v**3
    n = tuple((v*w-u*a)//(2*y) for y, (w, a) in zip(ys, alpha))
    for i, (w, a) in enumerate(alpha):
        assert v*w-u*a == 2*n[i]*ys[i]
        assert m*ys[i] == a*n[i-2]*n[i-1]-v*n[i]**2
    return ys, v, alpha, q, m, n


def hesse(v, q, h):
    return sum(a*x**3 for a, x in zip(q, h))-3*v*prod(h)


@lru_cache(maxsize=None)
def wedge(d, y, Y, p, P):
    w, q = p
    W, Q = P
    H = (q*W-w*Q)//2
    roots = [s for s in range(-L, L+1) if H == s*(3*y*Y-d*s*s) and y*Y != d*s*s]
    assert len(roots) == 1
    return roots[0]


def repeated(d, chosen, cnt, examples):
    ys, v, alpha, q, m, n = data(d, chosen)
    h = tuple(wedge(d, ys[i-2], ys[i-1], alpha[i-2], alpha[i-1]) for i in range(3))
    assert hesse(v, q, h) == 0 and dot(h, n) == 0
    cnt["repeated_triples"] += 1
    if not length(h):
        assert len(set(chosen)) == 1 and not length(n) and not m
        cnt["all_identical"] += 1
        return
    assert length(h) <= L
    cnt["nonzero_hesse_vector"] += 1
    if v*m*prod(n):
        cnt["repeated_nondegenerate"] += 1
        ex = dict(D=-d, primary=[v, *q], auxiliary=n, h=h, m=m,
                  dot=dot(h, n), ideals=[c[0] for c in chosen])
        r = prod(p for p, e in factors(abs(m)).items() if e == 1 and p > 2 and v % p)
        assert gcd(n[0], r) == 1 and dot(h, n) % r == 0
        cnt["repeated_perpendicular"] += 1
        if length(h) == 1:
            cnt["unit_perpendicular"] += 1
        if r > examples.get("largest_repeated_r", {}).get("r", 0):
            examples["largest_repeated_r"] = dict(ex, r=r)
        if len(set(chosen)) == 3:
            cnt["three_distinct_ideals"] += 1
            examples.setdefault("three_distinct", ex)


def shortest(r, n):
    # Infinity norm. A cube of (h+1)^3 > r integer points forces a collision.
    x, y, z = n
    assert gcd(x, r) == 1
    h = 1
    while (h+1)**3 <= r:
        h += 1
    inv = pow(x, -1, r)
    a, b = -inv*y % r, -inv*z % r
    ans = (r, 0, 0)
    size = r
    for j in range(h+1):
        if j >= size:
            break
        c = j*a
        for k in range(-min(h, size-1) if j else 1, min(h, size-1)+1):
            i = (c+k*b) % r
            if 2*i > r:
                i -= r
            if abs(i) < size and abs(k) < size:
                size = max(abs(i), j, abs(k))
                ans = (i, j, k)
    assert 0 < length(ans) <= h and dot(ans, n) % r == 0
    return ans


def test_shortest():
    checks = 0
    for r in range(1, 28):
        for y, z in product(range(r), repeat=2):
            n = 1, y, z
            m = length(shortest(r, n))
            assert not any(w != (0, 0, 0) and dot(w, n) % r == 0
                           for w in product(range(1-m, m), repeat=3))
            checks += 1
    return checks


def test_fourth(n, y1, ys, g, w):
    assert dot(w, n) == 0 and length(w)
    for j in range(3):
        right = 2*ys[j]*sum(ys[k]*(g*w[k])**2 for k in range(3) if k != j)
        assert n[j]**2*y1 <= right


def genuine(d, choices, omitted, cnt, examples):
    ys, v, alpha, q, m, n = data(d, choices)
    if not v*m*prod(n):
        cnt["degenerate"] += 1
        return
    cnt["genuine"] += 1
    r = prod(p for p, e in factors(abs(m)).items() if e == 1 and p > 2 and v % p)
    g = gcd(*n)
    assert m % (r*g) == 0
    if g > 1:
        cnt["nonprimitive_auxiliary"] += 1
    if r > 1:
        cnt["nontrivial_modulus"] += 1
    x, y, z = n
    a, b, c = q
    for p in factors(r):
        assert x % p and y % p and z % p
        assert (a*y**3-b*x**3) % p == (a*y*z-v*x*x) % p == 0
    w = shortest(r, n)
    assert hesse(v, q, w) % r == 0
    y1 = omitted[0]
    test_fourth(n, y1, ys, g, (y//gcd(x, y), -x//gcd(x, y), 0))
    if dot(w, n):
        cnt["shortest_nonorthogonal"] += 1
        assert r <= 3*length(w)*length(n)
    else:
        cnt["shortest_orthogonal"] += 1
        test_fourth(n, y1, ys, g, w)
    # B = ceil(d^(1/4)), C bounds |m|/B^3, the four primaries/B and |n|/B^2.
    B = isqrt(isqrt(d-1))+1
    C = max(1, (abs(m)+B**3-1)//B**3, (max(v, length(q))+B-1)//B,
            (length(n)+B*B-1)//(B*B))
    Y = min(y1, *ys)
    assert max(ys) <= L*B*B
    assert abs(m)*Y <= 2*C*B*length(n)**2
    assert Y*r <= 3*C*L*B**4*length(w)
    if r > examples.get("largest_r", {}).get("r", 0):
        examples["largest_r"] = dict(D=-d, n=n, primary=[v, *q], m=m, r=r,
                                     w=w, gcd=g, dot=dot(w, n), Y1=y1, Y=ys)
    if g > 1 and not dot(w, n):
        examples.setdefault("orthogonal_content", dict(D=-d, n=n, primary=[v, *q], m=m,
                             r=r, w=w, gcd=g, dot=dot(w, n), Y1=y1, Y=ys))


def finite_marks():
    """Check the exact distribution from a primitive column and a random content."""
    from fractions import Fraction as F
    cnt = Counter()
    for K in (2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20):
        marked = Counter()
        primitive = [z for z in product(range(K), repeat=3) if gcd(K, *z) == 1]
        for t in range(1, K+1):
            if K % t:
                continue
            prob = F(1)
            for p, e in factors(K).items():
                j = factors(t).get(p, 0)
                prob *= F(1, p**(3*j))
                if j < e:
                    prob *= 1-F(1, p**3)
            for z in primitive:
                marked[tuple(t*x % K for x in z)] += prob / len(primitive)
        assert len(marked) == K**3 and set(marked.values()) == {F(1, K**3)}
        cnt["levels"] += 1
        cnt["residue_columns"] += len(marked)
    for p in (5, 7, 11, 13, 17, 19):
        # Each unit determinant zero mod p has p^3*(p-1) simple lifts mod p^2.
        total = 0
        for v, a, b in product(range(1, p), repeat=3):
            c = v**3*pow(a*b, -1, p) % p
            assert c and (a*b*c-v**3) % p == 0
            lifts = sum((a*b*(c+i*p)-v**3) % (p*p) != 0 for i in range(p))
            assert lifts == p-1
            total += p**3*lifts*sum((a*x**3-b) % p == 0 for x in range(1, p))
            cnt["unit_triples"] += 1
        assert F(total, p**8) == (1-F(1, p))**4 / p
    return cnt


def census():
    counts, examples = Counter(), {}
    counts["shortest_vector_controls"] = test_shortest()
    pairs = R["planes"]["pairs"]
    flags = pairs["fundamentals"](2**17)
    fields = []
    for i in range(10, 17):
        table = pairs["marked_forms"](2**i, 2**(i+1), flags)
        fields.extend(d for d, labels in table.items() if len(labels) >= 2)
    assert len(fields) == 310
    for d in sorted(fields)+[3321607, 3640387]:
        labels = R["planes"]["order_three_lines"](d, None)
        counts["fields"] += 1
        options = {}
        for a, b in labels:
            for sign in (1, -1):
                f = a, sign*b
                rows = [(I, R["cube_generator"](d, I)) for I in radial["representatives"](d, f, L)]
                options[f] = rows
                for chosen in combinations_with_replacement(rows, 3):
                    repeated(d, chosen, counts, examples)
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
                for triple in product(*(options[t] for t in choices[0])):
                    genuine(d, triple, omitted, counts, examples)
    assert counts["genuine"] == 42181
    return dict(counts=counts, examples=examples, cutoff=L, marks=finite_marks())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print(json.dumps(census(), indent=2, sort_keys=True))
