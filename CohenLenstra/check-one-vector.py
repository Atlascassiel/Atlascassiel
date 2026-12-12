"""Exact tests of the short vector argument, using integer arithmetic and rational LLL."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import runpy

BASE = Path(__file__).resolve().parent
for name, digest in {
    "check-radial-ideals.py": "ae674b015712b456b3aedc41ad9ebb6580f5862449245b6c0fb16eb585515e96",
    "check-rank-two-reconstruction.py": "8cb1ff831d9cc1933ea647de004f86ec1bfd65fe1d626b4f3d7c63f7f2207ca3",
    "check-small-ideal-classes.py": "09a1fda6771e69e1f8d28f3aa302476a588576f4ef1e4d37c1e9a40f9ba8197c",
}.items():
    assert sha256((BASE/name).read_bytes()).hexdigest() == digest
radial = runpy.run_path(str(BASE/"check-radial-ideals.py"))
R = radial["R"]
cyclic = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def minus(x, t, y):
    return tuple(a-t*b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[j]*y[k]-x[k]*y[j] for i, j, k in cyclic)


def size(x):
    return max(map(abs, x))


def orthogonal(rows):
    ortho, mu = [], {}
    for i, v in enumerate(rows):
        w = v
        for j, u in enumerate(ortho):
            mu[i, j] = F(dot(v, u), dot(u, u))
            w = minus(w, mu[i, j], u)
        assert dot(w, w) > 0
        ortho.append(w)
    return mu, [dot(v, v) for v in ortho]


def basis(M, residue):
    rows = [residue]+[tuple(M*int(i == j) for i in range(3)) for j in range(3)]
    for i in range(3):
        for j in range(i+1, 4):
            while rows[j][i]:
                q = rows[i][i]//rows[j][i]
                rows[i], rows[j] = rows[j], minus(rows[i], q, rows[j])
    assert not any(rows.pop())
    k = 1
    while k < 3:
        for j in reversed(range(k)):
            mu, _ = orthogonal(rows)
            rows[k] = minus(rows[k], round(mu[k, j]), rows[j])
        mu, D = orthogonal(rows)
        if D[k] >= (F(3, 4)-mu[k, k-1]**2)*D[k-1]:
            k += 1
        else:
            rows[k-1], rows[k] = rows[k], rows[k-1]
            k = max(1, k-1)
    return rows


def shortest(M, residue):
    """Reconstruct the lattice from the residue. LLL only shortens the enumeration."""
    rows = basis(M, residue)
    co = [cross(rows[j], rows[k]) for i, j, k in cyclic]
    determinant = abs(dot(rows[0], co[0]))
    assert determinant == M*M*gcd(M, *residue)
    b = min(map(size, rows))
    # Cramer's rule covers the entire cube of radius b, including all ties.
    bounds = [b*sum(map(abs, u))//determinant for u in co]
    cols = list(zip(*rows))
    best = set()
    for v in product(*(range(-n, n+1) for n in bounds)):
        if not any(v):
            continue
        x = tuple(dot(col, v) for col in cols)
        if size(x) < b:
            b, best = size(x), set()
        if size(x) == b:
            best.add(x)
    return best


def angle():
    # Laurent coefficients of (2i)^3 times (prod sin(3 theta_i) - sin(sum theta_i)^3).
    a = Counter()
    for v in product((-1, 1), repeat=3):
        a[tuple(3*s for s in v)] += prod(v)
        a[(sum(v),)*3] -= prod(v)
    c = sum(t*a[tuple(-s for s in v)] for v, t in a.items())
    assert F(c, -64) == F(3, 8)
    return {"constant_term_before_division": c, "mean": str(F(c, -64))}


def theta_row(d, f, B):
    data = []
    for n, r in radial["representatives"](d, f, 2*B):
        if d*B**2 <= 4*n*n < 4*d*B**2:
            w, q = R["cube_generator"](d, (n, r))
            assert w*w+d*q*q == 4*n**3
            data.append((n, (w, q)))
    return data


def generators(d, chosen):
    Y, alpha = zip(*chosen)
    P = prod(Y)
    mul = R["multiply"]
    target = mul(d, mul(d, alpha[0], alpha[1]), alpha[2])
    signed = [target, tuple(-x for x in target)]
    # u^3 - 3*P*u equals the trace of beta^3. Instead try the bounded v-coordinate.
    for v in range(isqrt(4*P//d)+1):
        u = isqrt(4*P-d*v*v)
        if u*u+d*v*v != 4*P:
            continue
        for U in [u, -u]:
            b = U, v
            cube = mul(d, mul(d, b, b), b)
            if cube in signed:
                if cube != target:
                    alpha = (tuple(-x for x in alpha[0]), *alpha[1:])
                return Y, alpha, b
    raise ArithmeticError("no compatible generator")

def analyze(B, d, chosen, c, examples):
    c["triples"] += 1
    Y, alpha, (u, v) = generators(d, chosen)
    P = prod(Y)
    if not v:
        c["v_zero"] += 1
        return
    q = tuple(z for w, z in alpha)
    assert all(q)
    n, tr = [], []
    for r, (w, z) in zip(Y, alpha):
        b, rem = divmod(v*w-u*z, 2*r)
        assert rem == 0
        t, rem = divmod(u*w+d*v*z, 2*r)
        assert rem == 0 and t*t+d*b*b == 4*P*r
        n.append(b)
        tr.append(t)
    n = tuple(n)
    if not all(n):
        c["coordinate_zero"] += 1
        return
    m = prod(q)-v**3
    if not m:
        c["m_zero"] += 1
        return
    M = abs(m)
    a, b, f = q
    x, y, z = n
    assert size(n) < 3*B**4 and max(v, size(q))**2 < 9*B**5
    S = x**3*b*f+y**3*a*f+z**3*a*b
    U = x**3*y**3*f+x**3*z**3*b+y**3*z**3*a
    assert S*S-6*v*v*S*x*y*z-4*m*U+3*v*(x*y*z)**2*(4*a*b*f-v**3) == -d*m**4
    assert u*m**2 == v*S-x*y*z*(2*prod(q)+v**3)
    g = gcd(*n)
    assert M % g == 0
    if g > 1:
        c["content_gt_one"] += 1
    for i, j, k in cyclic:
        assert q[i]*n[j]*n[k]-v*n[i]**2 == m*Y[i]
        assert 2*Y[j]*Y[k]*n[i]+tr[k]*n[j]+tr[j]*n[k] == 0
        assert 4*Y[i]*P-tr[i]**2 == d*n[i]**2
        assert gcd(q[i], Y[i]) == gcd(Y[i], d)
    def form(r):
        return sum(Y[j]*Y[k]*r[i]**2+tr[i]*r[j]*r[k] for i, j, k in cyclic)
    assert form(n) == 0
    for e in ((2, -1, 0), (-3, 2, 4), (1, 0, -1)):
        r = minus(tuple(M*w for w in e), 11, n)
        assert form(r) == M*M*form(e) and form(e) >= 0
        assert (form(e) == 0) == (not any(cross(e, n)))
    weight = F(M*M*d**3, 64*P**3)
    assert 0 < weight <= 4
    c["nondegenerate"] += 1
    big = M > 15*B**7
    if big:
        c["above_cut"] += 1
        assert M > 3*max(Y)*size(n)
    else:
        assert B*weight <= 14400
    separated = M > 3*max(Y)*size(n)
    if separated:
        c["separated"] += 1
    # Give the solver only a scrambled residue and the modulus.
    t = 37
    while gcd(t, M) != 1:
        t += 1
    residue = tuple((t*w) % M for w in n)
    found = shortest(M, residue)
    c["solver"] += 1
    exact = found == {n, tuple(-w for w in n)}
    case = "above_cut" if big else "separated" if separated else "outside"
    c["solver_"+case] += 1
    if separated:
        assert exact
    if exact:
        c["unique_up_to_sign"] += 1
    else:
        case = "not_unique_shortest"
        c[case] += 1
    if big and len(set(Y)) == 3 and "distinct_norms" not in examples and "above_cut" in examples:
        case = "distinct_norms"
    if case not in examples:
        examples[case] = dict(D=-d, B=B, Q=[v, *q], n=n, m=m, g=g, Y=Y,
                              trace=tr, weight=str(weight), residue=residue,
                              shortest=sorted(found))


def check():
    cases = {}
    for B, d in [(7, 3299), (14, 45131)]:
        assert B**4 <= d < 2*B**4
        labels = R["planes"]["order_three_lines"](d, None)
        classes = [(n, s*r) for n, r in labels for s in (-1, 1)]
        assert len(classes) == 8
        options = {f: theta_row(d, f, B) for f in classes}
        triples = []
        for f, g in product(classes, repeat=2):
            if f == R["inverse"](g):
                continue
            h = R["inverse"](R["compose"](d, f, g))
            assert h in classes
            triples.append((f, g, h))
        assert len(triples) == 56
        assert sum(f == g == h for f, g, h in triples) == 8
        # Inversion and permutation preserve the norms and the separation test.
        representatives = sorted({min(tuple(sorted(row)), tuple(sorted(map(R["inverse"], row))))
                                  for row in triples})
        assert len(representatives) == 8
        c, examples = Counter(), {}
        for f, g, h in representatives:
            for chosen in product(options[f], options[g], options[h]):
                analyze(B, d, chosen, c, examples)
        cases[str(-d)] = dict(B=B, counts=c, examples=examples,
                              class_triples=len(triples), representatives=len(representatives))
    return dict(angular=angle(), cases=cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print(json.dumps(check(), sort_keys=True, indent=2))
