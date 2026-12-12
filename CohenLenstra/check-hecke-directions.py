"""Exact checks for HeckeDirections.md. Run with python -I -B."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json
import runpy

core = runpy.run_path(str(Path(__file__).resolve().with_name("check-compact-lattices.py")))
R, radial, factors = (core[k] for k in ("R", "radial", "factors"))
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def cross(u, v):
    return tuple(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))


def trans(M):
    return tuple(zip(*M))


def det(M):
    return dot(M[0], cross(M[1], M[2]))


def cof(M):
    return tuple(cross(M[i-2], M[i-1]) for i in range(3))


def mul(A, B):
    return tuple(tuple(dot(row, col) for col in trans(B)) for row in A)


def crt(values, r):
    return sum(x*(r//p)*pow(r//p, -1, p) for p, x in values.items()) % r


def basis(r, l, k):
    # Change the basis so that for composite r no column of the cofactor
    # matrix works at every prime simultaneously.
    M = ((r, -l, -k), (0, 1, 0), (0, 0, 1))
    p = min(factors(r))
    q = r//p
    if q == 1:
        return M
    h = pow(p, -1, q)
    S = ((h, -(p*h-1)//q, 0), (-q, p, 0), (0, 0, 1))
    assert det(S) == 1
    return mul(M, S)


def slopes(M):
    r = det(M)
    U = cof(M)
    assert det(U) == r*r and mul(trans(M), U) == tuple(tuple(r*x for x in row) for row in I)
    cols = trans(U)
    ls, ks = {}, {}
    for p in factors(r):
        u = next(col for col in cols if any(x % p for x in col))
        x, y, z = u
        assert x % p and y % p and z % p
        ls[p], ks[p] = y*pow(x, -1, p) % p, z*pow(x, -1, p) % p
        assert all(dot(u, col) % p == 0 for col in trans(M))
    return crt(ls, r), crt(ks, r)


def recover(M, small):
    r = det(M)
    T = isqrt((r-1)//2)
    l, k = slopes(M)
    j = pow(l*k, -1, r)
    ratios = j, j*pow(l, 3, r) % r, j*pow(k, 3, r) % r
    for v in range(1, T+1):
        if gcd(v, r) != 1:
            continue
        a = (v*j+r//2) % r-r//2
        if abs(a) > T:
            continue
        q = tuple((v*t+r//2) % r-r//2 for t in ratios)
        if max(map(abs, q)) <= T and abs(prod(q)-v**3) == small*r:
            return (v, *q)
    return None


def on_plane(M, v, q, r):
    # Ten evaluations determine every coefficient modulo primes >= 5.
    args = list(I)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        for s in (-1, 1):
            args.append(tuple(x+s*y for x, y in zip(I[i], I[j])))
    args.append((1, 1, 1))
    return all(core["hesse"](v, q, tuple(dot(row, w) for row in M)) % r == 0
               for w in args)


def triples():
    pairs = R["planes"]["pairs"]
    flags = pairs["fundamentals"](2**17)
    fields = []
    for i in range(10, 17):
        table = pairs["marked_forms"](2**i, 2**(i+1), flags)
        fields.extend(d for d, labels in table.items() if len(labels) >= 2)
    assert len(fields) == 310
    for d in sorted(fields)+[3321607, 3640387]:
        labels = R["planes"]["order_three_lines"](d, None)
        options = {}
        for a, b in labels:
            for sign in (1, -1):
                f = a, sign*b
                options[f] = [(J, R["cube_generator"](d, J))
                              for J in radial["representatives"](d, f, core["L"])]
        for plane in R["all_planes"](d, labels):
            for omitted in plane:
                f, g, h = [label for label in plane if label != omitted]
                for sign in (1, -1):
                    G = g[0], g[1]*sign
                    H = R["inverse"](R["compose"](d, f, G))
                    if R["line"](H) == h:
                        for triple in product(options[f], options[G], options[H]):
                            yield d, core["data"](d, triple)


def census():
    counts, examples = Counter(), {}
    for d, (_, v, _, q, m, n) in triples():
        if not v*m*prod(n):
            continue
        counts["genuine"] += 1
        r = prod(p for p, e in factors(abs(m)).items() if p > 3 and e == 1 and v % p)
        if r == 1:
            counts["empty_modulus"] += 1
            continue
        x, y, z = n
        l, k = y*pow(x, -1, r) % r, z*pow(x, -1, r) % r
        M = basis(r, l, k)
        assert slopes(M) == (l, k)
        assert on_plane(M, v, q, r)
        assert not on_plane(basis(r, l, (-k) % r), v, q, r)
        counts["plane_and_negative_control"] += 1
        if len(factors(r)) > 1:
            assert all(gcd(r, *col) > 1 for col in trans(cof(M)))
            counts["no_common_column"] += 1
        primary = v, *q
        if 2*max(map(abs, primary))**2 >= r:
            counts["outside_guarantee"] += 1
            continue
        recovered = recover(M, abs(m)//r)
        assert recovered == primary
        counts["recovered"] += 1
        if gcd(*primary) > 1:
            counts["recovered_nonprimitive"] += 1
        if r > examples.get("largest", {}).get("r", 0):
            examples["largest"] = dict(D=-d, r=r, small=abs(m)//r, matrix=M, recovered=recovered)
        if len(factors(r)) > 1:
            counts["recovered_no_common_column"] += 1
            examples.setdefault("mixed", dict(D=-d, r=r, small=abs(m)//r, matrix=M, recovered=recovered))
    assert counts["genuine"] == 42181
    return dict(counts=counts, examples=examples)


def lines(p):
    return [(1, i, j) for i, j in product(range(p), repeat=2)] + [
        (0, 1, j) for j in range(p)] + [(0, 0, 1)]


def canonical(col, p):
    u = next(x for x in col if x % p)
    return tuple(x*pow(u, -1, p) % p for x in col)


def line(M, p):
    return canonical(next(col for col in trans(M) if any(x % p for x in col)), p)


def lift(p, t, K, u):
    # CRT lift of elementary row operations. Identity at K and all other primes of t.
    e = K*(t//p)
    e *= pow(e, -1, p)
    x, y, z = u
    A = ((1, 0, 0), (e*y, 1, 0), (e*z, 0, 1))
    if not x:
        A = mul(((1, -e if y else 0, 0 if y else -e), I[1], I[2]), A)
    assert det(A) == 1 and canonical(trans(A)[0], p) == u
    return A


def hecke():
    K, d, t = 6, 5, 77
    U = ((1, 0, 0), (2, d, 0), (3, 0, d))
    D = ((1, 0, 0), (0, t, 0), (0, 0, t))
    target = mul(U, D)
    options = [[lift(p, t, K, u) for u in lines(p)] for p in (7, 11)]
    seen = set()
    for A, B in product(*options):
        V = mul(mul(U, mul(A, B)), D)
        assert det(V) == (d*t)**2
        assert all((V[i][j]-target[i][j]) % K == 0 for i, j in product(range(3), repeat=2))
        for p in (5, 7, 11):
            assert all(x % p == 0 for row in cof(V) for x in row)
        assert line(V, d) == (1, 2, 3)
        seen.add((line(V, 7), line(V, 11)))
    assert seen == set(product(lines(7), lines(11)))
    return dict(K=K, retained=d, varied=t, distinct=len(seen), degree=(7**2+8)*(11**2+12))


def dual():
    counts = Counter()
    for p in (5, 7, 11, 13):
        opts = lines(p)
        assert len(opts) == p*p+p+1
        for w in product(range(p), repeat=3):
            num = sum(dot(w, u) % p == 0 for u in opts)
            assert num == (len(opts) if not any(w) else p+1)
            counts["all_normals"] += 1
    for d in (5, 7, 11, 13, 35, 55, 77, 385):
        primes = list(factors(d))
        for h in range(1, 5):
            value = Q()
            upper = Q()
            for w in product(range(-h, h+1), repeat=3):
                if not any(w):
                    continue
                prob = prod(Q(p+1, p*p+p+1) for p in primes if any(x % p for x in w))
                assert prob <= Q(gcd(*w, d), d)
                value += prob
                upper += Q(gcd(*w, d), d)
                counts["crt_vectors"] += 1
            assert value <= upper <= Q(54*h**3, d)
            counts["boxes"] += 1
    return counts


def sieve():
    def phi(n):
        return prod((p-1)*p**(e-1) for p, e in factors(n).items())

    def mu(n):
        fs = factors(n)
        return 0 if any(e > 1 for e in fs.values()) else (-1)**len(fs)

    cnt = Counter()
    for a in (1, 6, 30, 210, 330):
        for bound in (3, 5, 8, 12, 23, 45, 79):
            allowed = [l for l in range(1, bound+1) if gcd(l, a) == 1 and mu(l)]
            G = sum(Q(1, phi(l)) for l in allowed)
            assert G >= Q(phi(a), a)*sum(Q(1, i) for i in range(1, bound+1))
            weights = {l: l/G*sum(Q(mu(n//l)*mu(n), phi(n)) for n in allowed if n % l == 0)
                       for l in allowed}
            assert weights[1] == 1 and all(abs(v) <= l for l, v in weights.items())
            main = sum(x*y/lcm(l, j) for l, x in weights.items() for j, y in weights.items())
            assert main == 1/G
            cnt["weight_systems"] += 1
            for m in range(-50, 51):
                val = sum(v for l, v in weights.items() if m % l == 0)
                assert val**2 >= int(all(m % l for l in allowed if l != 1))
                cnt["majorants"] += 1
    for p in (2, 3, 5, 7, 11, 13):
        roots = sum((a*b*c-v**3) % p == 0 for v, a, b, c in product(range(p), repeat=4))
        assert roots == p**3
        cnt["determinant_residues"] += p**4
    return cnt



def compare():
    # Both distinct tuples give the same plane outside the uniqueness range.
    M = basis(5, 1, 2)
    for q in ((-2, 3, -1), (3, -2, -1)):
        assert prod(q)-1 == det(M) and on_plane(M, 1, q, 5)
    primes = (5, 7, 13)
    r = prod(primes)
    v, a, b, c = 1, 1, 1, 1+r
    all_lines = [lines(p) for p in primes]
    allowed = [set((1, l, v*pow(a*l, -1, p) % p)
                   for l in range(1, p) if (a*l**3-b) % p == 0) for p in primes]
    assert list(map(len, allowed)) == [1, 3, 3]
    weights = Counter()
    points = []
    for n in product(range(-11, 12), repeat=3):
        if gcd(*n, r) != 1:
            continue
        x, y, z = n
        wt = 1+(x*x+2*y*z) % 6
        pattern = tuple(canonical(n, p) for p in primes)
        mask = prod(p for i, p in enumerate(primes) if pattern[i] in allowed[i])
        eq = gcd(r, a*y*z-v*x*x, b*x*z-v*y*y, c*x*y-v*z*z)
        assert eq == mask
        weights[pattern] += wt
        points.append((mask, wt))
    rows = {}
    for flags in product((0, 1), repeat=3):
        d = prod(p for p, flag in zip(primes, flags) if flag)
        L = [allowed[i] if flag else all_lines[i] for i, flag in enumerate(flags)]
        den = prod(map(len, L))
        direct = Q(sum(weights[w] for w in product(*L)), den)
        by_filter = Q(sum(wt for mask, wt in points if mask % d == 0), den)
        assert direct == by_filter
        rows[d] = direct
    centered = {s: sum((-1)**len(factors(s//d))*val for d, val in rows.items() if s % d == 0)
                for s in rows}
    for t, avg in rows.items():
        assert sum(x for d, x in centered.items() if t % d == 0) == avg
    assert all(Q(1, p*p+p+1)*(1-Q(1, p**3)) == (1-Q(1, p))/p**2 for p in primes)
    return dict(primitive_points=len(points), patterns=prod(map(len, all_lines)),
                partial_means={str(k): str(x) for k, x in sorted(rows.items())},
                centered={str(k): str(x) for k, x in sorted(centered.items())})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print(json.dumps(dict(census=census(), hecke=hecke(), dual=dual(), sieve=sieve(), compare=compare()),
                     indent=2, sort_keys=True))
