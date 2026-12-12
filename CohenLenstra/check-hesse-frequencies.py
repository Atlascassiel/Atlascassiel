"""Integer checks for HesseFrequencies.md. Use python -I -B."""
from collections import Counter
from itertools import combinations, product
from math import gcd, prod
import json


def cubic(b, w):
    v, a, f, c = b
    x, y, z = w
    return a*x**3+f*y**3+c*z**3-3*v*x*y*z


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def directions(b, p):
    v, a, f, c = b
    assert a*f*c % p == v**3 % p != 0
    return [(1, l, v*pow(a*l, -1, p) % p)
            for l in range(1, p) if (a*l**3-f) % p == 0]


def incidence(b, p, w, rho):
    if cubic(b, w) % p:
        return 0, "off"
    if not any(t % p for t in w):
        return rho, "origin"
    v, a, f, c = b
    x, y, z = w
    if (a*x*x-v*y*z) % p or (f*y*y-v*x*z) % p or (c*z*z-v*x*y) % p:
        return 1, "smooth"
    return (2, "split") if p % 3 == 1 else (0, "nonsplit")


def local():
    cnt = Counter()
    examples = {}
    for p in (5, 7, 11, 13, 17, 19, 23, 31):
        # Divide the entire form by the unit a. Each nonzero w is tested up to scale.
        vectors = [(1, y, z) for y, z in product(range(p), repeat=2)]
        vectors += [(0, 1, z) for z in range(p)]+[(0, 0, 1), (0, 0, 0)]
        for v, f in product(range(1, p), repeat=2):
            b = v, 1, f, v**3*pow(f, -1, p) % p
            lines = directions(b, p)
            cnt["forms"] += 1
            if not lines:
                cnt["no_root"] += 1
            for w in vectors:
                actual = sum(dot(u, w) % p == 0 for u in lines)
                m, kind = incidence(b, p, w, len(lines))
                assert actual == m
                cnt[kind] += 1
                cnt["checks"] += 1
                if kind in ("split", "nonsplit", "smooth"):
                    examples.setdefault(kind, dict(p=p, primary=b, w=w, lines=lines, multiplicity=m))
    return dict(counts=cnt, examples=examples)


def finite_transform():
    # Average the characters over the 24 units modulo 70. At an integer point
    # this gives a Ramanujan sum and recovers the identical real-space value.
    b = (1, 1, 1, 36)
    primes, K, r = (5, 7), 2, 35
    opts = {p: directions(b, p) for p in primes}
    marks = [(0, 1, 1), (1, 1, 0)]
    J = K*r
    phi = prod(p-1 for p in (2, *primes))
    ram = [prod(p-1 if h % p == 0 else -1 for p in (2, *primes)) for h in range(J)]
    tests = list(product(range(3), repeat=3)) + [(35, 35, 0), (1, 1, 36),
            (5, 5, -30), (7, -63, 42), (11, 46, 11), (2, -33, -33)]
    sums = [0]*len(tests)
    cnt = Counter()
    for w in product(range(J), repeat=3):
        cnt["frequencies"] += 1
        mult = prod(incidence(b, p, w, len(opts[p]))[0] for p in primes)
        if not mult:
            continue
        mark = sum((-1)**(dot(w, a) % 2) for a in marks)
        if not mark:
            continue
        cnt["nonzero_coefficients"] += 1
        for i, n in enumerate(tests):
            sums[i] += mult*mark*ram[dot(w, n) % J]
    for n, value in zip(tests, sums):
        target = int(tuple(x % K for x in n) in marks)
        for p in primes:
            target *= sum(all((n[i]-n[0]*u[i]) % p == 0 for i in (1, 2)) for u in opts[p])
        assert value == target*phi*r*r*K**3, (n, value, target)
        cnt["points"] += 1
        cnt["multiplicity_"+str(target)] += 1
    return cnt


def cross(q, Q):
    return tuple(q[i-2]*Q[i-1]-q[i-1]*Q[i-2] for i in range(3))


def minor_tests(w, P, Q, cnt):
    v, *q = P
    V, *r = Q
    W = cross(q, r)
    assert all(m % x == 0 for m, x in zip(W, w))
    s = [m//x for m, x in zip(W, w)]
    for i in range(3):
        j, k = i-2, i-1
        rhs = s[j]*w[k]**2-s[k]*w[j]**2
        assert rhs == 3*w[i]*(r[i]*v-q[i]*V)
        cnt["cross_equations"] += 1
        if not rhs and (s[j] or s[k]):
            cnt["nontrivial_zero_rhs"] += 1
    if all(q) and any(W):
        assert sum(x != 0 for x in W) >= 2
        assert max(map(abs, W)) >= sorted(map(abs, w))[1]
    if any(W):
        cnt["independent_pairs"] += 1
    cnt["pairs"] += 1


def kernels():
    B = 9
    cnt = Counter()
    examples = {}
    coeffs = list(product(range(-B, B+1), repeat=3))
    for x in range(1, 19):
        for y in range(1, x+1):
            for z in range(1, y+1):
                if gcd(x, y, z) > 1:
                    continue
                w = x, y, z
                pts = []
                full = []
                X, Y, Z = x**3, y**3, z**3
                D = 3*x*y*z
                assert gcd(D, X, Y, Z) == 1
                for a, b, c in coeffs:
                    if (a, b, c) == (0, 0, 0):
                        continue
                    n = a*X+b*Y+c*Z
                    if n % D or abs(n) > B*D:
                        continue
                    pt = n//D, a, b, c
                    assert not cubic(pt, w)
                    pts.append(pt)
                    if a*b*c*n and a*b*c != pt[0]**3:
                        full.append(pt)
                cnt["primitive_w"] += 1
                cnt["points"] += len(pts)
                if not full:
                    cnt["without_admissible"] += 1
                    continue
                P = full[0]
                basis = [P]
                for Q in pts:
                    if len(basis) == 1:
                        if any(cross(P[1:], Q[1:])):
                            basis.append(Q)
                    elif dot(cross(P[1:], basis[1][1:]), Q[1:]):
                        basis.append(Q)
                        break
                dim = len(basis)
                cnt["rank_"+str(dim)] += 1
                examples.setdefault(str(dim), dict(w=w, basis=basis, count=len(pts)))
                for A, C in combinations(list(dict.fromkeys(basis+pts[:40])), 2):
                    minor_tests(w, A, C, cnt)
                if dim == 2:
                    W = cross(*[p[1:] for p in basis])
                    assert sum(u != 0 for u in W) >= 2 and max(map(abs, W)) >= y
                elif dim == 3:
                    determinant = dot(cross(basis[0][1:], basis[1][1:]), basis[2][1:])
                    assert determinant != 0 and determinant % D == 0
    assert set(examples) == {"1", "2", "3"}
    return dict(counts=cnt, examples=examples)



def simple(n, v):
    if n < 5 or gcd(n, 6*v) > 1:
        return ()
    ps = []
    j = 5
    while j*j <= n:
        if n % j == 0:
            ps.append(j)
            n //= j
            if n % j == 0:
                return ()
        j += 2
    if n > 1:
        ps.append(n)
    return ps


def signed_divisors(R):
    d = 1
    while d*d <= abs(R):
        if R % d == 0:
            yield d
            yield -d
            if d*d != abs(R):
                yield R//d
                yield -(R//d)
        d += 1


def shifted():
    domain = [i for i in range(-4, 5) if i]
    smalls = (-6, -3, -2, -1, 1, 2, 3, 6)
    vectors = list(product(range(-3, 4), repeat=3))
    direct, reverse = set(), set()
    cnt = Counter()
    examples = {}
    for v in range(1, 5):
        for a, b, c in product(domain, repeat=3):
            m = a*b*c-v**3
            for s in smalls:
                if not m or m % s:
                    continue
                r = m//s
                ps = simple(r, v)
                if not ps:
                    continue
                assert prod(ps) == r
                for w in vectors:
                    C = cubic((v, a, b, c), w)
                    if C % r or C//r not in domain:
                        continue
                    x, y, z = w
                    j = C//r
                    shifts = j*b*c-s*x**3, j*a*c-s*y**3, j*a*b-s*z**3
                    for p in ps:
                        d = sum(dot(w, u) % p == 0 for u in directions((v, a, b, c), p))
                        common = all(t % p == 0 for t in shifts)
                        singular = all(t % p == 0 for t in
                                       (a*x*x-v*y*z, b*y*y-v*x*z, c*z*z-v*x*y))
                        assert common == singular
                        cnt["local_tests"] += 1
                        if common:
                            assert all(xi % p for xi in w) and j % p
                            assert d == (2 if p % 3 == 1 else 0)
                            cnt["singular"] += 1
                        else:
                            assert d == 1
                    record = (v, a, b, c, x, y, z, j, s)
                    if not shifts[1]*shifts[2]:
                        cnt["zero_product"] += 1
                        examples.setdefault("zero_product", record)
                    else:
                        direct.add(record)
                        if min(abs(t) for t in shifts):
                            examples.setdefault("ordinary", record)
    for v, a, j, s in product(range(1, 5), domain, domain, smalls):
        for x, y, z in vectors:
            R = j*j*a*v**3+s*j*a*a*x**3+s*s*y**3*z**3-3*s*j*a*v*x*y*z
            if not R:
                continue
            for l in signed_divisors(R):
                u, h = l+s*z**3, R//l+s*y**3
                if u % (j*a):
                    continue
                b = u//(j*a)
                delta = j*v**3+s*a*x**3-3*s*v*x*y*z
                assert l*h == j*a*(delta+s*b*y**3)
                rest = abs(l)
                while gcd(rest, j*a) > 1:
                    rest //= gcd(rest, j*a)
                supported = abs(l)//rest
                implied = (delta+s*b*y**3) % supported == 0
                assert implied == (h % (j*a) == 0)
                if supported == 1:
                    cnt["unit_first_divisor"] += 1
                    assert implied
                elif implied:
                    cnt["nonunit_pass"] += 1
                else:
                    cnt["nonunit_fail"] += 1
                    examples.setdefault("second_required", (v, a, x, y, z, j, s, l, R//l))
                if not implied:
                    continue
                c = h//(j*a)
                if b not in domain or c not in domain:
                    continue
                m = a*b*c-v**3
                if m % s or not simple(m//s, v):
                    continue
                record = (v, a, b, c, x, y, z, j, s)
                assert record not in reverse
                reverse.add(record)
    assert direct == reverse and direct and cnt["zero_product"]
    cnt["recovered"] = len(reverse)
    return dict(counts=cnt, examples=examples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print(json.dumps(dict(kernels=kernels(), local=local(), transform=finite_transform(), shifted=shifted()),
                     indent=2, sort_keys=True))
