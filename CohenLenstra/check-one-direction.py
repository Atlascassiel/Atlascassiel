"""Exact tests for OneDirection.md. Run python -I -B check-one-direction.py."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod, gcd
import json


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def line(x, p):
    for a in x:
        if a % p:
            return tuple(t*pow(a, -1, p) % p for t in x)
    return None


def projective(p):
    return [(1, a, b) for a, b in product(range(p), repeat=2)] + [
        (0, 1, a) for a in range(p)] + [(0, 0, 1)]


def allowed(q, p):
    v, a, b, c = q
    assert (a*b*c-v**3) % p == 0 and a*b*c*v % p
    e = (2*p-1)//3
    l, k = [pow(t*pow(a, -1, p), e, p) for t in (b, c)]
    assert (a*l*k-v) % p == (a*l**3-b) % p == (a*k**3-c) % p == 0
    return 1, l, k


def directions():
    cnt = Counter()
    for p in [2, 5, 11, 17, 23, 29, 41, 47, 53]:
        roots = {}
        for l, k in product(range(1, p), repeat=2):
            key = l*k % p, pow(l, 3, p), pow(k, 3, p)
            assert key not in roots
            roots[key] = 1, l, k
        for v, a, b in product(range(1, p), repeat=3):
            c = pow(v, 3, p)*pow(a*b, -1, p) % p
            q = (v, a, b, c)
            cnt[p] += 1
            assert allowed(q, p) == roots[tuple(x*pow(a, -1, p) % p for x in (v, b, c))]
    # Without the congruence hypothesis cube roots need not be unique.
    other = [x for x in projective(7) if x[0] == 1 and x[1]**3 % 7 == 1
             and x[2]**3 % 7 == 1 and x[1]*x[2] % 7 == 1]
    assert len(other) == 3
    return dict(by_prime=cnt, total=sum(cnt.values()), at_seven=other)


def kernel(a, u, p):
    if u is None:
        return 1
    return (p if dot(a, u) % p == 0 else 0)-1


def incidence(q, d, p, H):
    """Two independent counts, with zero residues retained. No floating point."""
    ld, lp = allowed(q, d), allowed(q, p)
    dirs = projective(p)
    J = len(dirs)
    assert J == p*p+p+1
    weights = [(n, prod(H+1-abs(x) for x in n)) for n in product(range(-H, H+1), repeat=3)
               if any(n)]
    # Direct count of weights of points on each line modulo p.
    cnt = Counter()
    for n, weight in weights:
        if line(n, d) in (None, ld):
            cnt[line(n, p)] += weight
    T, Z = sum(cnt.values()), cnt[None]
    A = {L: cnt[L]+Z for L in dirs}
    C = Q(T, p*p)
    assert sum(A.values()) == T+(J-1)*Z
    assert p*p*sum(A.values())-J*T == p*p*(p*p+p)*Z-(p+1)*T
    # Sum the Fourier coefficients in each orbit under multiplication by
    # nonzero scalars, first at d and then at p. Keep only nonzero p modes.
    Ud = [None]+[u for u in projective(d) if not dot(u, ld) % d]
    WD = [(n, weight*sum(kernel(n, u, d) for u in Ud)) for n, weight in weights]
    spectrum = {u: sum(weight*kernel(n, u, p) for n, weight in WD) for u in dirs}
    E = {L: sum(value for u, value in spectrum.items() if not dot(L, u) % p) for L in dirs}
    D = (p*d)**2
    assert all(E[L] == D*(A[L]-C) for L in dirs)
    assert sum(E.values()) == (p+1)*sum(spectrum.values())
    assert sum(x*x for x in E.values()) == p*sum(x*x for x in spectrum.values())+sum(spectrum.values())**2
    assert len(Ud) == d+2
    return dict(q=q, d=d, p=p, box=H, direct_points=len(weights), retained_line=ld,
                prescribed=lp, T=T, Z=Z, C=str(C), actual=A[lp],
                prescribed_error=str(A[lp]-C), mean=str(Q(sum(A.values()), J)),
                energy=str(Q(sum(x*x for x in E.values()), J*D*D)),
                lines=J, orbit_count=len(Ud)*J)

def many_primes():
    # In this finite identity use three primes with unique lines, a separate
    # determinant example and integer weights unrelated to discriminants.
    P = (5, 11, 17)
    q = (1, 1, 1, prod(P)+1)
    lines = {p: allowed(q, p) for p in P}
    totals = Counter()
    H = 11
    for n in product(range(-H, H+1), repeat=3):
        if not any(n):
            continue
        weight = 1+sum(abs(a) for a in n)
        fail = [p for p in P if line(n, p) not in (None, lines[p])]
        if not fail:
            totals['all'] += weight
        if len(fail) <= 1:
            for p in P:
                if fail and p != fail[0]:
                    continue
                totals[str(p)] += weight
                totals['contrast'] += weight*(int(not fail)-Q(1, p*p))
    C = sum(Q(totals[str(p)], p*p) for p in P)
    assert totals['contrast'] == len(P)*totals['all']-C
    return dict(primes=P, full=totals['all'], relaxed_sum=str(C), difference_sum=str(totals['contrast']))


def cross(u, v):
    return tuple(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))


def collisions():
    # Check the index divisibility without computing a saturated plane basis.
    cnt = Counter()
    for d, p, H in [(5, 11, 7), (11, 5, 5), (11, 17, 9)]:
        L = (1, 2, 3)
        # Columns of a basis of the d-frequency lattice are
        # (d,0,0), (-2,1,0), (-3,0,1).
        buckets = {}
        for w in product(range(-H, H+1), repeat=3):
            if dot(w, L) % d or line(w, p) is None:
                continue
            idx = dot(w, L)//d, w[1], w[2]
            assert (d*idx[0]-2*idx[1]-3*idx[2], idx[1], idx[2]) == w
            buckets.setdefault(line(w, p), []).append(idx)
            cnt['vectors'] += 1
        for block in buckets.values():
            for u, v in product(block, repeat=2):
                normal = cross(u, v)
                if not any(normal):
                    cnt['parallel_over_Q'] += 1
                else:
                    assert gcd(*normal) % p == 0
                    cnt['independent_over_Q'] += 1
    return cnt


if __name__ == '__main__':
    assert __debug__
    samples = [incidence(q, d, p, H) for q in [(1, 1, 1, 56), (1, 1, 7, 8), (7, 4, 8, 9)]
               for d, p, H in [(5, 11, 7), (11, 5, 11)]]
    print(json.dumps(dict(directions=directions(), incidence=samples, collisions=collisions(),
                          multiple=many_primes()), sort_keys=True, indent=2))
