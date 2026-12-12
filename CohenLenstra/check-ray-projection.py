"""Exact checks for RayProjection.md. Run in the CohenLenstra folder with Python 3."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd, prod
from pathlib import Path
from functools import lru_cache
import hashlib
import json
import runpy

base = Path(__file__).resolve().parent


def load_test(name, digest):
    path = base / name
    if hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest() != digest:
        raise ValueError("Check source version of "+name)
    return runpy.run_path(str(path))


old = load_test("check-quotient-bias.py", "d8ffc0de71eeaf285a636447205879946e643d196ee9289b2c7257da66fec420")
lattice = load_test("check-tight-lattice.py", "9a84624e6b8ae3942d46106bb5113b9174532b3de12a8a007dbd6a47a5a6036e")
core, cubic, det, dot, active3 = (old[n] for n in ("core", "cubic", "det", "dot", "active3"))
lines, dual, primary = (lattice[n] for n in ("lines", "dual", "primary"))


def representatives(p):
    return list(product(range(4 if p == 2 else 3), repeat=3))


@lru_cache(maxsize=None)
def allowed(q, p):
    return [n for n in representatives(p) if core(q, n, p)]


def transform(pts, p, w):
    c = (1, 0, -1, 0) if p == 2 else (2, -1, -1)
    a = sum(c[dot(n,w) % len(c)] for n in pts)
    assert a % (p-1) == 0
    return a // (p-1)


def coefficients(pts, p, u):
    V = transform(pts, p, u)
    N = len(pts)
    if p == 2:
        U = transform(pts, p, tuple(2*i for i in u))
        R = 56*V+7*U+N
        even = sum(dot(n,u) % 2 == 0 for n in pts)
        zero = sum(dot(n,u) % 4 == 0 for n in pts)
        assert R == 14*(8*zero-3*even)-6*N
    else:
        U = N
        R = 26*V+N
        inc = sum(dot(n,u) % 3 == 0 for n in pts)
        assert inc % 2 == N % 2 == 0 and R == 6*(13*(inc//2)-4*(N//2))
        assert 0 < N < 26 and R != 0
    return V, U, R


def local(p):
    L = 4 if p == 2 else 3
    level = 4 if p == 2 else 9
    hist = Counter()
    values = Counter()
    stats = Counter()
    sums = [0]*L
    for q in product(range(level), repeat=4):
        m = det(q)
        if m % p == 0:
            continue
        stats["coefficients"] += 1
        pts = allowed(q,p)
        N = len(pts)
        assert N and (0,0,0) not in pts
        assert all(gcd(*n,p) == 1 for n in pts)
        n, v, y, r = [[0]*L for _ in range(4)]
        for u in representatives(p):
            if gcd(*u,p) > 1:
                continue
            stats["primitive_residues"] += 1
            j = cubic(q,u)*pow(m,-1,L) % L
            V, U, R = coefficients(pts,p,u)
            values[R] += 1
            n[j] += 1
            v[j] += V
            y[j] += U
            r[j] += R
            sums[j] += R
        if p == 2:
            assert sum(y) == -8*N
            assert sum(v) == 0
            assert v == ([-16,0,16,0] if sum(z % 2 == 0 for z in q[1:]) == 2 else [0]*4)
            assert n[1] == n[3] and r[1] == r[3] and all(n)
            # After centering, row j has factor 7*v[j]+z*(7*y[j]+N*n[j]).
            if 7*y[1]+N*n[1] == 0:
                assert (N, 7*v[0], 7*y[0]+N*n[0]) == (28, -112, 448)
                stats["exceptional_polynomial"] += 1
            else:
                stats["nonzero_odd_slope"] += 1
        else:
            A = int(active3(q))
            assert A == core(q,q[1:],p)
            if any(z % 3 for z in q[1:]):
                d = 26*A-N
                assert n == [8,9,9] and v == [18*A-N,-9*A,-9*A]
                assert r == [18*d,-9*d,-9*d]
            else:
                assert n == [26,0,0] and r == [0,0,0]
        assert sum(r) == 0
        stats["nonzero_projection"] += int(any(r))
        hist[N,tuple(n),tuple(v),tuple(y),tuple(r)] += 1
    table = [dict(N=N, counts=n, first=v, second=y, projection=r, multiplicity=count)
             for (N,n,v,y,r),count in sorted(hist.items())]
    return dict(p=p, stats=dict(stats), table=table, direction_histogram=sorted(values.items()), totals=sums)


def combine(two, three):
    counts = Counter()
    for a,b in product(two["table"],three["table"]):
        t = a["multiplicity"]*b["multiplicity"]
        counts["coefficients"] += t
        r = [a["projection"][j%4]*b["projection"][j%3] for j in range(12)]
        sizes = [a["counts"][j%4]*b["counts"][j%3] for j in range(12)]
        assert sum(r) == 0 and sum(sizes) == 56*26
        assert all(x == 0 or n > 0 for x,n in zip(r,sizes))
        counts["primitive_residues"] += t*sum(sizes)
        counts["nonzero_projection"] += t*int(any(r))
        counts["nonzero_classes"] += t*sum(x != 0 for x in r)
    assert counts["coefficients"] == 559872 and counts["nonzero_projection"] == 539136
    return dict(counts)

divs = (1, 2, 3, 4, 6, 12)


def by_divisor(A,B,C,D,E):
    return (A*D, (B-A)*D, A*(E-D), (C-B)*D, (B-A)*(E-D), (C-B)*(E-D))


def six(A,B,C,D,E,G):
    coeff = by_divisor(A,B,C,D,E)
    scale = [1728//h**3*c*(h**3*G[h]-G[1]) for c,h in zip(coeff,divs)]
    leading = (56*A+7*B+C)*(26*D+E)*G[1]
    assert leading+sum(scale) == 1728*sum(c*G[h] for c,h in zip(coeff,divs))
    return [leading]+scale[1:]


def example():
    q = 2,1,5,11
    r = det(q)
    assert r == 47 and lines(q,r) == [(39,35)]
    u = 3,2,-5
    assert dot(u,(1,39,35)) % r == 0 and cubic(q,u) == -24*r
    two, three = allowed(q,2), allowed(q,3)
    A,B,r2 = coefficients(two,2,u)
    D,E,r3 = coefficients(three,3,u)
    C = len(two)
    assert (A,B,C,D,E) == (0,0,32,-1,20)
    # Independent enumeration using all residues mod 12.
    raw, mix, sizes = [0]*12, [0]*12, [0]*12
    for t in product(range(12), repeat=3):
        j = cubic(q,t)*pow(r,-1,12) % 12
        raw[j] += transform(two,2,t)*transform(three,3,t)
        if gcd(12,*t) == 1:
            mix[j] += coefficients(two,2,t)[2]*coefficients(three,3,t)[2]
            sizes[j] += 1
    assert not any(raw) and sizes[0] == 96 and mix[0] == 41472
    assert sum(mix) == 0 and r2*r3 == -192
    # Section is a pair of tents of height 1/2 at +/-2.
    # For these two spacings, all section samples in Poisson are at integers.
    # G2 stores twice each sum over positive integers.
    tests = []
    for T in (24,48):
        G2 = {}
        for h in divs:
            assert T % h == 0 and T//h >= 2
            period = T//h
            ts = sum(max(0,1-abs(x*period-sign*2)) for x in range(-2,3) for sign in (-1,1))
            G2[h] = period*ts//2-1
        terms2 = six(A,B,C,D,E,G2)
        assert sum(terms2) % 3456 == 0
        total = sum(terms2)//3456
        assert total == (352 if T == 24 else -320)
        tests.append(dict(T=T, twice_samples=[G2[h] for h in divs],
                          parts_times_3456=terms2, total=total))
    return dict(Q=q,u=u,quotient=-24,coefficients=(A,B,C,D,E),
                original_sums=raw,primitive_projection=mix,primitive_counts=sizes,tests=tests)


def finite_weight(w, radius):
    # Deliberately signed integer probe, independent of the genuine smooth transform.
    x,y,z = w
    return ((radius+1)**2-max(map(abs,w))**2)*(1+x*x+2*y*y-3*z*z)


def direct():
    counts = Counter()
    rows = []
    samples = [((2,1,5,11),60), ((1,1,2,6),24), ((1,1,2,-5),22),
               ((1,1,1,8),21), ((1,2,4,7),28), ((1,1,2,9),20)]
    for q, R in samples:
        m,k,r = primary(q)
        assert k == 1 and abs(m) == r
        two,three = allowed(q,2), allowed(q,3)
        val = [{u:transform(pts,p,u) for u in representatives(p)} for p,pts in [(2,two),(3,three)]]
        for l,t in lines(q,r):
            counts["patterns"] += 1
            points = set(dual(r,l,t,R))
            points.remove((0,0,0))
            total = 0
            for w in points:
                assert dot(w,(1,l,t)) % r == 0
                val2,val3 = val[0][tuple(i%4 for i in w)], val[1][tuple(i%3 for i in w)]
                total += val2*val3*finite_weight(w,R)
            seen = set()
            components = [0]*6
            for p0 in sorted(points):
                b = gcd(*p0)
                u = tuple(z//b for z in p0)
                a = r//gcd(r,dot(u,(1,l,t)))
                assert b%a == 0
                if b != a:
                    continue
                counts["rays"] += 1
                if a > 1:
                    counts["nonunit_start"] += 1
                assert gcd(12,a) == 1 and cubic(q,p0) % m == 0
                A,B,_ = coefficients(two,2,u)
                D,E,_ = coefficients(three,3,u)
                C = len(two)
                G = {h:0 for h in divs}
                for n in range(1,1+R//max(map(abs,p0))):
                    w = tuple(n*x for x in p0)
                    assert w in points and w not in seen
                    seen.add(w)
                    actual = val[0][tuple(i%4 for i in w)]*val[1][tuple(i%3 for i in w)]
                    assert actual == sum(y for y,h in zip(by_divisor(A,B,C,D,E),divs) if n%h == 0)
                    f = finite_weight(w,R)
                    for h in divs:
                        if n%h == 0:
                            G[h] += f
                parts = six(A,B,C,D,E,G)
                components = [i+j for i,j in zip(components,parts)]
            assert seen == points and sum(components) == 1728*total
            counts["frequencies"] += len(seen)
            rows.append(dict(Q=q,r=r,line=[1,l,t],radius=R,points=len(seen),total=total,
                             parts_times_1728=components))
    return dict(counts=dict(counts),samples=rows)

def mu(n):
    f = lattice["factor"](n)
    return 0 if max(f.values(), default=1) > 1 else (-1)**len(f)


def shell_check():
    # General periodic weights, including a period with three prime factors.
    counts = Counter()
    for r,l,t,K in ((7,2,4,12),(55,18,26,12),(11,7,8,60),(13,2,3,100),(5,3,2,27)):
        assert gcd(K,r) == 1
        fac = lattice["factor"](K)
        primes = sorted(fac)
        R = 20
        points = [w for w in dual(r,l,t,R) if any(w)]
        prim = []
        for w in points:
            g = gcd(*w)
            u = tuple(x//g for x in w)
            if g == r//gcd(r,dot(u,(1,l,t))):
                prim.append(w)

        # A scalar-unit-invariant product. Test its finite multiplier expansion.
        def localval(w, p, j):
            M = p**fac[p]
            z = w[0]+(p+1)*w[1]+3*w[2]
            return gcd(M, p**j*z)-2

        @lru_cache(maxsize=20000)
        def mark(w):
            return prod(localval(w,p,0) for p in primes)

        for u in prim[:36]:
            for n in range(1,2*K+1):
                direct_value = mark(tuple(x*n for x in u))
                val = 1
                for p in primes:
                    y = localval(u,p,0)
                    for j in range(1,fac[p]+1):
                        if n % p**j == 0:
                            y += localval(u,p,j)-localval(u,p,j-1)
                    val *= y
                assert val == direct_value
                counts["local_expansions"] += 1

        def raw(pointset, d, h):
            return sum(mark(tuple(d*x for x in w))*finite_weight(tuple(h*x for x in w),R)
                       for w in pointset if h*max(map(abs,w)) <= R)

        assert raw(points,1,1) == sum(raw(prim,n,n) for n in range(1,R+1))
        assert raw(prim,1,1) == sum(mu(n)*raw(points,n,n) for n in range(1,R+1))
        counts["lattices"] += 1
        counts["lattice_points"] += len(points)
        counts["lattice_primitive"] += len(prim)
        for h in range(1,R+1):
            assert sum(mu(n) for n in range(1,h+1) if h%n == 0) == int(h == 1)
            counts["mobius_coefficients"] += 1
        # Enumeration of the finite coefficient in the primitive volume.
        # For n | rad(K) the map x -> n*x has n^3 preimages on its image.
        cols = Counter()
        good = 0
        for x in product(range(K), repeat=3):
            a = mark(x)
            g = gcd(K,*x)
            cols[g] += a
            if g == 1:
                good += a
        divsK = [h for h in range(1,K+1) if K%h == 0 and mu(h)]
        inclusion = sum(mu(h)*sum(A for g,A in cols.items() if g%h == 0) for h in divsK)
        assert good == inclusion
        counts["residue_columns"] += K**3
        mark.cache_clear()
    return dict(counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    two, three = local(2), local(3)
    print(json.dumps(dict(two=two,three=three,joint=combine(two,three),
                          example=example(),direct=direct(),general=shell_check()),indent=2))
