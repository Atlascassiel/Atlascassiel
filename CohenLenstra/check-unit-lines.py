"""Exact checks for the unit-line comparison. Run with assertions enabled."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parent
one_file = root / "check-one-vector.py"
assert sha256(one_file.read_bytes()).hexdigest() == "c40edb71d61e5971068d175a6f34a7b612e31e1ae1f4b8bffaced051d9dc4ecb"
one = runpy.run_path(str(one_file))
R = one["R"]
cyclic = one["cyclic"]
identity = (1, 0)
zero = (0, 0)


def excluded(p):
    if p == 2:
        return 18
    if p == 3:
        return 37
    if p % 3 == 1:
        return 24*p-43
    return 9*((16*p-11+8)//9)


class Directions:
    """Projective pairs in F_p[t]/(t^2-h*t+c). The zero pair is separate."""
    def __init__(self, p, h, c):
        self.p, self.h, self.c = p, h % p, c % p
        self.rows = [(0, 1)]+[(1,t) for t in range(p)]
        self.units = [x for x in self.rows if self.norm(x)]
        self.zeros = [x for x in self.rows if not self.norm(x)]
        self.mul = {(x,y): self.multiply(x,y) for x in self.rows+[zero] for y in self.rows+[zero]}
        self.inv = {x: self.normalize(x[0]+self.h*x[1], -x[1]) for x in self.rows+[zero]}
        self.cube = {x: self.times(x,x,x) for x in self.rows}
        self.images = set(self.cube[x] for x in self.units)
        self.kappa = gcd(3, len(self.units))
        assert self.kappa*len(self.images) == len(self.units)
        self.classes = {x: tuple(sorted(self.times(x,a) for a in self.images)) for x in self.units}
        self.cosets = sorted({v for v in self.classes.values()})
        self.retained = {}
        self.counts = {}

    def norm(self, z):
        a, b = z
        return (a*a+self.h*a*b+self.c*b*b) % self.p

    def normalize(self, a, b):
        p = self.p
        if a % p:
            return 1, (b*pow(a, -1, p)) % p
        return (0, 1) if b % p else zero

    def multiply(self, x, y):
        a, b = x
        c, d = y
        return self.normalize(a*c-self.c*b*d, a*d+b*c+self.h*b*d)

    def times(self, x, *args):
        for y in args:
            x = self.mul[x, y]
        return x

    def allowed_units(self, alpha):
        key = tuple(self.classes[z] for z in alpha)
        if key not in self.retained:
            u, r = len(self.units), len(self.zeros)
            p, k = self.p, self.kappa
            roots = {}
            for t in self.units:
                roots.setdefault(self.cube[t], []).append(t)
            eligible = []
            for z in product(*key):
                for w in roots[self.times(*z)]:
                    if all(a == w for a in z) or (w == identity and identity in z):
                        continue
                    eligible.append((*z, w))
            k1, k2, k3 = [k*int(identity in c) for c in key]
            k12 = k*int(key[0] == key[1])
            bad = u*(k1+k2+k3+k12)-3*k1*k2
            assert len(eligible)*k*k == u**3-bad
            if p == 2:
                take = {0:1, 1:3, 2:0}[r]
            else:
                take, rem = divmod((p+1)**3-excluded(p)-3*r*u*u, k*k)
                assert not rem
            assert 0 <= take <= len(eligible)
            self.retained[key] = set(sorted(eligible)[:take])
            self.counts[key] = bad
        return self.retained[key]

    def selected(self, alpha, beta):
        bad = [i for i in range(3) if not self.norm(alpha[i])]
        if not bad:
            return (*alpha,beta) in self.allowed_units(alpha)
        if self.p != 2:
            return len(bad) == 1
        if len(self.zeros) == 1:
            return len(bad) == 1 and alpha[(bad[0]+1) % 3] == identity
        assert len(self.zeros) == 2
        if len(bad) == 1:
            return True
        return (len(bad) == 3 and alpha[0] == self.zeros[0] and
                any(x != alpha[0] for x in alpha[1:]))

    def enumerate(self, A, B):
        assert self.times(*A) == self.cube[B]
        constants = [self.times(B, self.inv[a]) for a in A]
        outcome = Counter()
        bad_unit = 0
        for xs in product(self.rows, repeat=3):
            alpha = tuple(self.times(a, self.cube[x]) for a, x in zip(A, xs))
            beta = self.times(B, *xs)
            nonunits = sum(not self.norm(x) for x in xs)
            gamma = [self.times(constants[i], xs[j], xs[k], self.inv[xs[i]], self.inv[xs[i]])
                     for i,j,k in cyclic]
            common = all(w[1] == 0 for w in gamma)
            shared = beta[1] == 0 and any(a[1] == 0 for a in alpha)
            if not nonunits and (common or shared):
                bad_unit += 1
            if self.selected(alpha,beta):
                assert not common and not shared
                outcome["kept"] += 1
            outcome["checked"] += 1
        key = tuple(self.classes[z] for z in A)
        assert self.counts[key] == bad_unit
        assert outcome["kept"] == (self.p+1)**3-excluded(self.p)
        return outcome

def finite_rings():
    totals = Counter()
    rows = []
    for p in (2, 3, 5, 7, 11, 13, 19):
        # Split, ramified, inert models, including characteristic two.
        c = next(c for c in range(1, p) if all((t*t-t+c) % p for t in range(p)))
        for j, (h, f) in enumerate(((1,0), (0,0), (1,c))):
            G = Directions(p,h,f)
            assert len(G.zeros) == 2-j
            models = set()
            if p <= 5:
                choices = G.units
            else:
                choices = [t[0] for t in G.cosets]
            for x,y,b in product(choices, repeat=3):
                z = G.times(G.cube[b], G.inv[x], G.inv[y])
                models.add(((x,y,z),b))
            rec = Counter()
            for a,b in sorted(models):
                rec.update(G.enumerate(a,b))
            rec["models"] = len(models)
            rec["cube_class_patterns"] = len(G.counts)
            assert len(G.counts) == G.kappa**2
            totals.update(rec)
            rows.append([p, len(G.zeros), len(models), len(G.counts), rec["checked"], rec["kept"]])
    return dict(totals=totals, rows=rows,
                columns=["prime","nonunit_directions","models","patterns","tested","kept"])


def exact(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def coordinates(Q, n):
    v, a, b, c = Q
    x, y, z = n
    m = a*b*c-v**3
    S = b*c*x**3+a*c*y**3+a*b*z**3
    T = c*(x*y)**3+b*(x*z)**3+a*(y*z)**3
    H = x*y*z
    Y = tuple(exact(Q[i+1]*n[j]*n[k]-v*n[i]**2,m) for i,j,k in cyclic)
    u = exact(v*S-(2*a*b*c+v**3)*H,m*m)
    D = exact((S-3*v*v*H)**2-4*m*(T-3*v*H*H),m**4)
    assert D % 4 in (0,1)
    assert u*u-D*v*v == 4*prod(Y)
    return Y, u, D


def check_lines():
    counts = Counter()
    example = {}
    for v, a, b, c in product(range(1,6), (1,-1,2,3), (1,2,3,5), (1,-2,3,7)):
        m = a*b*c-v**3
        M = abs(m)
        if M < 2 or gcd(v,M) != 1:
            continue
        Q = (v,a,b,c)
        for l in range(M):
            if (a*l**3-b) % M:
                continue
            k = (v*pow(a*l,-1,M)) % M
            assert gcd(l*k,M) == 1
            (A,B,C), U,_ = coordinates(Q,(1,l,k))
            counts["directions"] += 1
            for x in range(M):
                for s,t in ((0,1),(1,0),(-2,3),(2,-1),(-1,-2)):
                    n = x,l*x+m*s,k*x+m*t
                    Y,u,D = coordinates(Q,n)
                    assert Y == (x*x*A+a*(x*(s*k+t*l)+m*s*t),
                                 x*x*B+b*x*t-v*(2*l*x*s+m*s*s),
                                 x*x*C+c*x*s-v*(2*k*x*t+m*t*t))
                    assert u == (x**3*U+x*x*((k-3*a*c*B)*s+(l-3*a*b*C)*t)
                                 +x*(3*v*(a*c*l*s*s+a*b*k*t*t)-(2*a*b*c+v**3)*s*t)
                                 +m*v*(a*c*s**3+a*b*t**3))
                    g = gcd(x,M)
                    assert gcd(M,*n) == g and all(z % g == 0 for z in (*Y,u))
                    assert D % (g*g) == 0
                    counts["vectors"] += 1
                    if g > 1:
                        counts["nongenerators"] += 1
                        if g % 2 == 0:
                            counts["even_common_factor"] += 1
                            assert D % 16 not in (8,12)
                        if g % 2 == 0 and D < -4 and all(n) and min(Y)>0 and not example:
                            example = dict(Q=Q,n=n,m=m,g=g,Y=Y,u=u,D=D)
                    if -500000 <= D < -4 and min(Y)>1 and R["ideals"]["fundamental"](-D):
                        assert g == 1
                        for i in range(3):
                            r = gcd(Y[i],Q[i+1])
                            assert r == gcd(Y[i],-D) and r % 4
                            assert gcd(Y[i]//r,-D) == 1
                        counts["fundamental_positive"] += 1
    return dict(counts=counts,example=example)

@lru_cache(None)
def direction_ring(d, p):
    h = d % 2
    return Directions(p, h, (d+h)//4)


def selected(d, p, alpha, beta, sign):
    ring = direction_ring(d,p)
    def pair(item):
        w, q = item
        return ring.normalize(exact(sign*w-(d % 2)*q,2),q)
    return ring.selected(tuple(map(pair,alpha)),pair(beta))


def fields():
    counts, examples = Counter(), {}
    cases = []
    for B,d in [(7,3299),(7,3896),(8,5703),(9,9748),(14,45131),(16,125848)]:
        assert B**4 <= d < 2*B**4 and R["ideals"]["fundamental"](d)
        labels = R["planes"]["order_three_lines"](d, None)
        classes = [(n, s*r) for n, r in labels for s in (-1,1)]
        assert len(classes) == 8, d
        options = {f: one["theta_row"](d,f,B) for f in classes}
        triples = [(f,g,R["inverse"](R["compose"](d,f,g)))
                   for f,g in product(classes,repeat=2) if f != R["inverse"](g)]
        representatives = sorted({min(tuple(sorted(row)), tuple(sorted(map(R["inverse"],row))))
                                  for row in triples})
        assert len(triples) == 56 and len(representatives) == 8
        # These are test inputs. Selection need not respect permutation or conjugation.
        primes = [p for p in (2,3) if p*p <= B]
        t = Counter()
        for f,g,h in representatives:
            for chosen in product(options[f],options[g],options[h]):
                t["ideal_triples"] += 1
                Y,alpha,(u,v) = one["generators"](d,chosen)
                a,b,c = q = tuple(r for w,r in alpha)
                m = a*b*c-v**3
                M = abs(m)
                if v == 0 or M <= 15*B**7 or gcd(v,M) != 1:
                    continue
                n = tuple(exact(v*w-u*r,2*y) for y,(w,r) in zip(Y,alpha))
                if not all(n) or gcd(*n) != 1:
                    continue
                x,y,z = n
                l = y*pow(x,-1,M) % M
                k = v*pow(a*l,-1,M) % M
                assert (a*l**3-b) % M == 0 and (z-k*x) % M == 0
                Q = v,a,b,c
                assert max(map(abs,Q))**2 <= 9*B**5 and max(map(abs,n)) <= 3*B**4
                assert coordinates(Q,n) == (Y,u,-d)
                assert one["shortest"](M,(1,l,k)) == {n,tuple(-s for s in n)}
                mask = [all(selected(d,p,alpha,(u,v),s) for p in primes) for s in (1,-1)]
                t["shortest_pairs"] += 1
                t["signs_"+str(sum(mask))] += 1
                if str(sum(mask)) not in examples:
                    examples[str(sum(mask))] = dict(B=B,D=-d,Q=Q,n=n,l=l,k=k,m=m,Y=Y,
                                                  u=u,alpha=alpha,primes=primes,signs=mask)
        cases.append(dict(B=B,D=-d,counts=t))
        counts.update(t)
    return dict(totals=counts,cases=cases,examples=examples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print(json.dumps(dict(rings=finite_rings(),lattices=check_lines(),fields=fields()),
                     indent=2,sort_keys=True))
