"""Check lifted cubic directions, content and recovery. No external packages."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parent
src = root/"check-rank-window.py"
assert sha256(src.read_bytes()).hexdigest() == "effe74066cce4fbc7744cb99e34e6c4819ca8296cebde7d70aef93da15506f9d"
window = runpy.run_path(str(src))
one, I, dot = (window[k] for k in ("one", "I", "dot"))
nearest, exact = (window[k] for k in ("nearest", "exact"))


def support(H, g):
    """Largest divisor of H with primes in g."""
    B = H
    while (z := gcd(g, B)) > 1:
        B //= z
    return H//B


def lift(b, a, w, g, D):
    """Lift b w^3 = a from g to D. Both moduli have the same primes."""
    assert (b*w**3-a) % g == 0 and gcd(6*a*b, g) == 1
    h = g
    while h < D:
        h = gcd(h*h, D)
        w = (w-(b*w**3-a)*pow(3*b*w*w, -1, h)) % h
        assert (b*w**3-a) % h == 0
    return w


def lattice(Q, g, l, w):
    v,a,b,c = Q
    M = abs(a*b*c-v**3)
    H = exact(M, g*g)
    assert gcd(v, M) == gcd(g, 6) == 1 and H
    assert 0 <= l < H and (a*l**3-b) % H == 0 and 0 <= w < g
    k = v*pow(a*l, -1, H) % H
    h = support(H, g)
    G = g*g*h
    L = lift(b, a, w, g, G)
    K = a*pow(v*L, -1, G) % G
    assert (c*K**3-a) % G == 0
    if (1+L*l+K*k) % h:
        return None
    W = ((1+L*l+K*k)//h)*pow(H//h, -1, g) % g
    A = -W*pow(L, -1, g) % g
    B = -K*pow(L, -1, g) % g
    rows = (g,g*(l+H*A),g*k), (0,M,0), (0,g*H*B,g*H)
    assert dot(rows[0],one["cross"](*rows[1:])) == M*M
    for x,y,z in rows:
        assert x%g == y%g == z%g == 0
        assert (y-x*l) % (g*H) == (z-x*k) % (g*H) == (x+L*y+K*z) % G == 0
    return rows, (1,L,K), G


def coordinates(rows, n):
    a,b,c = rows
    r = exact(n[0],a[0])
    t = exact(n[2]-a[2]*r,c[2])
    s = exact(n[1]-a[1]*r-c[1]*t,b[1])
    return r,s,t


def reduce_basis(rows):
    """Exact rank-three reduction with delta = 3/4."""
    a,b,c = rows
    def subtract(x,y,m):
        return tuple(s-m*t for s,t in zip(x,y))
    while True:
        A = dot(a,a)
        b = subtract(b,a,nearest(dot(a,b),A))
        if 4*dot(b,b)<3*A:
            a,b=b,a
            continue
        B = A*dot(b,b)-dot(a,b)**2
        c = subtract(c,b,nearest(A*dot(b,c)-dot(a,b)*dot(a,c),B))
        c = subtract(c,a,nearest(dot(a,c),A))
        if 4*(A*dot(c,c)-dot(a,c)**2)<3*B:
            b,c=c,b
            continue
        assert 2*abs(dot(a,b))<=A and 2*abs(dot(a,c))<=A
        assert 2*abs(A*dot(b,c)-dot(a,b)*dot(a,c))<=B
        assert abs(dot(a,one["cross"](b,c))) == dot(rows[0],one["cross"](*rows[1:]))
        for r in a,b,c:
            assert gcd(*coordinates(rows,r)) == 1
        return a


def label(Q, n, Y):
    v,a,b,c = Q
    M = abs(a*b*c-v**3)
    g = gcd(*n)
    H = exact(M, g*g)
    x,y,z = [u//g for u in n]
    assert gcd(x*y*z,H) == 1
    l = y*pow(x, -1, H) % H
    w = Y[0]*c*pow(v*Y[2], -1, g) % g
    return g,l,w


def check_lift(d, Q, n, Y, u, missing, R, tests, examples):
    v,a,b,c = Q
    M = abs(a*b*c-v**3)
    g,l,w = label(Q,n,Y)
    rows, vec, G = lattice(Q,g,l,w)
    assert dot(n,vec)%G == 0 and gcd(*coordinates(rows,n)) == 1
    assert window["unit"]["coordinates"](Q,n) == (Y,u,-d)
    # Compute |A(t)|^2 from traces, independently of lattice membership.
    P = prod(Y)
    tr = [exact(2*q*P+u*r*Y[i], v*Y[i]) for i,(q,r) in enumerate(zip(Q[1:],n))]
    assert all(t*t+d*j*j == 4*P*s for t,j,s in zip(tr,n,Y))
    for t in rows:
        square = sum(Y[j]*Y[k]*t[i]**2+tr[i]*t[j]*t[k] for i,j,k in one["cyclic"])
        assert square % (M*M) == 0
        assert square == 0 or square >= M*M*missing
    first = reduce_basis(rows)
    norm = dot(n,n)
    assert dot(first,first) <= 4*norm
    hit = first == n or first == tuple(-a for a in n)
    tests["labels"] += 1
    if M*M*missing > 4*norm*sum(P//y for y in Y):
        tests["guaranteed"] += 1
        assert hit
    if missing == 1 and hit:
        assert norm*norm <= 48*M*M*R*R
        tests["equal_recovered"] += 1
    shared = gcd(g,M//(g*g)) > 1
    if shared:
        tests["overlap"] += 1
    if hit:
        tests["recovered"] += 1
    keep = hit and norm > 7*M*R
    if keep:
        assert missing > 1
        tests["accepted_signs"] += 1
        assert label(Q, first, Y) == (g,l,w)
    key = "overlap" if shared else "separate"
    key += "_accepted" if keep else "_other"
    if key not in examples:
        examples[key] = dict(D=-d, R=R, Q=Q, M=M, g=g, l=l, w=w, G=G, coeff=vec,
                             vector=n, Y=Y, first=first, squared_length=norm,
                             missing_norm=missing, basis=rows)
    return (Q,g,l,w) if keep else None


def census(d, R):
    lines = I["planes"]["order_three_lines"](d,None)
    classes = [(a,t*b) for a,b in lines for t in (-1,1)]
    choices = {f:one["theta_row"](d,f,R) for f in classes}
    stats = Counter()
    examples = {}
    found = {}
    for f,h in product(classes,repeat=2):
        if f == I["inverse"](h):
            continue
        j = I["inverse"](I["compose"](d,f,h))
        missing = I["compose"](d,h,I["inverse"](j))[0]
        for triple in product(choices[f],choices[h],choices[j]):
            stats["triples"] += 1
            Y,alpha,(u,v) = one["generators"](d,triple)
            q = tuple(z for w,z in alpha)
            M = abs(prod(q)-v**3)
            if not v or M < 2 or gcd(v,M) != 1:
                continue
            n = tuple(exact(v*w-u*z,2*y) for y,(w,z) in zip(Y,alpha))
            g = gcd(*n)
            if not all(n) or g == 1 or gcd(g,6*prod(Y)) != 1:
                continue
            for sa,sb in product((-1,1),repeat=2):
                signs = sa,sb,sa*sb
                Q = v,*(s*t for s,t in zip(signs,q))
                r = tuple(s*t for s,t in zip(signs,n))
                key = check_lift(d,Q,r,Y,u,missing,R,stats,examples)
                if key is not None:
                    if key in found:
                        assert found[key] == tuple(-u for u in r)
                        found[key] = None
                    else:
                        found[key] = r
    assert all(x is None for x in found.values())
    assert 2*len(found) == stats["accepted_signs"]
    return dict(D=-d, R=R, T=len(classes)+1, stats=stats, extra=len(found), examples=examples)


def windows_2():
    t = Counter()
    new = []
    for d in range(2048,32768):
        if not I["ideals"]["fundamental"](d):
            continue
        row = census(d,2)
        t.update(row["stats"])
        t.update(fields=1, extras=row["extra"])
        if row["extra"]:
            t["helped"] += 1
            old = window["census"](2**(d.bit_length()-1),2,d)
            after = window["score"](old["pair_count"]+row["extra"],2)
            assert after == 6 and old["read"] in (0,6)
            if not old["pair_count"]:
                t["new"] += 1
                new.append(-d)
    assert new == [-19427] and t["extras"] == 190
    assert t["triples"] == 189558 and t["fields"] == 9338
    input_file = root/"RankWindowCheck.json"
    assert sha256(input_file.read_bytes()).hexdigest() == "2dcb0027d462d01bf303a57334af39a76fe520089d9c0995053f98f7f5d6156d"
    old = json.loads(input_file.read_text())["search"]["totals"]
    assert old["read"] == 258 and old["roots"] == 3696
    assert t["accepted_signs"] == 2*t["extras"]
    return dict(totals=t, newly_detected=new, all_scores=old["read"]+6*t["new"],
                all_successes=old["roots"]+t["extras"])


def all_labels(Q):
    """Enumerate all roots for this actual integer input, no field oracle."""
    v,a,b,c = Q
    M = abs(a*b*c-v**3)
    for g in range(1,isqrt(M)+1):
        if M%(g*g) or gcd(6,g) > 1:
            continue
        H = M//(g*g)
        for l in range(H):
            if (a*l**3-b)%H:
                continue
            for w in range(g):
                if (b*w**3-a)%g:
                    continue
                data = lattice(Q,g,l,w)
                if data is not None:
                    yield (g,l,w),data


def integer_search(Q, X, R):
    v,a,b,c = Q
    M = abs(a*b*c-v**3)
    assert max(map(abs,Q))**4 <= 81*R**6*X
    found = []
    total = 0
    for tag,(rows,_,_) in all_labels(Q):
        total += 1
        n = reduce_basis(rows)
        if not all(n) or gcd(*n) != tag[0] or max(map(abs,n))**2 > 9*R**4*X:
            continue
        if dot(n,n) <= 7*M*R:
            continue
        try:
            Y,u,D = window["unit"]["coordinates"](Q,n)
        except (AssertionError,ArithmeticError):
            continue
        d = -D
        if X <= d < 2*X and I["ideals"]["fundamental"](d) and min(Y)>0:
            if all(d*R**2 <= 4*y*y < 4*d*R**2 for y in Y):
                if gcd(prod(Y),tag[0]) == 1 and label(Q,n,Y) == tag:
                    found.append((tag,n,D))
    assert ((5,698,2),(-530,65,-475),-19427) in found
    return dict(Q=Q, labels=total, accepted=found)


def local():
    """Enumerate all multiples of g modulo M on small lifted lattices."""
    summary = Counter()
    for M in (25,49,125,175,343,625,1225):
        Q = (1,1,1,M+1)
        for (g,l,w),(rows,vec,G) in all_labels(Q):
            if g == 1 or M//g > 60:
                continue
            H = M//(g*g)
            k = pow(l,-1,H)
            count = 0
            for i,j,r in product(range(M//g), repeat=3):
                n = g*i,g*j,g*r
                line = (j-i*l)%H == (r-i*k)%H == dot(vec,n)%G == 0
                b = (n[2]-rows[0][2]*i)//rows[2][2]
                basis = (n[2]-rows[0][2]*i)%rows[2][2] == 0 and (
                    n[1]-rows[0][1]*i-rows[2][1]*b)%M == 0
                assert basis == line
                count += line
            assert count == M
            summary.update(lattices=1, residues=(M//g)**3, members=count)
    return summary


def report():
    examples = [census(d,R) for d,R in [(19427,2),(3299,7),(3321607,2),(3321607,3),(3640387,2)]]
    assert examples[0]["extra"] == 24
    ex = examples[3]["examples"]["overlap_accepted"]
    assert ex["g"] == 7 and ex["G"] == 343
    short = tuple(a%7 for a in ex["coeff"])
    assert dot(ex["vector"],short)%343 == 245
    assert dot(ex["vector"],ex["coeff"])%343 == 0
    assert ex["basis"][1][1] == ex["M"]
    return dict(examples=examples, finite=windows_2(), local=local(),
                direct=integer_search((23,41,-28,21),16384,2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(report(),sort_keys=True,indent=2))