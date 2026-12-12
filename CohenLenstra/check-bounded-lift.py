"""Split the determinant into coprime moduli and test the bounded search."""
from collections import Counter
from hashlib import sha256
from itertools import product, combinations_with_replacement
from math import gcd, prod
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parent
src = root/"check-fixed-width.py"
assert sha256(src.read_bytes()).hexdigest() == "58ecb7ed5258999bcb54efa9add907c2bd8eac1e78dff6b0ef4a72b4bd0feb34"
fixed = runpy.run_path(str(src))
factors, lift = fixed["factors"], fixed["lift"]
one, I, dot, exact = (fixed[k] for k in ("one","I","dot","exact"))
window = lift["window"]


def split_modulus(M):
    fs = factors(M)
    s = prod(p**(e//2) for p,e in fs)
    B = prod(p**e for p,e in fs if e >= 2)
    U = prod(p for p,e in fs if e == 1)
    assert M == U*B and gcd(U,B) == 1 and B <= s**3 and B%(s*s) == 0
    return s,B,U


def combine(a,b,m,n):
    assert 0 <= a < m and 0 <= b < n and gcd(m,n) == 1
    c = a+m*((b-a)*pow(m,-1,n)%n)
    assert c%m == a and c%n == b and 0 <= c < m*n
    return c


def roots(a,b,m):
    # Lift all unit roots one digit at a time. This also handles 2 and 3.
    if m == 1:
        return [0]
    out,acc = [0],1
    for p,e in factors(m):
        candidates,t = [0],1
        for _ in range(e):
            candidates = [l for i in range(p) for z in candidates
                          if (a*(l:=z+i*t)**3-b)%(t*p) == 0]
            t *= p
        out = [combine(x,y,acc,t) for x,y in product(out,candidates)]
        acc *= t
    assert acc == m and len(set(out)) == len(out)
    return out


def labels(Q,R):
    v,a,b,c = Q
    M = abs(a*b*c-v**3)
    assert v > 0 and a*b*c and M >= 2 and gcd(v,M) == 1
    s,B,U = split_modulus(M)
    if s > R**5:
        return
    outer = roots(a,b,U)
    for g in range(1,s+1):
        if s%g or gcd(g,6) > 1:
            continue
        small = B//(g*g)
        inner = roots(a,b,small)
        for z,w in product(inner,roots(b,a,g)):
            h = lift["support"](small,g)
            G = g*g*h
            assert B%G == 0 and G <= R**15
            L = lift["lift"](b,a,w,g,G)
            K = a*pow(v*L,-1,G)%G
            if (1+L*z+K*v*pow(a*z,-1,h))%h:
                continue
            for x in outer:
                l = combine(x,z,U,small)
                data = lift["lattice"](Q,g,l,w)
                assert data is not None and data[2] == G
                yield (g,l,w),data


def test_box(B,R):
    stats = Counter()
    examples = {}
    for v in range(1,B+1):
        for a,b,t in combinations_with_replacement(range(1,B+1),3):
            for c in (t,-t):
                Q = v,a,b,c
                M = abs(a*b*c-v**3)
                if M < 2 or gcd(v,M) > 1:
                    continue
                s,Z,U = split_modulus(M)
                stats["inputs"] += 1
                all_tags = list(lift["all_labels"](Q))
                actual = list(labels(Q,R))
                assert sorted(actual) == (sorted(all_tags) if s <= R**5 else [])
                stats["all_labels"] += len(all_tags)
                stats["bounded_labels"] += len(actual)
                if s > R**5:
                    stats["removed_inputs"] += 1
                    if all_tags and "cut" not in examples:
                        examples["cut"] = dict(Q=Q,M=M,s=s,labels=len(all_tags))
                    continue
                if Z>1 and U>1:
                    stats["both"] += 1
                stats["lifts"] += sum(g>1 for (g,l,w),data in actual)
                stats["overlapping"] += sum(G>g*g for (g,l,w),(rows,col,G) in actual)
                if any(G>g*g and U>1 for (g,l,w),(rows,col,G) in actual):
                    examples.setdefault("shared",dict(Q=Q,M=M,s=s,Z=Z,U=U,
                                        tags=[tag for tag,data in actual]))
    return dict(bound=B,R=R,tests=stats,examples=examples)


def direct(Q,X,R):
    # Only the integers Q,X,R are inputs to this search.
    assert max(map(abs,Q))**4 <= 81*R**6*X
    v,a,b,c = Q
    M = abs(a*b*c-v**3)
    s,B,U = split_modulus(M)
    successes = []
    trials = 0
    for tag,(rows,vec,G) in labels(Q,R):
        g,l,w = tag
        trials += 1
        n = lift["reduce_basis"](rows)
        if not all(n) or gcd(*n) != g or max(map(abs,n))**2 > 9*R**4*X:
            continue
        if dot(n,n) <= 7*M*R:
            continue
        try:
            Y,u,D = window["unit"]["coordinates"](Q,n)
        except (ArithmeticError,AssertionError):
            continue
        d = -D
        if not (X <= d < 2*X and I["ideals"]["fundamental"](d) and min(Y)>0):
            continue
        if not (d > 16*R**2 and all(d*R**2 <= 4*y*y < 4*d*R**2 for y in Y)):
            continue
        if gcd(prod(Y),g) == 1 and lift["label"](Q,n,Y) == tag:
            successes.append(dict(tag=tag,n=n,D=D,Y=Y,G=G))
    return dict(Q=Q,X=X,R=R,M=M,s=s,B=B,U=U,trials=trials,successes=successes)

def census(d,R):
    # Work back from one field to all of its successful labels.
    lines = I["planes"]["order_three_lines"](d,None)
    classes = [(a,t*b) for a,b in lines for t in (-1,1)]
    T = len(classes)+1
    stats = Counter()
    choices = {f:one["theta_row"](d,f,R) for f in classes}
    found = {}
    examples = {}
    assert d > 16*R**2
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
            if not all(n) or gcd(g,6*prod(Y)) > 1 or dot(n,n) <= 7*M*R:
                continue
            s,B,U = split_modulus(M)
            assert s%g == 0
            for t1,t2 in product((-1,1),repeat=2):
                signs = t1,t2,t1*t2
                Q = v,*(sign*a for sign,a in zip(signs,q))
                r = tuple(sign*x for sign,x in zip(signs,n))
                tag = lift["label"](Q,r,Y)
                rows,vec,G = lift["lattice"](Q,*tag)
                assert B%G == 0 and dot(r,vec)%G == 0
                assert gcd(*lift["coordinates"](rows,r)) == 1
                first = lift["reduce_basis"](rows)
                stats["reductions"] += 1
                if first not in (r,tuple(-x for x in r)):
                    continue
                assert missing > 1 and window["unit"]["coordinates"](Q,first)[0] == Y
                assert window["unit"]["coordinates"](Q,first)[2] == -d
                assert lift["label"](Q,first,Y) == tag
                assert max(map(abs,first))**2 <= 9*R**4*d
                assert max(map(abs,Q))**4 <= 81*R**6*d
                key = (Q,tag)
                if key in found:
                    assert found[key] == tuple(-x for x in r)
                    found[key] = None
                    continue
                found[key] = r
                stats["unrestricted"] += 1
                stats["max_square_root"] = max(stats["max_square_root"],s)
                if g == 1:
                    stats["one_root"] += 1
                if s <= R**5:
                    stats["bounded"] += 1
                    if g > 1:
                        stats["bounded_lifts"] += 1
                else:
                    stats["loss"] += 1
                    examples.setdefault("removed",dict(Q=Q,M=M,s=s,tag=tag,n=first))
    assert all(x is None for x in found.values())
    assert stats["unrestricted"] == len(found) == stats["bounded"]+stats["loss"]
    scores = {k:window["score"](stats[k],R) for k in ("one_root","unrestricted","bounded")}
    return dict(D=-d,R=R,T=T,tests=stats,examples=examples,scores=scores,actual=max(T-3,0))


def report():
    small = [test_box(12,R) for R in (1,2)]
    raw = [direct((23,41,-28,21),16384,2),direct((267,-110,-107,26),3000000,3)]
    assert [row["successes"][0]["D"] for row in raw] == [-19427,-3321607]
    sample = [census(d,R) for d,R in ((3299,1),(19427,2),(19427,3),(3321607,2),
                                       (3321607,3),(3321607,4))]
    assert sample[1]["tests"]["bounded_lifts"] == 24
    return dict(small=small,direct=raw,sample=sample)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(report(),sort_keys=True,indent=2))
