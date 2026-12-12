"""Check the full-target residue identity. Python 3.11+, standard library."""
from ast import literal_eval
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parent
arith = root/"check-small-ideal-classes.py"
source = root/"splitting-pattern-census.txt"
assert sha256(arith.read_bytes()).hexdigest() == "09a1fda6771e69e1f8d28f3aa302476a588576f4ef1e4d37c1e9a40f9ba8197c"
assert sha256(source.read_bytes()).hexdigest() == "acbf3ee1637669f0add2b48b5cbfbe0f138d02633b004c47fa425058fdc3d34c"
ideals = runpy.run_path(str(arith))


def divide(a,b):
    q,r = divmod(a,b)
    assert r == 0
    return q


def val(a,p):
    assert a > 0 and p >= 2
    n = 0
    while a%p == 0:
        a //= p
        n += 1
    return n


def parts(n,top=None):
    if n == 0:
        yield ()
    for j in range(min(n,top or n),0,-1):
        for rest in parts(n-j,j):
            yield (j,)+rest


def shapes(n):
    return [s for j in range(n+1) for s in parts(j)]


def name(s):
    return ".".join(map(str,s)) or "0"


def columns(s):
    return tuple(sum(x >= j for x in s) for j in range(1,max(s,default=0)+1))


@cache
def hom(p,s,t):
    return p**sum(min(i,j) for i in s for j in t)


@cache
def onto(p,s,t):
    def killed(j):
        return p**sum(min(i,j) for i in s)
    return prod(max(0,killed(j)-p**i*killed(j-1)) for i,j in enumerate(t))


@cache
def settings(p,g,b):
    n = p**sum(g)
    u = onto(p,g,g)
    v = val(u,p)
    assert v == sum(x*x for x in columns(g))-sum(x*(x+1)//2 for x in Counter(g).values())
    return n,u,v+b,n**b*p**(v+b),n**b*u


@cache
def digits(p,g,N):
    _,u,k,_,_ = settings(p,g,1)
    b = 1
    while N*u >= p**(k-1+b):
        b += 1
    return b


@cache
def root_types(p,t,b):
    # Add b simultaneous p-th roots. Process longest cyclic factors first.
    states = {(0,()):1}
    for j in range(max(t,default=0),0,-1):
        for _ in range(t.count(j)):
            after = Counter()
            for (r,history),count in states.items():
                after[r,history] += count*p**r
                if r < b:
                    after[r+1,history] += count*(p**b-p**r)
            states = after
        states = {(r,(r,)+hist):num for (r,hist),num in states.items()}
    out = Counter()
    for (r,hist),num in states.items():
        col = columns(t)
        ranks = (b,)+hist+(0,)
        new = tuple(n+ranks[j]-ranks[j+1] for j,n in enumerate(col+(0,)))
        assert sorted(new,reverse=True)==list(new)
        typ = columns(new)
        assert sum(typ)==sum(t)+b and max(typ,default=0)<=max(t,default=0)+1
        assert typ.count(1) >= b-r
        out[typ] += num*p**((sum(t)-len(t))*b)
    assert sum(out.values()) == p**(b*sum(t))
    return out


@cache
def kernels(p,g):
    # Pairs (type of G/K, type of K) counted by explicit subgroups of the small target.
    m = tuple(p**e for e in g)
    points = list(product(*(range(n) for n in m)))
    zero = (0,)*len(g)
    def scaled(i,x):
        return tuple(i*a%n for a,n in zip(x,m))
    def add(x,y):
        return tuple((a+b)%n for a,b,n in zip(x,y,m))
    def shape(seq):
        return tuple(sum(c>=j for c in seq) for j in range(1,max(seq,default=0)+1))
    powers = [{x:scaled(p**j,x) for x in points} for j in range(1,max(g,default=0)+1)]
    tiny = frozenset([zero])
    known = {tiny}
    stack = [tiny]
    counts = Counter()
    while stack:
        K = stack.pop()
        a,b = len(K),len(points)//len(K)
        ak,bk = [],[]
        for f in powers:
            x = len({f[y] for y in K})
            z = len(set(f.values()))
            y = divide(z,len(K.intersection(f.values())))
            ak.append(val(divide(a,x),p))
            bk.append(val(divide(b,y),p))
            a,b = x,y
        h,t = shape(ak),shape(bk)
        assert sum(h)+sum(t)==sum(g)
        counts[t,h] += 1
        for x in points:
            if x not in K and scaled(p,x) in K:
                larger = frozenset(add(y,scaled(i,x)) for i in range(p) for y in K)
                assert len(larger) == len(K)*p
                if larger not in known:
                    known.add(larger)
                    stack.append(larger)
    for t in {t for t,h in counts}:
        assert sum(n for (b,h),n in counts.items() if b==t)*onto(p,t,t)==onto(p,g,t)
    return counts


@cache
def coefficients(p,g,k,b):
    # Remove the same number of cyclic factors of order p from every source type.
    out = Counter()
    total = 0
    padding = max(0,b-len(g))
    for (t,h),mult in kernels(p,g).items():
        size = p**sum(h)
        generated = p**((sum(h)-len(h))*k)*prod(max(0,p**k-p**i) for i in range(len(h)))
        total += mult*generated
        for s,count in root_types(p,t,b).items():
            if generated:
                assert s.count(1) >= padding
                small = s[:len(s)-padding]
                out[small] += mult*generated*size**b*count
                assert sum(small) <= sum(g)+len(g)
                assert max(small,default=0)<=max(g,default=0)+1
    assert total == p**(k*sum(g)) and sum(out.values()) == total*p**(b*sum(g))
    return out


@cache
def by_types(p,g,a,k,b):
    return p**(len(a)*max(0,b-len(g)))*sum(
        c*hom(p,t,a) for t,c in coefficients(p,g,k,b).items())


def finite(p,g,a,b):
    n,u,k,M,W = settings(p,g,b)
    N = by_types(p,g,a,k,b)
    assert N%M == (W*int(g==a))%M
    alt = by_types(p,g,a,len(g)+b,b)
    assert alt%M == N%M
    return N


def read_data():
    fields = {}
    for s in source.read_text(encoding="utf-8-sig").splitlines():
        if s.startswith("FIELD|"):
            _,D,h,a = s.split("|")
            d = -int(D)
            assert d not in fields
            fields[d] = int(h),tuple(literal_eval(a))
    assert sorted(fields) == [d for d in range(1,40001) if ideals["fundamental"](d)]
    return fields


def enumerate_forms(bound):
    forms = defaultdict(list)
    for a in range(1,isqrt(bound//3)+1):
        for b in range(1-a,a+1):
            start = a+int(b<0)
            for c in range(start,(bound+b*b)//(4*a)+1):
                d = 4*a*c-b*b
                if gcd(a,b,c) == 1:
                    forms[d].append((a,b))
    return forms


def one_field(d,forms,h,reference,primes,stats,Nfields):
    # Reduced positive forms, with primitive ideal multiplication and Gauss reduction.
    assert len(forms) == h and len(set(forms)) == h
    u = d%2
    v = (d+u)//4
    ideals_list = [(a,((b-u)//2)%a) for a,b in forms]
    indices = {f:i for i,f in enumerate(forms)}
    assert ideals_list[0] == (1,0)
    @cache
    def add(i,j):
        if not i or not j:
            return i+j
        if i>j:
            return add(j,i)
        ideal = ideals["primitive_product"](u,v,ideals_list[i],ideals_list[j])
        a,b,c = ideals["reduced_form"](d,u,ideal)
        assert 4*a*c-b*b == d
        return indices[a,b]
    @cache
    def mul(i,n):
        if n < 2:
            return i*n
        m = mul(i,n//2)
        z = add(m,m)
        return add(z,i) if n%2 else z
    details = []
    for p,targets in primes.items():
        exponent = val(h,p)
        if exponent:
            pmap = [mul(i,p) for i in range(h)]
            histogram = Counter(pmap)
            killed = [[0]]
            rank = []
            for j in range(1,exponent+1):
                prev = set(killed[-1])
                killed.append([i for i,y in enumerate(pmap) if y in prev])
                rank.append(val(divide(len(killed[-1]),len(prev)),p))
            assert len(killed[-1])==p**exponent
            assert sorted(rank,reverse=True)==rank
            a = tuple(sum(e>=i for e in rank) for i in range(1,rank[0]+1))
        else:
            # Powering by p permutes A. Every map from a p-group is trivial.
            histogram = {0:1}
            killed = [[0]]
            a = ()
        if p==3:
            assert a == reference
        assert sum(a)==exponent
        @cache
        def cycle(x):
            acc = [0]
            z = x
            while z:
                acc.append(z)
                z = add(z,x)
                assert len(acc) <= h
            return tuple(acc)
        @cache
        def join(H,x):
            if x in H:
                return H
            return frozenset(add(i,j) for i in H for j in cycle(x))
        matches = []
        for g in targets:
            n,aut,k,M,V = settings(p,g,1)
            b = digits(p,g,Nfields)
            _,_,kb,Mb,W = settings(p,g,b)
            total = block = maps = injective = 0
            choices = [killed[min(j,exponent)] for j in g]
            for images in product(*choices):
                H = frozenset([0])
                for x in images:
                    H = join(H,x)
                ker = divide(n,len(H))
                # For each class z with z^p in H there are ker choices of y.
                pairs = ker*sum(histogram.get(z,0) for z in H)
                assert pairs%n == 0
                total += ker**k*pairs
                block += ker**kb*pairs**b
                maps += 1
                injective += int(ker==1)
            assert maps==hom(p,g,a)
            assert total==finite(p,g,a,1)
            assert block==finite(p,g,a,b)
            assert total%M == V%M*int(a==g)
            stats["totals"][p,g,b] += block
            if total%M:
                matches.append(g)
            stats["comparisons"] += 1
            stats["maps"] += maps
            stats["injective"] += injective
            stats["nonzero"] += int(total%M>0)
            stats["solutions"] += total
            if d in (3,23,3299,4027,3321607) and p==3:
                details.append(dict(type=name(g),maps=maps,count=total,residue=total%M))
        assert matches==([a] if a in targets else [])
        stats["groups"][p,name(a)] += 1
        cycle.cache_clear()
        join.cache_clear()
    add.cache_clear()
    mul.cache_clear()
    return dict(D=-d,h=h,shape=name(reference),samples=details)


def make_stats():
    stats = Counter()
    stats["groups"] = Counter()
    stats["totals"] = Counter()
    return stats


def tidy(stats):
    raw = stats.pop("groups")
    saved = []
    for (p,g,b),N in sorted(stats.pop("totals").items()):
        n,u,k,M,W = settings(p,g,b)
        rem = N%M
        recovered = divide(rem,W)
        assert recovered==raw[p,name(g)]
        saved.append(dict(p=p,type=name(g),b=b,k=k,coefficients=len(coefficients(p,g,k,b)),
                          total=N,modulus=M,remainder=rem,scale=W,recovered=recovered))
    stats["totals"] = saved
    return dict(**stats,groups=[dict(p=p,type=t,fields=v) for (p,t),v in sorted(raw.items())])


def real_cases():
    field_rows = read_data()
    stats = make_stats()
    forms = enumerate_forms(40000)
    selected = []
    primes = {3:shapes(3)+[(4,)],5:shapes(2),7:shapes(2)}
    for d,(h,ref) in sorted(field_rows.items()):
        actual = one_field(d,forms[d],h,ref,primes,stats,len(field_rows))
        if actual["samples"]:
            selected.append(actual)
    assert stats["comparisons"] == len(field_rows)*sum(map(len,primes.values()))
    return dict(fields=len(field_rows),tests=tidy(stats),examples=selected)


def high_rank():
    d = 3321607
    fs = []
    for a in range(1,isqrt(d//3)+1):
        for b in range(1-a,a+1):
            c,r = divmod(d+b*b,4*a)
            if not r and c >= a+int(b<0) and gcd(a,b,c)==1:
                fs.append((a,b))
    assert ideals["fundamental"](d)
    stats = make_stats()
    example = one_field(d,fs,567,(2,1,1),{3:shapes(3)+[(2,1,1)]},stats,1)
    return dict(example=example,tests=tidy(stats))


def matrix(p,r,t,d):
    return divide(prod((p**r-p**i)*(p**t-p**i) for i in range(d)),
                  prod(p**d-p**i for i in range(d)))


def sharpness():
    cases = 0
    for p,r,b in product((2,3,5,7,11),range(1,9),(1,2,4,8)):
        n,u,k,M,W = settings(p,(2,)*r,b)
        # All maps from (C_{p^2})^r to (C_p)^r are r by r matrices.
        def total(j):
            return n**b*sum(matrix(p,r,r,d)*p**((2*r-d)*j+(r-d)*b) for d in range(r+1))
        assert sum(matrix(p,r,r,d) for d in range(r+1)) == p**(r*r)
        assert total(r+b)%M==0
        lowered = total(r+b-1)
        if r==1 or b==1:
            assert lowered%M != 0
        # Change the codomain so that surjections have a kernel of size p.
        g,a = (2,)*r,(2,)*(r-1)+(1,)
        gl = matrix(p,r,r,r)
        assert onto(p,g,a) == gl*p**(r*(r-1)) == divide(u,p**r)
        surjective = n**b*onto(p,g,a)*p**(r+b-1)
        assert surjective == W*p**(b-1) and surjective%M != 0
        assert surjective*p%M == 0
        if r == 1 or (r == 2 and p <= 3):
            assert by_types(p,g,a,r+b-1,b)%M == surjective%M
            assert by_types(p,g,a,r+b,b)%M == 0
        cases += 1
    return cases


def synthetic():
    rows = []
    for p,limit,source_bound in ((2,5,8),(3,4,8),(5,3,7),(7,2,6),(11,2,6)):
        cases = 0
        for g in shapes(limit):
            for a in shapes(source_bound):
                for b in (1,2,5):
                    finite(p,g,a,b)
                    cases += 1
        rows.append(dict(p=p,target_exponent_sum=limit,source_exponent_sum=source_bound,
                         comparisons=cases))
    return rows


def report():
    data = real_cases()
    examples = high_rank()
    rows = synthetic()
    assert sum(x["comparisons"] for x in rows)==7896
    return dict(fields=data,extra=examples,partition_checks=rows,sharpness_cases=sharpness())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(report(),sort_keys=True,indent=2))
