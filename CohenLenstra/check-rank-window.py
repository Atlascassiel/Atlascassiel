"""Exact tests of the logarithmic window argument. Run with assertions enabled."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
from functools import lru_cache
import json
import runpy

root = Path(__file__).resolve().parent
src = root / "check-unit-lines.py"
assert sha256(src.read_bytes()).hexdigest() == "2036b61ca0e9cd7a0d7fc1f2d77c6487b502cc642b4e37b4d968f8c6fa5acda9"
unit = runpy.run_path(str(src))
one = unit["one"]
I = unit["R"]
dot = one["dot"]
exact = unit["exact"]


def nearest(x,y):
    """Round a rational to nearest, resolving half-integers upwards."""
    return (2*x+y)//(2*y)


@lru_cache(maxsize=50000)
def first(M,l,k):
    """Exact rank-three LLL with parameter 3/4 in the specified basis."""
    a,b,c = (1,l,k),(0,M,0),(0,0,M)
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
        assert abs(dot(a,one["cross"](b,c)))==M*M
        for x,y,z in (a,b,c):
            assert (y-x*l)%M==0 and (z-x*k)%M==0
        return a


def P(r):
    return (3**r-1)*(3**r-3)


def score(N,R):
    j=1
    while 2*P(j)*R**3<N:
        j+=1
    return 3**j-3


def accept(X,R,Q,l):
    """Decide one root with no field data. Return the absolute discriminant."""
    v,a,b,c=Q
    M=abs(a*b*c-v**3)
    assert M>=2 and v>0 and a*b*c and gcd(v,M)==1
    assert 0<=l<M and (a*l**3-b)%M==0
    assert max(map(abs,Q))**4<=81*R**6*X
    k=v*pow(a*l,-1,M)%M
    n=first(M,l,k)
    if max(map(abs,n))**2>9*R**4*X or dot(n,n)<=7*M*R:
        return None
    Y,u,D=unit["coordinates"](Q,n)
    d=-D
    if not X<=d<2*X or not I["ideals"]["fundamental"](d):
        return None
    if min(Y)<=0 or not all(d*R**2<=4*y*y<4*d*R**2 for y in Y):
        return None
    assert gcd(*n)==1
    return d


def census(X,R,d,restricted=None):
    assert X<=d<2*X and I["ideals"]["fundamental"](d) and 16*R*R<X
    lines=I["planes"]["order_three_lines"](d,None)
    classes=[(a,t*b) for a,b in lines for t in (-1,1)]
    rank=0
    while 3**rank<1+len(classes):
        rank+=1
    assert 3**rank==len(classes)+1
    choices={f:one["theta_row"](d,f,R) for f in classes}
    stats=Counter()
    seen={}
    examples={}
    for f,g in product(classes,repeat=2):
        if f==I["inverse"](g):
            continue
        h=I["inverse"](I["compose"](d,f,g))
        assert h in choices and ((f==g)==(g==h))
        missing=I["compose"](d,g,I["inverse"](h))
        assert (missing[0]==1)==(g==h)
        for triple in product(choices[f],choices[g],choices[h]):
            stats["ideal_triples"]+=1
            Y,alpha,(u,v)=one["generators"](d,triple)
            q=tuple(z for w,z in alpha)
            M=abs(prod(q)-v**3)
            if not v or M<2 or gcd(v,M)!=1:
                continue
            n=tuple(exact(v*w-u*z,2*y) for y,(w,z) in zip(Y,alpha))
            if not all(n) or gcd(*n)!=1:
                continue
            norm=dot(n,n)
            # Both directions of a signed solution will be checked.
            for sa,sb in product((-1,1), repeat=2):
                signs=sa,sb,sa*sb
                Q=(v,*(s*t for s,t in zip(signs,q)))
                r=tuple(s*t for s,t in zip(signs,n))
                assert unit["coordinates"](Q,r)==(Y,u,-d)
                x,y,z=r
                l=y*pow(x,-1,M)%M
                k=z*pow(x,-1,M)%M
                assert (Q[1]*l**3-Q[2])%M==0 and (l*k*Q[1]-v)%M==0
                b0=first(M,l,k)
                hit=b0==r or b0==tuple(-w for w in r)
                assert dot(b0,b0)<=4*norm
                if M*M*missing[0]>4*norm*sum(Y[j]*Y[k] for i,j,k in one["cyclic"]):
                    stats["separation"]+=1
                    assert hit
                if not hit:
                    continue
                if f==g:
                    stats["equal_recovered"]+=1
                    assert norm<=7*M*R
                if norm<=7*M*R:
                    if f!=g:
                        stats["independent_cut"]+=1
                    continue
                assert f!=g and accept(X,R,Q,l)==d
                key=(Q,l)
                if key not in seen:
                    seen[key]=r
                else:
                    assert seen[key]==tuple(-w for w in r)
                    seen[key]=None
                stats["signed"]+=1
                if not examples:
                    examples=dict(Q=Q,l=l,k=k,M=M,first=b0,Y=Y)
    assert all(q is None for q in seen.values())
    if restricted is not None:
        restricted.update((Q,l,-d) for (Q,l) in seen if in_box(Q))
    N=len(seen)
    assert N*2==stats["signed"]
    assert N<=1024*R**3*P(rank)
    result=dict(X=X,R=R,D=-d,rank=rank,stats=stats,pair_count=N,
                read=score(N,R),actual=max(3**rank-3,0))
    if examples:
        result["example"]=examples
    return result

def all_fields(X,R,restricted=None):
    stats=Counter()
    groups=Counter()
    miss=[]
    examples={}
    for d in range(X,2*X):
        if not I["ideals"]["fundamental"](d):
            continue
        row=census(X,R,d,restricted)
        stats.update(row["stats"])
        groups[row["rank"],row["read"]]+=1
        stats.update(fields=1,true=row["actual"],read=row["read"],roots=row["pair_count"])
        if row["actual"]!=row["read"]:
            miss.append(-d)
        label=(row["rank"],row["read"])
        examples.setdefault(label,row)
    return dict(X=X,R=R,totals=stats,
                groups=[[a,b,c] for (a,b),c in sorted(groups.items())],
                misses=miss,examples=list(examples.values()))

def in_box(Q):
    v,a,b,c=Q
    return v==4 and max(abs(a),abs(b))<=20 and abs(c)<=40


def direct_box(reference):
    """Search from integers alone without consulting ideals or rank labels."""
    found=set()
    counts=Counter()
    for a,b,c in product(range(-19,20,2),range(-19,20,2),range(-39,40,2)):
        Q=(4,a,b,c)
        M=abs(a*b*c-64)
        assert in_box(Q) and gcd(4,M)==1
        if M<2:
            continue
        counts["Q"]+=1
        counts["residues"]+=M
        for l in range(M):
            if (a*l*l*l-b)%M:
                continue
            counts["roots"]+=1
            d=accept(2048,2,Q,l)
            if d is not None:
                found.add((Q,l,-d))
    assert found==reference and found
    return dict(counts=counts,matched=len(found),first=sorted(found)[0])


def search():
    restricted=set()
    rows=[all_fields(X,2,restricted if X==2048 else None)
          for X in (2048,4096,8192,16384)]
    extra=[census(X,R,d) for X,R,d in [(2048,7,3299),(8192,3,11651),(65536,2,125848),
                                        (2**21,2,3321607),(2**21,2,3640387)]]
    totals=Counter()
    for row in rows:
        totals.update(row["totals"])
    return dict(windows=rows,extra=extra,totals=totals,box=direct_box(restricted))

def normal_counts():
    """Check local means and upper bounds in the two elementary sieves."""
    t=Counter()
    primes=[p for p in range(2,60) if all(p%a for a in range(2,isqrt(p)+1))]
    for p in primes:
        rows=[0]*p
        for y in range(1,p):
            rows[y**3%p]+=1
        number=weighted=0
        for a,b,v in product(range(1,p),repeat=3):
            c=v**3*pow(a*b,-1,p)%p
            assert c and (a*b*c-v**3)%p==0
            number+=1
            weighted+=rows[b*pow(a,-1,p)%p]
        assert number==weighted==(p-1)**3
        t.update(primes=1,models=number)
    for p in primes:
        e=1
        while (m:=p**e)<=120:
            sq=m*m
            # For odd p, the factor is 1+chi_p(a), including a=0 mod p.
            squares=Counter(x*x % p for x in range(p))
            assert sum(squares[a] for a in range(p))==p
            residues=Counter(w*w % sq for w in range(sq))
            for a in range(1,min(4*sq+1,5001)):
                if a%p==0 and a%(p*p)==0:
                    continue
                ways=residues[4*a**3%sq]
                if p==2:
                    assert ways<=8
                elif a%p:
                    assert ways==squares[a%p]
                elif e==1:
                    # The rational prime ramifies. This forces w=0 mod p^2.
                    assert sum(w%(p*p)==0 and (w*w-4*a**3)%sq==0 for w in range(sq))==1
                else:
                    assert ways==0
                t["local_norm_cases"]+=1
            e+=1
    for j in range(1,100):
        for z in (P(j),8*P(j)):
            assert score(2*z,2)==3**j-3
        assert score(1024*P(j),1)<=27*3**j
        t["thresholds"]+=3
    return t


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    print(json.dumps(dict(local=normal_counts(),search=search()),sort_keys=True,indent=2))
