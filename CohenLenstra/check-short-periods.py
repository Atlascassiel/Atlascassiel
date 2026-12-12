"""Checks for ShortPeriods.md with integer arithmetic and the original indicator."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd,prod
from pathlib import Path
from random import Random
import hashlib
import json
import runpy

prior=Path(__file__).with_name("check-prime-projections.py")
assert hashlib.sha256(prior.read_bytes().replace(b"\r\n",b"\n")).hexdigest()=="8b788da722ef84beca260c14c4ae7c6d7865f13849dde916f3687f789bafc994"
src=runpy.run_path(str(prior))
core,det,vp,cubic,data,dot,rays=[src[k] for k in ("core","det","vp","cubic","data","dot","rays")]


@lru_cache(maxsize=None)
def lines(q,p):
    v,a,b,c=q
    assert det(q)%p==0 and v%p
    return [(1,s,v*pow(a*s,-1,p)%p) for s in range(1,p) if (a*s**3-b)%p==0]


def relaxed(q,n,p):
    if det(q)%p:
        return 1
    x,y,z=n
    return sum((x*s-y)%p==(x*t-z)%p==0 for _,s,t in lines(q,p))


def local(p,q):
    m=det(q)
    e=vp(p,m)
    L=p**(e+2)
    assert e==0 or (e==1 and q[0]%p)
    hist=Counter()
    spectrum=[]
    totals=Counter()
    for n,mult in rays(p,e+1,0):
        U=relaxed(q,n,p)
        P=int(core(q,n,p))
        C=U-P
        hist[C]+=mult
        assert C>=0
        if U:
            _,A,F=data(q,n)
            assert all(t%(p**e)==0 for t in A) and F%p**(4*e)==0
            assert bool(C)==(F%p**(4*e+2)==0)
            spectrum.append((n,mult,U,P))
    assert sum(hist.values())==L**3
    for n,mult,U,P in spectrum:
        totals["relaxed"]+=mult*U
        totals["original"]+=mult*P
    rng=Random(1000*p+q[-1])
    freqs={(0,0,0),(1,1,2)}
    for h in (1,p,p*p):
        freqs.update(tuple(h*rng.randrange(L//h) for _ in range(3)) for _ in range(12))
    support=0
    for w in sorted(freqs):
        Uhat=Phat=0
        for n,mult,U,P in spectrum:
            z=dot(n,w)
            # Sum all scalar units modulo L, then divide out the stabilizer.
            c=(L*int(z%L==0)-(L//p)*int(z%(L//p)==0))*mult
            assert c%(L-L//p)==0
            phase=c//(L-L//p)
            Uhat+=phase*U
            Phat+=phase*P
        exact=0
        if all(t%(p*p)==0 for t in w):
            exact=L**3 if not e else L**3//(p*p)*sum(dot(w,l)%L==0 for l in lines(q,p))
        assert Uhat==exact
        if Uhat!=Phat:
            assert cubic(q,w)%(p**(e+1))==0
            support+=1
        if any(t%p for t in w):
            assert Uhat==0
    return dict(p=p,q=q,e=e,points=L**3,correction_histogram=dict(hist),mass=dict(totals),
                frequencies=len(freqs),nonzero_corrections=support)


def samples():
    return [local(p,q) for p in (5,7) for q in
            [(1,1,1,2),(1,0,1,0),(1,1,1,p+1),(1,1,2,(p+1)//2)]]


def primes(H):
    return [i for i in range(2,H+1) if all(i%k for k in range(2,i))]


def blocks(q,n,H):
    m=abs(det(q))
    factors={p:vp(p,m) for p in primes(H)}
    # This test takes determinants smooth up to H, so no outside factors.
    assert prod(p**e for p,e in factors.items())==m
    b=prod(p**e for p,e in factors.items() if p<=3 or e>=2 or q[0]%p==0)
    assert b<=H
    S=[p for p in factors if p>=5 and b%p]
    P={p:int(core(q,n,p)) for p in S}
    U={p:relaxed(q,n,p) for p in S}
    C={p:U[p]-P[p] for p in S}
    old=12*m*prod(p*p for p in factors if p>=5)
    original=prod(P.values())
    total=short=cost=0
    periods={}
    for bits in product((0,1),repeat=len(S)):
        d=prod(p for p,i in zip(S,bits) if i)
        g=gcd(d,m//b)
        r=m//(b*g)
        a=prod(p for p in factors if p>=5 and b%p==0)
        K=12*(a*d)**2*b*g
        direct=prod(p**(e+2-int(p==3)) for p,e in factors.items() if p<=3 or (b*d)%p==0)
        assert K==direct and gcd(K,r)==1 and old%(K*r)==0
        period=K*r
        mass=prod(C[p] if i else U[p] for p,i in zip(S,bits))
        assert mass>=0
        term=(-1)**sum(bits)*mass
        total+=term
        if d<=H:
            assert period<=12*H**4*m
            short+=term
        else:
            cost+=mass
        periods[d]=period
    assert total==original
    assert abs(original-short)<=cost
    assert H*cost<=prod(U[p]+p*C[p] for p in S)
    return original,short,cost,periods


def joint():
    stats=Counter()
    rng=Random(20261212)
    peak=0
    for H,q in [(7,(1,1,1,8)),(11,(1,1,1,56)),(13,(1,1,1,211)),
                (17,(5,5,1,26)),(29,(1,1,1,176)),(31,(1,1,1,716))]:
        for i in range(420):
            scale=(1,5,7,35,0,11)[i%6]
            n=tuple(scale*rng.randrange(-800,801) for _ in range(3))
            original,short,cost,periods=blocks(q,n,H)
            stats["cases"]+=1
            stats["expanded_terms"]+=len(periods)
            stats["nonzero_tails"]+=cost>0
            stats["changed_after_truncation"]+=original!=short
            peak=max(peak,cost)
    assert stats["changed_after_truncation"]>0
    q=(1,1,1,8)
    n=(35,70,-35)
    orig,cut,cost,periods=blocks(q,n,7)
    return dict(stats=dict(stats),largest_omitted_absolute_mass=peak,
                example=dict(q=q,n=n,H=7,unsplit=orig,truncated=cut,absolute_tail=cost,periods=periods))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    rows=samples()
    print(json.dumps(dict(local=rows,points=sum(r["points"] for r in rows),
                          frequencies=sum(r["frequencies"] for r in rows),joint=joint()),indent=2))
