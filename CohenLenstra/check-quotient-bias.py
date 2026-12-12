"""Check the complete quotient classes in QuotientBias.md, with integer arithmetic."""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import hashlib
import json
import runpy

rule=Path(__file__).with_name("check-ternary-mark.py")
assert hashlib.sha256(rule.read_bytes().replace(b"\r\n",b"\n")).hexdigest()=="9e07c6d57fb0e38f906ec0dcb22967e8ce88fa36cc07929dda83bc3963dd58f0"
src=runpy.run_path(str(rule))
core,det,cubic=[src[k] for k in ("full_test","determinant","cubic")]


def dot(n,w):
    return n[0]*w[0]+n[1]*w[1]+n[2]*w[2]


def active3(q):
    v,a,b,c=q
    t=a*b*c
    return t*(1+2*t*t-3*v*t)%9 in (3,6)


def c12(j):
    # Sum over the units modulo 12, by inclusion and exclusion.
    return 12*(j%12==0)-6*(j%6==0)-4*(j%4==0)+2*(j%2==0)


def local(p):
    L=4 if p==2 else 3
    level=4 if p==2 else 9
    span=list(product(range(L),repeat=3))
    cosine=[1,0,-1,0] if p==2 else [2,-1,-1]
    denominator=p-1
    rows=[[cosine[dot(n,w)%L] for n in span] for w in span]
    count=Counter()
    qhist=Counter()
    for q in product(range(level),repeat=4):
        m=det(q)
        if m%p==0:
            continue
        v,a,b,c=q
        allowed=[int(core(q,n,p)) for n in span]
        assert not allowed[0]
        for n,bit in zip(span,allowed):
            other=tuple(-t-2*L for t in n)
            assert bit==core(q,other,p)
        dist=[0]*L
        sums=[0]*L
        inv=pow(m,-1,L)
        for w,row in zip(span,rows):
            total=sum(a0*b0 for a0,b0 in zip(row,allowed))
            assert total%denominator==0
            j=cubic(q,w)*inv%L
            dist[j]+=1
            sums[j]+=total//denominator
        if p==2:
            active=sum(h%2==0 for h in q[1:])==2
            assert sums==([-16,0,16,0] if active else [0]*4)
            r=sum(h%4==2 for h in q[1:])
            if active:
                assert dist==[32-8*r,12,8+8*r,12]
            tag=(sum(h%2==0 for h in q[1:]),r)
        else:
            active=active3(q)
            assert active==core(q,(a,b,c),3)
            assert sums==([18,-9,-9] if active else [0]*3)
            assert dist==([27,0,0] if a%3==b%3==c%3==0 else [9]*3)
            tag=(sum(h%3==0 for h in q[1:]),)
        count["primary_classes"]+=1
        count["active"]+=active
        count["frequency_transforms"]+=len(span)
        qhist[tag,tuple(sums),tuple(dist)]+=1
    table=[dict(pattern=tag,sums=s,counts=d,multiplicity=k) for (tag,s,d),k in sorted(qhist.items())]
    return dict(p=p,stats=dict(count),table=table)


def joint(two,three):
    joint_count=Counter()
    for a,b in product(two["table"],three["table"]):
        mult=a["multiplicity"]*b["multiplicity"]
        active=any(a["sums"]) and any(b["sums"])
        joint_count["coefficient_classes"]+=mult
        joint_count["active"]+=mult*active
        vals=[a["sums"][j%4]*b["sums"][j%3] for j in range(12)]
        assert sum(vals)==0
        for j,V in enumerate(vals):
            assert V==-72*c12(j)*active
            joint_count["quotient_classes"]+=mult
            joint_count["nonzero_sums"]+=mult*(V!=0)
    return dict(joint_count)


def direct():
    q=(1,1,2,6)
    m=det(q)
    assert m==11
    span=list(product(range(12),repeat=3))
    pts=[n for n in span if core(q,n,2) and core(q,n,3)]
    vals=[]
    sums=[0]*12
    dist=[0]*12
    for w in span:
        # Unit scaling permutes accepted points. Average Ramanujan sums
        # over the four units to recover the raw modulus-12 transform.
        z=sum(c12(dot(n,w)) for n in pts)
        assert z%4==0
        V=z//4
        j=cubic(q,w)*pow(m,-1,12)%12
        dist[j]+=1
        sums[j]+=V
    assert sums==[-72*c12(j) for j in range(12)]
    assert dist==[9*t for t in [16,12,24,12]*3]
    for w in [(-1,-5,-1),(3,-1,-5),(2,1,3)]:
        assert dot(w,(1,7,8))%11==0
        j,rem=divmod(cubic(q,w),m)
        assert not rem and j%12==2
        V=sum(c12(dot(n,w)) for n in pts)//4
        vals.append(dict(w=w,j=j,V=V))
    assert [v["V"] for v in vals]==[12,-12,0]
    return dict(q=q,m=m,points=len(pts),classes=dist,sums=sums,examples=vals)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    two,three=local(2),local(3)
    print(json.dumps(dict(two=two,three=three,joint=joint(two,three),direct=direct()),indent=2))
