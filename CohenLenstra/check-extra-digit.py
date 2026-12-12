"""Checks for ExtraDigit.md. Python standard library only."""
from collections import Counter
from itertools import product
import json
import math

from pathlib import Path
import hashlib
import runpy
from random import Random

src=Path(__file__).with_name("check-ternary-mark.py")
if hashlib.sha256(src.read_bytes().replace(b"\r\n",b"\n")).hexdigest()!="9e07c6d57fb0e38f906ec0dcb22967e8ce88fa36cc07929dda83bc3963dd58f0":
    raise ValueError("Expected the local checker from 53a3276.")
old=runpy.run_path(str(src))
det,core,vp,cubic=[old[n] for n in ("determinant","full_test","vp","cubic")]


def orbit_points(p,q,t):
    e=vp(p,det(q))
    d=p**(e+(1 if p==3 else 2)-t)
    # One primitive representative per unit orbit.
    step=p**t
    for j in range(3):
        order=[range(0,d,p) if i<j else [1] if i==j else range(d) for i in range(3)]
        for s in product(*order):
            if core(q,tuple(x*step for x in s),p):
                yield s


def directions(p):
    for i in range(3):
        for tail in product(range(p),repeat=2-i):
            yield i,(0,)*i+(1,)+tail


def primitive(p,q):
    # Group primitive points using only scalar invariance. Count the lifts
    # of each accepted point modulo p^2, including the exact dot products.
    assert det(q)%p
    pairs=[(s,tuple(i%p for i in s)) for s in orbit_points(p,q,0)]
    counts=Counter()
    examples={}
    size=p*p-p
    for pivot,r in directions(p):
        hist={}
        for s,d in pairs:
            a=s[0]*r[0]+s[1]*r[1]+s[2]*r[2]
            if a%p:
                continue
            if d not in hist:
                hist[d]=[0]*p
            hist[d][a//p%p]+=1
        total=sum(sum(row) for row in hist.values())
        for aa,bb in product(range(p),repeat=2):
            u=[aa,bb]
            u.insert(pivot,0)
            w=tuple(x+p*y for x,y in zip(r,u))
            exact=sum(row[-(u[0]*d[0]+u[1]*d[1]+u[2]*d[2])%p] for d,row in hist.items())
            value=p*p*exact-p*total
            C=cubic(q,w)
            expected=0 if C%p or math.prod(w)%p==0 else p*p*(1-p*int(C%(p*p)==0))
            assert value==expected,(p,q,w,C,expected,value)
            counts[value]+=size
            if value and value not in examples:
                examples[value]=dict(w=w,cubic=C)
    assert sum(counts.values())==p**6-p**3
    return dict(q=q,accepted=len(pairs)*size,counts=dict(counts),examples=examples)


def unit_table():
    result=[]
    for p in (5,7,11,13):
        if p==5:
            cases=list(product(range(p),repeat=4))
        else:
            cases=[(1,0,0,0),(0,1,1,1),(1,1,1,2),(1,1,2,3),(1,0,1,2),
                   (1,1,0,0),(1,p,1,2),(2,3,4,6),(4,3,p*p,p),(1,p,p,p)]
        rows=[primitive(p,q) for q in cases if det(q)%p]
        for h in rows:
            alive=sum(f for value,f in h["counts"].items() if value)
            assert alive%(p**2*(p-1))==0
        counts=Counter()
        for h in rows:
            counts.update(h["counts"])
        assert len(counts)==3
        example=next(h for h in rows if len(h["counts"])==3)
        result.append(dict(p=p,tuples=len(rows),frequencies=sum(counts.values()),
                           counts=dict(counts),example=example))
    return result


def ray_values(pts,p,d,m,r):
    # Primitive directions mod m. Their first unit coordinate r is scaled to 1.
    other=[i for i in range(3) if i!=r]
    a,b=other
    na=m//(p if a<r else 1)
    nb=m//(p if b<r else 1)
    da=m//na
    db=m//nb
    if m==p:
        for i,j in product(range(0,m,da),range(0,m,db)):
            w=[1,1,1]
            w[a],w[b]=i,j
            val=d*sum((s[r]+i*s[a]+j*s[b])%m==0 for s in pts)-len(pts)*(d//p)
            yield w,val
        return
    step=m//p
    table=[0]*(na*nb)
    # Sum over the scalar unit orbit of each point using a Ramanujan sum.
    # Only directions with w.s divisible by m/p contribute.
    sub=d//p
    for s in pts:
        if s[a]%p:
            inv=pow(s[a],-1,m)
            for j in range(0,m,db):
                i=-(s[r]+j*s[b])*inv%m
                if i%da:
                    continue
                base=j//db
                table[(i//da)*nb+base]+=d
                for t in range(i%step,m,step):
                    table[(t//da)*nb+base]-=sub
        elif s[b]%p:
            inv=pow(s[b],-1,m)
            for i in range(0,m,da):
                j=-(s[r]+i*s[a])*inv%m
                if j%db:
                    continue
                base=(i//da)*nb
                table[base+j//db]+=d
                for t in range(j%step,m,step):
                    table[base+t//db]-=sub
        else:
            assert s[r]%p
    for i,j in product(range(na),range(nb)):
        w=[1,1,1]
        w[a],w[b]=i*da,j*db
        yield w,table[i*nb+j]


def exact(p,q,t):
    e=vp(p,det(q))
    d=p**(e+2-t)
    pts=list(orbit_points(p,q,t))
    count=Counter()
    step=d//p
    rng=Random(910945)
    direct=0
    for a in range(e+2-t+1):
        m=d//p**a
        if m==1:
            count[len(pts)*(d-step)]+=1
            break
        for r in range(3):
            stride=max(1,(m*m//p**r)//27)
            sampling=rng.randrange(stride)
            for ix,(w0,value) in enumerate(ray_values(pts,p,d,m,r)):
                if ix%stride==sampling:
                    i,j,k=(u*p**a for u in w0)
                    raw=sum(d*int(v==0)-step*int(v%step==0) for v in
                            ((i*x+j*y+k*z)%d for x,y,z in pts))
                    assert value==raw
                    direct+=1
                count[value]+=m-m//p
                if not a:
                    val=cubic(q,w0)
                    v1=q[0]
                    vals=[q[jj+1]*w0[jj]**2-v1*w0[(jj+1)%3]*w0[(jj+2)%3] for jj in range(3)]
                    ok=(val%(p**(e+1))==0 and math.prod(w0)%p and all(ww%p**t==0 for ww in vals) and any(ww%p**(t+1)!=0 for ww in vals))
                    want=p**(e+2)*(1-p*int(val%(p**(e+2))==0)) if ok else 0
                    assert want==value,(p,q,t,w0,vals,val,want,value)
                if value:
                    w=tuple(u*p**a for u in w0)
                    i,j,k=w
                    # Check all lifts of the frequency by the period.
                    v,a0,b0,c0=q
                    assert cubic(q,w)%(p**(e+1))==0,(q,t,w,value)
                    for u0,u1,u2,q0 in [(i,j,k,a0),(j,i,k,b0),(k,i,j,c0)]:
                        assert (3*d*(q0*u0**2-v*u1*u2))%(p**(e+1))==0
                        assert (3*d*d*q0*u0)%(p**(e+1))==0
                        assert (3*d*d*v*u0)%(p**(e+1))==0
                        assert (d**3*q0)%(p**(e+1))==0
                    assert (3*d**3*v)%(p**(e+1))==0
    assert sum(count.values())==d**3
    assert sum(v*f for v,f in count.items())==0
    assert sum(v*v*f for v,f in count.items())==d**3*(d-step)*len(pts)
    return dict(count),direct,len(pts)


def positive():
    result=[]
    for p in (5,7):
        cases=[((1,1,1,1+p),0),((0,1,1,p),0),((p,p,1,2),0),((p,1,1,p),0),
                    ((0,1,p,p),1),((1,1,1,1+p*p),1),((p,p,1,p),1),((p,1,p,p),1),
                    ((1,1,1,1+p**3),2)]
        if p==5:
            cases.extend([((0,5,5,5),1),((5,5,5,10),1),((1,1,1,26),0)])
        for q,t in cases:
            e=vp(p,det(q))
            count,direct,points=exact(p,q,t)
            result.append(dict(p=p,q=q,t=t,e=e,values=count,direct=direct,point_orbits=points))
    return result

def chart_trials():
    rng=Random(1642)
    counts=Counter()
    powers={}
    for p in (5,7,11,13):
        powers[p]=0
        for t in (0,1,2,3,5,8):
            for v,d in ((0,1),(1,0),(1,1),(1,2),(p**(2*t+3),1)):
                q=(v,v+d*p**t,v+p**t,v-(1+d)*p**t)
                m=det(q)
                assert m and not cubic(q,(1,1,1))
                e=vp(p,m)
                assert e>=2*t
                powers[p]=max(powers[p],e)
                counts["charts"]+=1
                precision=e+2*t+10
                M=p**precision
                N=e+1-t
                D=e-2*t+1
                a,b,c=q[1:]
                def point(u):
                    x=1+p**(t+1)*u
                    y=1
                    for i in range(t+1,precision+t):
                        rem=cubic(q,(x,y,1))
                        assert rem%p**(i+t)==0
                        B=b*y*y-v*x
                        assert vp(p,B)==t
                        y+=p**i*(-(rem//p**(i+t))*pow(3*B//p**t,-1,p)%p)
                    assert cubic(q,(x,y,1))%p**(precision+2*t)==0
                    l=(-(a*x*x-v*y)//p**t)*pow((b*y*y-v*x)//p**t,-1,M)%M
                    return x,y,l,(x*l-y)%M
                for _ in range(30):
                    u=rng.randrange(M)
                    level=rng.randrange(t+2)
                    z=u+rng.randrange(1,p)*p**level
                    x,y,l,n=point(u)
                    x1,y1,l1,n1=point(z)
                    assert vp(p,l1-l)==D+level
                    assert (n1-n-x*(l1-l))%p**(N+1)==0
                    counts["slope_pairs"]+=1
                    for j in range(1,t+1):
                        assert vp(p,n1-n-(x+p**j)*(l1-l))==D+j+level
                        counts["off_center"]+=1
                    for j in [N,N+1]:
                        assert vp(p,cubic(q,(x,y+p**j,1)))==j+t
                        counts["centered"]+=1
    return dict(counts=dict(counts),max_e=powers)


def character_trials():
    rng=Random(530)
    stats=Counter()
    for p in (5,7,11,13):
        for t in (0,1,3,5):
            for v in (1,p,p**4):
                for inc in (0,1):
                    a,b=v+p**t,v+(1+inc)*p**t
                    c=3*v-a-b
                    q=(v,a,b,c)
                    s=det(q)
                    e=vp(p,s)
                    M=a*b
                    f=vp(p,M)
                    for _ in range(8):
                        w=tuple(1+p**(e+1)*rng.randrange(p**3) for _ in range(3))
                        u=1+p**(f+1)*rng.randrange(p**3)
                        row=[]
                        for j in range(p):
                            r=u+j*p**(f+1)
                            # Work over p-adic integers modulo p^(e+2).
                            T=p**(e+2)
                            ct=(((s*r+v**3)//p**f)*pow(M//p**f,-1,T))%T
                            assert (ct*M-s*r-v**3)%T==0
                            val=cubic((v,a,b,ct),w)%T
                            assert val%p**(e+1)==0
                            row.append(1-p*int(val==0))
                        assert sum(row)==0 and row.count(1-p)==1
                        stats["cosets"]+=1
                        stats["values"]+=p
                        stats["shared"]+=int(f>0 and e>0)
    return dict(stats)


if __name__=="__main__":
    unit=unit_table()
    high=positive()
    total=dict(primitive_unit=sum(t["frequencies"] for t in unit),
               higher=sum(sum(t["values"].values()) for t in high),
               direct=sum(t["direct"] for t in high))
    print(json.dumps(dict(unit=unit,higher=high,totals=total,chart=chart_trials(),
                          characters=character_trials()),sort_keys=True,indent=2))
