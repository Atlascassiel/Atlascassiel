"""Exact checks for PrimeProjections.md. Run with assertions enabled."""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
import hashlib
import json
import runpy

other=Path(__file__).with_name("check-ternary-mark.py")
assert hashlib.sha256(other.read_bytes().replace(b"\r\n",b"\n")).hexdigest()=="9e07c6d57fb0e38f906ec0dcb22967e8ce88fa36cc07929dda83bc3963dd58f0"
src=runpy.run_path(str(other))
core,det,vp,cubic=[src[k] for k in ("full_test","determinant","vp","cubic")]


def data(q,n):
    v,a,b,c=q
    x,y,z=n
    m=det(q)
    g=b*c*x**3+a*c*y**3+a*b*z**3-3*v*v*x*y*z
    F=g*g-4*m*(c*(x*y)**3+b*(x*z)**3+a*(y*z)**3-3*v*(x*y*z)**2)
    A=(a*y*z-v*x*x,b*x*z-v*y*y,c*x*y-v*z*z)
    return m,A,F


def predicted(p,q,n):
    m,A,F=data(q,n)
    d=p**vp(p,m)
    if any(a%d or not a%(d*p) for a in A) or F%(d**4*p):
        return 0
    return 1-p*int(F%(d**4*p*p)==0)


def rays(p,e,min_t):
    # All scalar orbits of points modulo p^(e+1) with this lower bound on content.
    for t in range(min_t,e+1):
        d=p**(e+1-t)
        for j in range(3):
            spans=[range(0,d,p) if i<j else [1] if i==j else range(d) for i in range(3)]
            for s in product(*spans):
                yield tuple(p**t*h for h in s),d-d//p
    yield (0,0,0),1


def fibres(p,q,all_lifts=False):
    m=det(q)
    e=vp(p,m)
    d=p**e
    k=min(vp(p,h) for h in q if h)
    shift=d*p
    steps=list(product(range(0,p*shift,shift),repeat=3))
    counts=Counter()
    seen=0
    for n,mult in rays(p,e,k):
        seen+=mult
        _,A,F=data(q,n)
        ok=all(a%d==0 for a in A) and F%(d**4)==0
        if not ok and not all_lifts:
            counts["skipped_nonintegral"]+=1
            continue
        x,y,z=n
        vals=[core(q,(x+i,y+j,z+l),p) for i,j,l in steps]
        num=sum(vals)
        counts["evaluations"]+=len(steps)
        assert num in (0,p**3-p*p,p**3)
        assert p*int(vals[0])-num//(p*p)==predicted(p,q,n)
        if 0<num<p**3:
            assert ok and all(a%(d*p) for a in A) and F%(d**4*p)==0
            counts["varying_orbits"]+=1
            counts["varying_fibres"]+=mult
            for (i,j,l),bit in zip(steps,vals):
                assert p*int(bit)-num//(p*p)==predicted(p,q,(x+i,y+j,z+l))
        elif ok:
            assert not (all(a%(d*p) for a in A) and F%(d**4*p)==0)
            counts["constant_orbits"]+=1
        else:
            assert num==0
    assert seen==(shift//p**k)**3
    return counts


def local():
    tests=[]
    for p in (5,7):
        if p==5:
            # All tuples in this box with determinant a unit at 5.
            c=Counter()
            for q in product(range(p),repeat=4):
                if det(q)%p:
                    c.update(fibres(p,q,True))
                    c["tuples"]+=1
            tests.append(dict(p=p,e=0,counts=dict(c)))
        inputs=[(1,1,1,1+p),(0,1,1,p),(p,1,p,1),
                (1,1,1,1+p*p),(0,1,p,p),(1,1,1,1+p**3)]
        if p==5:
            inputs.extend([(0,5,5,5),(5,5,5,10)])
        for q in inputs:
            e=vp(p,det(q))
            counts=fibres(p,q,p==5 and e==1)
            tests.append(dict(p=p,q=q,e=e,counts=dict(counts)))
    return tests


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def digit_pair(p,q):
    # Average on all points at e=0, or each nonzero integral line point at e=1.
    # Compute the original forward transform on sample frequencies by orbit sums.
    m=det(q)
    e=vp(p,m)
    assert e<=1
    d=p**e
    L=d*p*p
    reps=[]
    hist=Counter()
    ntest=[(0,0,0)]
    orbits=[]
    for n,mult in rays(p,e+1,0):
        if mult==L-L//p and predicted(p,q,n) and len(ntest)<18:
            ntest.append(n)
        if core(q,n,p):
            assert mult==L-L//p
            reps.append(n)
            if len(ntest)<4 and n!=ntest[-1]:
                ntest.append(n)
        if mult==L-L//p:
            orbits.append(n)
    assert len(orbits)==(L//p)**2*(p*p+p+1)
    assert not core(q,(0,0,0),p)
    if e==0:
        hist[len(reps)*(L-L//p)]=1
    else:
        base=Counter(tuple(t%p for t in n) for n in reps)
        for n,mult in rays(p,0,0):
            if mult==1:
                continue
            _,A,F=data(q,n)
            if all(t%p==0 for t in A) and F%p**4==0:
                hist[base[n]*p**2]+=p-1
            else:
                assert base[n]==0
        assert sum(k*v for k,v in hist.items())==len(reps)*(L-L//p)
    for k in hist:
        assert 0<=p**6-k<=6*p**5 and k>0
    values=Counter()
    inverse=[0]*len(ntest)
    for w in orbits:
        C=cubic(q,w)
        V=0
        if prod(w)%p and C%(d*p)==0:
            V=L*(1-p*int(C%L==0))
        if values[V]<3:
            exact=sum(L*int(dot(n,w)%L==0)-L//p*int(dot(n,w)%(L//p)==0) for n in reps)
            assert exact==V
        values[V]+=1
        if V:
            for i,n in enumerate(ntest):
                z=dot(n,w)
                inverse[i]+=V*(L*int(z%L==0)-L//p*int(z%(L//p)==0))
    for n,num in zip(ntest,inverse):
        assert num*p==L**3*predicted(p,q,n)
    return dict(p=p,q=q,e=e,accepted_per_group=dict(hist),primitive_frequency_orbits=dict(values),
                forward_samples=sum(min(t,3) for t in values.values()),inverse_samples=len(ntest),nonzero_inverse=sum(z!=0 for z in inverse))


def projection_tests():
    return [digit_pair(p,q) for p in (5,7)
            for q in ((0,1,1,1),(1,1,1,2),(1,0,1,0),(1,1,1,1+p),(p,p,1,1))]


def signed():
    # A finite arithmetic test, without the real transform or the size cuts on Q.
    S=(5,7)
    subtotal=Counter()
    absolute=Counter()
    signs=Counter()
    examples={}
    total=original=0
    for q in [(1,1,1,2),(2,1,1,7),(1,1,2,3),(1,1,2,4),(2,1,1,3),(2,1,3,2)]:
        m=det(q)
        assert abs(m) in (1,2,5,7)
        N=29 if m==-2 else 14
        for n in product(range(-N,N+1),repeat=3):
            if not prod(n):
                continue
            _,A,F=data(q,n)
            if F>=0 or F%m**4 or any(t%m or t//m<=1 for t in A):
                continue
            D=F//m**4
            Y=tuple(t//m for t in A)
            if 4*max(Y)**2>9*(-D) or not all(core(q,n,p) for p in (2,3)):
                continue
            parts=[]
            denom=1
            for p in S:
                high=predicted(p,q,n)
                d=p**(vp(p,m)+1)
                low=sum(core(q,tuple(u+d*v for u,v in zip(n,h)),p)
                        for h in product(range(p),repeat=3))
                assert p**2*high+low==p**3*int(core(q,n,p))
                parts.append((low//p**2,high))
                denom*=p
            if not all(any(x) for x in parts):
                continue
            total+=1
            mass=int(all(core(q,n,p) for p in S))
            original+=mass
            blocks={}
            for bits in product((0,1),repeat=2):
                P=prod(p for p,bit in zip(S,bits) if bit)
                blocks[P]=prod(pair[bit] for pair,bit in zip(parts,bits))
                subtotal[P]+=blocks[P]
                absolute[P]+=abs(blocks[P])
            assert sum(blocks.values())==denom*mass
            k=sum(D%(p*p)==0 for p in S)
            assert sum(map(abs,blocks.values()))<=denom*2**k
            assert sum(P*abs(t) for P,t in blocks.items())<=denom*prod(
                p+1 if D%(p*p)==0 else 2 for p in S)
            if not k:
                assert min(blocks.values())>=0 and mass==1
            sign="negative" if min(blocks.values())<0 else "positive" if blocks[35] else "other"
            signs[sign]+=1
            if sign!="other" and sign not in examples:
                examples[sign]=dict(q=q,n=n,Y=Y,D=D,numerators=blocks)
    assert sum(subtotal.values())==35*original
    assert signs["negative"] and signs["positive"]
    return dict(points=total,unmodified_sum=original,denominator=35,numerators=dict(subtotal),
                absolute_numerators=dict(absolute),signs=dict(signs),examples=examples)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    last=local()
    pair=projection_tests()
    records=signed()
    summary=Counter()
    for row in last:
        summary.update(row["counts"])
    print(json.dumps(dict(fibres=last,totals=dict(summary),two_digits=pair,
                          forward=sum(r["forward_samples"] for r in pair),
                          inverse=sum(r["inverse_samples"] for r in pair),
                          nonzero_inverse=sum(r["nonzero_inverse"] for r in pair),
                          signed=records),indent=2))
