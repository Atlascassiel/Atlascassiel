"""Exact polynomial and local arithmetic checks for CubeLifts.md."""
from collections import Counter
from itertools import product
import json


class Poly(dict):
    def __add__(self,q):
        d=Poly(self)
        for k,a in q.items():
            d[k]=d.get(k,0)+a
            if not d[k]:
                del d[k]
        return d

    def __sub__(self,q):
        return self+(-1)*q

    def __mul__(self,q):
        if isinstance(q,int):
            return Poly({k:a*q for k,a in self.items() if a*q})
        d=Counter()
        for k,a in self.items():
            for j,b in q.items():
                d[tuple(u+v for u,v in zip(k,j))]+=a*b
        return Poly({k:a for k,a in d.items() if a})

    __rmul__=__mul__

    def __pow__(self,n):
        assert n>=1
        return self if n==1 else self*self**(n-1)

    def diff6(self,j):
        d=Poly()
        for k,a in self.items():
            if k[j]:
                assert (k[j]*a)%6==0
                d[k[:j]+(k[j]-1,)+k[j+1:]]=k[j]*a//6
        return d

    def quotient(self,q):
        k=max(q)
        assert q[k]==1
        r=self
        out=Poly()
        while r:
            i=max(r)
            j=tuple(a-b for a,b in zip(i,k))
            assert min(j)>=0,(j,r[i])
            mon=Poly({j:r[i]})
            out=out+mon
            r=r-mon*q
        assert self==out*q
        return out


def symbols():
    x,y,z,a,b,c,v=[Poly({tuple(int(i==j) for j in range(7)):1}) for i in range(7)]
    m=a*b*c-v**3
    S=b*c*x**3+a*c*y**3+a*b*z**3
    T=c*x**3*y**3+b*x**3*z**3+a*y**3*z**3
    N=x*y*z
    F=(S-3*v**2*N)**2-4*m*(T-3*v*N**2)
    h,i,j=[F.diff6(d) for d in range(3)]
    C=a*h**3+b*i**3+c*j**3-3*v*h*i*j
    U,V,W=a*h**2-v*i*j,b*i**2-v*h*j,c*j**2-v*h*i
    polys=[C,y*U-x*V,z*U-x*W,z*V-y*W]
    qs=[P.quotient(F) for P in polys]
    assert x*h+y*i+z*j==F
    assert qs[1]==m*(b*x**3-a*y**3)*(c*x*y-v*z**2)
    return F,polys,qs


from pathlib import Path
import hashlib
import runpy
from random import Random

src=Path(__file__).with_name("check-ternary-mark.py")
if hashlib.sha256(src.read_bytes().replace(b"\r\n",b"\n")).hexdigest()!="9e07c6d57fb0e38f906ec0dcb22967e8ce88fa36cc07929dda83bc3963dd58f0":
    raise ValueError("Expected the local checker from 53a3276.")
old=runpy.run_path(str(src))
det,core,vp,cubic,dot=[old[n] for n in ("determinant","full_test","vp","cubic","dot")]


def grad(q,s):
    v,a,b,c=q
    x,y,z=s
    g=b*c*x**3+a*c*y**3+a*b*z**3-3*v*v*x*y*z
    m=det(q)
    return tuple(g*(b*c*x*x-v*v*y*z)-2*m*(x*x*(c*y**3+b*z**3)-2*v*x*y*y*z*z)
                 for a,b,c,x,y,z in ((a,b,c,x,y,z),(b,c,a,y,z,x),(c,a,b,z,x,y)))


def base_group(p,q,s,all_lifts,stats,examples):
    v,a,b,c=q
    e=vp(p,det(q))
    step=p**(e-1 if p==3 else e)
    coords=list(product(range(p),repeat=3))
    def lift(h):
        return tuple(p*(x+step*y) for x,y in zip(s,h))
    if not all_lifts and not core(q,lift((0,0,0)),p):
        return
    good=[h for h in coords if core(q,lift(h),p)]
    stats["groups"]+=1
    stats["lift_checks"]+=p**3
    if not good:
        return
    stats["nonempty"]+=1
    n=lift(good[0])
    assert core(q,n,p,True)
    if all(u%p==0 for u in q):
        assert e==3
        kind="scaled"
        L=grad(tuple(u//p for u in q),s)
    else:
        kind="unit" if v%p else "shared"
        x,y,z=n
        m=det(q)
        d=p**e
        vals=(b*c*x*x-v*v*y*z,a*c*y*y-v*v*x*z,a*b*z*z-v*v*x*y)
        assert all(g%d==0 for g in vals)
        L=tuple(g//d*pow(m//d,-1,p)%p for g in vals)
        if e==3 and (kind=="shared" or p%3==2 or not any(t%p for t in s)):
            assert not any(L)
        if e>3:
            assert kind=="unit" and all(i%p for i in s)
        if kind=="unit" and all(i%p for i in s):
            assert p%3!=2
            H=tuple((qi*n[j]*n[k]-v*n[i]**2)//d*pow((m//d)*(n[i]//p)**2,-1,p*p)%(p*p)
                 for i,j,k,qi in [(0,1,2,a),(1,0,2,b),(2,0,1,c)])
            assert sum(H)%(p*p)==0 and (H[0]*H[1]+H[1]*H[2]+H[2]*H[0])%p==0
            stats["moment_checks"]+=1
    hit={dot(h,L)%p for h in good}
    assert [h for h in coords if dot(h,L)%p in hit]==good,(p,q,s,good,L)
    stats[kind]+=1
    if len(good)!=len(coords):
        stats["partial_"+kind]+=1
        examples.setdefault((p,kind),dict(p=p,q=q,s=s,accepted=len(good),
                                form=[x%p for x in L],digits=sorted(hit)))
    if not any(x%p for x in L):
        stats["zero_form"]+=1
        if e==3:
            return
    # Exhaust normalized directions at 3. At larger primes test selected lifts.
    pivot=next((i for i,x in enumerate(s) if x%p),None)
    assert pivot is not None
    i,j,k=pivot,(pivot+1)%3,(pivot+2)%3
    order=p**e
    mod=order//3 if p==3 else order
    factors=[1] if e==3 else [0,1]
    if e==3 and p==3:
        offsets=range(order//p)
    else:
        offsets=[0,1,p-1,p,order//p-1]
    for factor in factors:
        for r,t in product(offsets,repeat=2):
            w=[0,0,0]
            w[j]=(factor*L[j]+p*r)%order
            w[k]=(factor*L[k]+p*t)%order
            w[i]=(-dot(w,n)//p*pow(n[i]//p,-1,mod))%mod
            if (w[i]-factor*L[i])%p:
                continue
            for off in range(order//mod):
                wi=w[:]
                wi[i]+=mod*off
                assert dot(n,wi)%(p*mod)==0 and cubic(q,wi)%order==0,(p,q,s,wi,n,L)
                stats["compatible_frequencies"]+=1

def test_groups():
    examples={}
    reports={}
    for p in (3,5,7):
        stats=Counter()
        d=p**3
        inputs=[(1,1,1,1+d),(1,1,1,1+2*d),(p,1,1,2*d),(p,p,p*p*2,1),
                (p,p,p,2*p),(p,p,2*p,4*p),(p,p,p,p*p),(p*p,p,p,p)]
        for u in range(1,p):
            y=1 if p==3 else 2
            inputs.append((1,1+p,1+p*y,1+p*(-1-y+p*p*u)))
        if p==3:
            inputs.extend([(1,1,b,(1+d*h)*pow(b,-1,81)%81) for b in (2,4,5,7,8) for h in (1,2)])
        rng=Random(1717+p)
        for q in inputs:
            if not det(q) or vp(p,det(q))!=3:
                continue
            stats["tuples"]+=1
            if p==3:
                seeds=product(range(9),repeat=3)
            else:
                seeds=[(1,1,1),(1,0,1),(0,1,1),(1,0,0),(0,0,0)]
                seeds.extend(tuple(rng.randrange(p**3) for _ in range(3)) for _ in range(900))
                seeds.extend((1,1+p*i,1+p*j) for i,j in product(range(p),repeat=2))
            for s in seeds:
                base_group(p,q,s,p==3,stats,examples)
        reports[str(p)]=dict(stats)
    stats=Counter()
    for p in (3,7,13):
        b={3:1,7:2,13:3}[p]
        for e in range(4,9):
            d=p**(e-2)
            for j in range(1,p):
                q=(1,1+d,1+b*d,1+d*(-1-b+p*p*j))
                assert vp(p,det(q))==e
                base_group(p,q,(1,1,1),True,stats,examples)
    reports["higher"]=dict(stats)
    reports["examples"]=[examples[k] for k in sorted(examples)]
    return reports

def scaled_inputs(p,E):
    m=p**E
    # A lift through the factor of multiplicity three at t=0.
    yield (1,1,1,1+m),(1,1,1+p*m)
    # A lift through a simple factor of the discriminant.
    if p!=3:
        t=next(x for x in range(p**4) if (x*(1+m*x)**2-4*(1-2*x-m*x*x))%(p**4) in range(p**3,p**4,p**3))
        yield (1,1,1,1+m),(1,1,1+m*t)
    if p==3 and E>=2:
        y=next(1+j*(m//3) for j in range(81)
               if ((((1+j*(m//3))**3-1)//m)**2-2*((1+j*(m//3))**3+1)+m*m)%81 in (27,54))
        yield (0,m,1,1),(m,y,1)


def scaled_tests():
    stats=Counter()
    examples={}
    for p in (3,5,7):
        for E in range(1,7):
            for q0,s in scaled_inputs(p,E):
                m=det(q0)
                assert m==p**E
                n=tuple(p*x for x in s)
                q=tuple(p*x for x in q0)
                assert core(q,n,p,True),(p,q,n)
                v,a,b,c=q0
                g=grad(q0,s)
                assert all(h%m**3==0 for h in g)
                L=tuple(h//m**3 for h in g)
                h,i,j=L
                U=(a*h*h-v*i*j,b*i*i-v*h*j,c*j*j-v*h*i)
                mod=m*p*p
                assert dot(L,s)%mod==0 and cubic(q0,L)%mod==0
                assert all((x*u-y*t)%mod==0 for x,t in zip(s,U) for y,u in zip(s,U))
                stats["tuples"]+=1
                step=m*(p**(2 if p==3 else 3))
                coords=list(product(range(p),repeat=3))
                good=[r for r in coords if core(q,tuple(p*(x+step*z) for x,z in zip(s,r)),p)]
                stats["lift_checks"]+=len(coords)
                hits={dot(r,L)%p for r in good}
                assert [r for r in coords if dot(r,L)%p in hits]==good
                if len(good)<p**3:
                    stats["partial"]+=1
                    examples.setdefault(str(p),dict(q=q,s=s,form=[x%p for x in L],hits=sorted(hits)))
                u=next(i for i,x in enumerate(s) if x%p)
                d=p**(E+3)
                div=d//3 if p==3 else d
                for i,j,k in product((0,1,p-1),repeat=3):
                    w=[(i*x+p*y)%d for x,y in zip(L,(j,k,j+k))]
                    w[u]=(w[u]-dot(w,s)*pow(s[u],-1,div))%div
                    assert all((x-i*t)%p==0 for x,t in zip(w,L))
                    assert dot(w,s)%div==0 and cubic(q,w)%d==0,(p,q,w,s)
                    stats["compatible_frequencies"]+=1
    return dict(counts=dict(stats),examples=examples)

def excluded():
    # Set s=(1,1,1) and a=1+f*i,b=1+f*j,c=1+f*k, f=p^(e-2).
    # Choose k modulo p^2, then a higher digit giving determinant valuation e.
    counts={}
    for p in (5,11,17):
        assert len({x**3%p for x in range(p)})==p
        for e in (3,4,5,8):
            f=p**(e-2)
            d=p*p
            stats=Counter()
            for i,j in product(range(d),repeat=2):
                a,b=1+f*i,1+f*j
                k=(-(i+j+f*i*j)*pow(a*b,-1,d))%d
                c=1+f*k
                if (a*b*c-1)%(p**(e+1))==0:
                    c+=p**e
                q=(1,a,b,c)
                m=det(q)
                assert vp(p,m)==e
                assert not core(q,(p,p,p),p)
                stats["tuples"]+=1
                g=p**3*(a*b+a*c+b*c-3)
                u=g-2*p**3*m
                if u%(p**(2*e))==0:
                    assert u%(p**(2*e+1))==0 and i%p==j%p==k%p==0
                    stats["integral_trace"]+=1
            counts[f"{p}^{e}"]=dict(stats)
    return counts


def run():
    F,polys,qs=symbols()
    sizes=[len(F),[len(t) for t in polys],[len(t) for t in qs]]
    assert sizes==[14,[158,52,52,52],[49,8,8,8]]
    scans=test_groups()
    totals=Counter()
    for k in ("3","5","7","higher"):
        totals.update(scans[k])
    other=excluded()
    report=dict(polynomial_sizes=sizes,scaled=scaled_tests(),groups=scans,totals=dict(totals),exclusion=other,
                excluded_count=sum(x["tuples"] for x in other.values()))
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__=="__main__":
    run()
