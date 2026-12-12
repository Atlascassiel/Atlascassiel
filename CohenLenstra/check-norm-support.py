"""Integer checks for NormSupport.md. No nonstandard packages."""
from collections import Counter
from itertools import product
import json
import math
from fractions import Fraction

from pathlib import Path
import hashlib
import runpy
from random import Random

src=Path(__file__).with_name("check-ternary-mark.py")
if hashlib.sha256(src.read_bytes().replace(b"\r\n",b"\n")).hexdigest()!="9e07c6d57fb0e38f906ec0dcb22967e8ce88fa36cc07929dda83bc3963dd58f0":
    raise ValueError("Expected the local checker from 53a3276.")
old=runpy.run_path(str(src))
det,core,vp,cubic,dot=[old[n] for n in ("determinant","full_test","vp","cubic","dot")]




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


def exact(p,q,t):
    e=vp(p,det(q))
    d=p**(e+(1 if p==3 else 2)-t)
    pts=list(orbit_points(p,q,t))
    if not pts:
        return {0:d**3}
    count=Counter()
    step=d//p
    # Iterate one normalized direction for each scalar orbit of w.
    for a in range(e+(1 if p==3 else 2)-t+1):
        m=d//p**a
        if m==1:
            count[len(pts)*(d-step)]+=1
            break
        for r in range(3):
            ranges=[range(0,m,p) if i<r else [1] if i==r else range(m) for i in range(3)]
            for w in product(*ranges):
                w=tuple(u*p**a for u in w)
                i,j,k=w
                value=sum(d*int(v==0)-step*int(v%step==0) for v in
                          ((i*x+j*y+k*z)%d for x,y,z in pts))
                count[value]+=m-m//p
                if value:
                    # Check all lifts of the frequency by the period.
                    v,a0,b0,c0=q
                    assert cubic(q,w)%p**e==0,(q,t,w,value)
                    for u0,u1,u2,q0 in [(i,j,k,a0),(j,i,k,b0),(k,i,j,c0)]:
                        assert (3*d*(q0*u0**2-v*u1*u2))%p**e==0
                        assert (3*d*d*q0*u0)%p**e==0
                        assert (3*d*d*v*u0)%p**e==0
                        assert (d**3*q0)%p**e==0
                    assert (3*d**3*v)%p**e==0
    assert sum(count.values())==d**3
    assert sum(v*f for v,f in count.items())==0
    assert sum(v*v*f for v,f in count.items())==d**3*(d-step)*len(pts)
    return dict(count)

def witness():
    # No scalar orbit reduction here. Solve y*z=x*x modulo 243, then use every lift.
    q=(1,1,1,487)
    w=(1,1,10)
    m=det(q)
    d=729
    assert m==486 and cubic(q,w)==486972 and cubic(q,w)%243==0
    v,a,b,c=q
    rows=[q[i+1]*w[i]**2-v*w[(i+1)%3]*w[(i+2)%3] for i in range(3)]
    assert [i%27 for i in rows]==[18]*3
    h=[[0]*d for _ in range(4)]
    tested=0
    for y in range(d):
        g=math.gcd(y,243)
        step=243//g
        inv=pow(y//g,-1,step)
        for x in range(d):
            if x*x%g:
                continue
            z0=x*x//g*inv%step
            for z in range(z0,d,step):
                tested+=1
                A=(y*z-x*x,x*z-y*y,c*x*y-z*z)
                if any(t%243 for t in A):
                    continue
                D=(c*x**3+c*y**3+z**3-3*x*y*z)**2-4*m*(
                    c*x**3*y**3+x**3*z**3+y**3*z**3-3*(x*y*z)**2)
                if D%243**4 or D%(9*243**4)==0:
                    continue
                if D%(3*243**4)==0 and any(t%729==0 for t in A):
                    continue
                assert core(q,(x,y,z),3)
                t=next((i for i in range(3) if any(r%3**(i+1) for r in (x,y,z))),3)
                h[t][(x+y+10*z)%d]+=1
    def phase(row):
        # Reduce the integer polynomial at a primitive 729th root using
        # 1 + X^243 + X^486. The remainder must be constant.
        rem=[row[i]-row[486+i%243] for i in range(486)]
        assert not any(rem[1:])
        return rem[0]
    results=[(sum(row),phase(row)) for row in h]
    assert results==[(8748,0),(7290,0),(18954,729),(0,0)],results
    return dict(q=q,w=w,modulus=d,first_row_candidates=tested,layers=results,
                cubic=cubic(q,w),remainders=[i%27 for i in rows],value=sum(t for _,t in results))

def tables():
    tuples=[]
    for b in (1,2,4):
        for h in (1,2):
            q=(1,1,b,(1+3**5*h)*pow(b,-1,3**7)%3**7)
            tuples.append((3,q,2))
    tuples.extend((3,q,2) for q in [(3,3,3,30),(3,3,3,57),(0,27,3,3),
                                      (0,3,9,9),(3,3,6,15),(3,3,6,69)])
    for e in range(1,6):
        m=2**e
        for q in [(1,1,1,1+m),(1,1,3,(1+m)*pow(3,-1,4*m)%(4*m)),
                  (0,1,1,m),(2,1,1,8+m),(2,1,2,(8+m)//2)]:
            tuples.append((2,q,max(e-4,0)))
        if e>=3:
            tuples.extend((2,q,1) for q in [(2,2,2,2+m//4),(0,2,2,m//4)])
    tuples.extend((5,q,1) for q in [(1,1,1,26),(5,1,5,5),(0,1,1,25)])
    result=[]
    total=0
    active=0
    for p,q,start in tuples:
        e=vp(p,det(q))
        # 6*t - 4*e is a lower bound for the discriminant valuation.
        for t in range(start,1+(4*e+(3 if p==2 else 1))//6):
            counts=exact(p,q,t)
            result.append(dict(p=p,q=q,e=e,t=t,values=counts))
            total+=sum(counts.values())
            active+=int(len(counts)>1)
    return dict(rows=len(result),nonempty=active,frequency_count=total,tables=result)

def make_scaled(p,k,t,kind):
    r=p**t
    if kind=="ramified-norms":
        assert k==1
        return (1,1,1,1+r*r//p),(0,r,-r)
    if p==2:
        h=4 if kind=="unit" and k==1 else 2
    else:
        h=1
    y=-1+(r//3 if p==3 else r)*h
    u=(1+y**3)//r
    assert (1+y**3)%r==0
    target=p**(2*k)*(1 if kind=="unit" else 8 if p==2 else p)
    scale=4 if p==2 else 1
    def test(M):
        f=(u+r*M)**2-4*y**3*M-target
        assert f%scale==0
        return f//scale
    M=0
    for e in range(2*k+2):
        M=next(C for C in (M+i*p**e for i in range(p)) if test(C)%p**(e+1)==0)
    assert M%p,(p,k,t,kind,y)
    return (1,1,1,1+r*r*M),(0,r,r*y)


def scale(v,a):
    return tuple(x*a for x in v)


def examples():
    for p in (2,3,5,7,11):
        for t in (2,3,5):
            for k in (1,2,3,5):
                for kind in ["unit","ramified"]+(["ramified-norms"] if k==1 else []):
                    q,s=make_scaled(p,k,t,kind)
                    assert core(scale(q,p**k),scale(s,p**k),p,True),(q,s,p,k,t,kind)
                    yield p,k,q,s,kind
def grad(q,s):
    v,a,b,c=q
    x,y,z=s
    g=b*c*x**3+a*c*y**3+a*b*z**3-3*v*v*x*y*z
    m=det(q)
    return tuple(g*(b*c*x*x-v*v*y*z)-2*m*(x*x*(c*y**3+b*z**3)-2*v*x*y*y*z*z)
                 for a,b,c,x,y,z in ((a,b,c,x,y,z),(b,c,a,y,z,x),(c,a,b,z,x,y)))



def numer(q,s):
    v,a,b,c=q
    x,y,z=s
    g=b*c*x**3+a*c*y**3+a*b*z**3-3*v*v*x*y*z
    T=c*x**3*y**3+b*x**3*z**3+a*y**3*z**3-3*v*(x*y*z)**2
    return g**2-4*det(q)*T


def add(v,u):
    return tuple(x+y for x,y in zip(v,u))


def cols(s,b=1):
    x,y,z=s
    return [s,(b*z,b*x,y),(y,b*z,x)]


def normal(q,s,p,even):
    m=det(q)
    mul=Fraction(1) if p!=2 else Fraction(1,2) if even else Fraction(2)
    R=tuple(Fraction(i,m**3) for i in grad(q,s))
    A=scale(R,mul)
    return R,A


def divisible(n,d):
    n=Fraction(n)
    return n.numerator%d==0 and math.gcd(n.denominator,d)==1


def scaled_checks():
    rng=Random(32517)
    stats=Counter()
    max_e={}
    for p,k,q,s,kind in examples():
        stats["groups"]+=1
        m=det(q)
        E=vp(p,m)
        t=vp(p,s[1])
        even=kind!="unit"
        max_e[p]=max(max_e.get(p,0),E+3*k)
        level=p**k
        M=p**E*level**2
        prec=level**2*(16 if even and p==2 else p*p)
        assert vp(p,det(scale(q,level)))==E+3*k
        ell=1 if p==3 else 2
        if kind!="ramified-norms":
            R,A=normal(q,s,p,even)
            assert all(x.denominator%p for x in A)
            assert all(divisible(dot(col,A),p**E) for col in cols(s))
            U=tuple(q[i+1]*A[i]**2-q[0]*A[(i+1)%3]*A[(i+2)%3] for i in range(3))
            mu=U[1]/s[1]
            assert mu.denominator%p and all(divisible(z-mu*x,M) for z,x in zip(U,s))
            assert divisible(dot(s,A),M) and divisible(cubic(q,A),M)
            stats["tangent"]+=1
        else:
            stats["all_norms_divisible"]+=1
        F=numer(q,s)
        for _ in range(50):
            h=tuple(rng.randrange(-level,level+1) for _ in range(3))
            h=scale(h,m)
            for col in cols(s):
                h=add(h,scale(col,rng.randrange(-level,level+1)))
            if kind=="ramified-norms":
                d=p**ell
                assert core(scale(q,level),scale(add(s,scale(h,d)),level),p)
                stats["preserved"]+=1
                continue
            d=p**(k+ell)
            new=add(s,scale(h,d))
            changed=Fraction(numer(q,new)-F,m**4)
            first=6*d*dot(R,h)/m
            assert divisible(changed-first,prec)
            coeff=dot(A,h)/m
            assert coeff.denominator%p
            assert divisible(first,prec)==divisible(coeff,level)
            if divisible(coeff,level):
                assert core(scale(q,level),scale(new,level),p)
                stats["preserved"]+=1
            stats["linear_checks"]+=1
            i,j,u=(rng.randrange(-level,level+1) for _ in range(3))
            y=s[2]//s[1]
            r=(y*y*j+p**(E-t)*i,-y*j,j)
            assert dot(s,r)==0 and all(dot(r,col)%p**E==0 for col in cols(s))
            w=add(scale(A,u),scale(r,level))
            assert divisible(cubic(q,w),M)
            stats["frequency_tests"]+=1
    return dict(counts=dict(stats),maximum_determinant_exponents=max_e)

def unit_trials():
    # Normalize to q=(1,1,b,c). Test the X*(1+p^ell h) translations using the
    # original indicator. Both branches of the norm argument must occur.
    rng=Random(11075)
    stats=Counter()
    for p in (2,3,5,7,11):
        ell=1 if p==3 else 2
        for e in range(2,16):
            modulus=p**e
            for b in [1,1+p,1+p*p]:
                c=(1+modulus)*pow(b,-1,modulus*p**3)%(modulus*p**3)
                q=(1,1,b,c)
                m=det(q)
                assert vp(p,m)==e
                candidates=[]
                for t in range(1,(4*e+3)//6+1):
                    candidates.extend([(0,p**t,-p**t),(p**t,p**t,p**t),
                                       (0,p**t,p**t*(-1+p**t))])
                    if 2*t==e:
                        candidates.extend(tuple(p**t*rng.randrange(modulus) for j in range(3))
                                          for _ in range(20))
                for n in candidates:
                    if not core(q,n,p):
                        continue
                    assert core(q,n,p,True)
                    x,y,z=n
                    J=(Fraction(x*x-y*z,m),Fraction(y*y-b*x*z,b*m),Fraction(b*z*z-x*y,m))
                    L=Fraction(b*x**3+y**3+b*b*z**3-3*b*x*y*z,b*m*m)
                    assert all(t.denominator%p for t in (*J,L))
                    if any(h.numerator%p for h in J):
                        stats["primitive_J"]+=1
                    else:
                        assert L.numerator%p
                        stats["norm_only"]+=1
                    stats["accepted"]+=1
                    stats["max_e"]=max(stats["max_e"],e)
                    for _ in range(5):
                        h=(0,0,0)
                        for col in cols(n,b):
                            h=add(h,scale(col,rng.randrange(-2*p,2*p)))
                        assert core(q,add(n,scale(h,p**ell)),p)
                        stats["translations"]+=1
    assert stats["primitive_J"] and stats["norm_only"]
    return dict(stats)

if __name__=="__main__":
    report=dict(counterexample=witness(),frequency_checks=tables(),
                scaled=scaled_checks(),unit_cases=unit_trials())
    print(json.dumps(report,indent=2,sort_keys=True))
