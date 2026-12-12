"""Arithmetic and lattice checks for TightLattice.md. Python standard library."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd,prod
import json


@lru_cache(maxsize=None)
def factor(k):
    assert k>=1
    d=2
    f={}
    while d*d<=k:
        while k%d==0:
            f[d]=f.get(d,0)+1
            k//=d
        d=3 if d==2 else d+2
    if k>1:
        f[k]=1
    return f


def valuation(p,k):
    assert k
    j=0
    while k%p==0:
        k//=p
        j+=1
    return j


def field(D):
    assert D and D%4 in (0,1)
    f=prod(p**(e//2) for p,e in factor(abs(D)).items())
    D0=D//(f*f)
    if D0%4!=1:
        assert f%2==0
        f//=2
        D0*=4
    assert D0*f*f==D
    return D0,f


def primary(q):
    v,a,b,c=q
    m=a*b*c-v**3
    r=prod(p for p,e in factor(abs(m)).items() if p>=5 and e==1 and v%p)
    return m,abs(m)//r,r


def lines(q,r):
    v,a,b,c=q
    roots=[l for l in range(1,r) if (a*l**3-b)%r==0]
    ans=[(l,v*pow(a*l,-1,r)%r) for l in roots]
    for l,k in ans:
        assert gcd(l*k,r)==1 and (a*k**3-c)%r==0 and (a*l*k-v)%r==0
    return ans


def cube(q,w):
    v,a,b,c=q
    x,y,z=w
    return a*x**3+b*y**3+c*z**3-3*v*x*y*z


def ratios_ok(q):
    a,b,c=q[1:]
    def perfect(n):
        return all(e%3==0 for e in factor(abs(n)).values())
    return not any(perfect(t*u*u) for t,u in ((a,b),(a,c),(b,c)))


def values(q,n,m):
    v,a,b,c=q
    x,y,z=n
    g=b*c*x**3+a*c*y**3+a*b*z**3-3*v*v*x*y*z
    T=c*(x*y)**3+b*(x*z)**3+a*(y*z)**3-3*v*(x*y*z)**2
    F=g*g-4*m*T
    A=(a*y*z-v*x*x,b*x*z-v*y*y,c*x*y-v*z*z)
    U=v*g-2*m*x*y*z
    W=tuple(d*g-2*m*h**3 for d,h in zip(q[1:],n))
    assert all(t%m==0 for t in A) and F%m**4==0
    assert all(t%(m*m)==0 for t in W+(U,))
    Y=tuple(t//m for t in A)
    D=F//m**4
    U//=m*m
    W=tuple(t//(m*m) for t in W)
    assert D%4 in (0,1)
    assert U**2-D*v*v==4*prod(Y)
    for i,(t,u,h,y0) in enumerate(zip(W,q[1:],n,Y)):
        assert t*t-D*u*u==4*y0**3
        assert v*t-u*U==2*h*y0
        assert h*u*U==v*v*y0*y0-h*h*y0-u*u*Y[(i+1)%3]*Y[(i+2)%3]
    # Multiply pairs representing (W_i+q_i sqrt(D)), without dividing by 2.
    l,k=1,0
    for t,u in zip(W,q[1:]):
        l,k=l*t+D*k*u,l*u+k*t
    assert l==U**3+3*U*v*v*D and k==3*U*U*v+v**3*D
    return D,Y,U,W


def singular(q,n,Y,W,U):
    assert all(y>0 for y in Y)
    v,a,b,c=q
    roots=tuple(-w//(2*y) for y,w in zip(Y,W))
    assert all(t*t==y for t,y in zip(roots,Y)) and -2*prod(roots)==U
    t=gcd(*roots)
    u=tuple(i//t for i in roots)
    d,e,g=gcd(u[0],u[1]),gcd(u[0],u[2]),gcd(u[1],u[2])
    assert gcd(d,e)==gcd(e,g)==gcd(g,d)==1
    h,k,l=u[0]//(d*e),u[1]//(d*g),u[2]//(e*g)
    assert u==(h*d*e,k*d*g,l*e*g)
    assert a%(h*h)==b%(k*k)==c%(l*l)==0
    R=(g*k*l,e*h*l,d*h*k)
    assert gcd(*R)==1 and cube(q,R)==0
    A,B,C=a//h**2,b//k**2,c//l**2
    assert A*g**3*k*l+B*e**3*h*l+C*d**3*h*k==3*v*d*e*g
    assert gcd(g**3*k*l,d*e)<=abs(k*l)
    assert all(2*n[i]*Y[i]==v*W[i]-q[i+1]*U for i in range(3))
    return R


def split_zero(q,n,f,Y,W,U):
    v=q[0]
    assert Y.count(0)==1 and abs(U)==v*f
    sign=1 if U>0 else -1
    i=Y.index(0)
    assert W[i]==sign*q[i+1]*f
    assert n[i]*U==-q[i+1]*Y[(i+1)%3]*Y[(i+2)%3]
    for h in (-1,1):
        values=[(t+h*d*f)//2 for t,d in zip(W,q[1:])]
        assert prod(values)==((U+h*v*f)//2)**3
        if h==sign:
            for j,z in enumerate(values):
                assert z and U**3%z==0 and (Y[j]**3-z*z)%(z*f)==0


def record(q,pt,m,k,scale):
    n=tuple(x*scale for x in pt)
    D,Y,U,W=values(q,n,m)
    if D==0:
        singular(q,n,Y,W,U)
        return "zero"
    D0,f=field(D)
    if scale>1:
        for p,e in factor(k).items():
            assert f%(p**e)==0
        assert f%6==0
    if 0 in Y:
        assert D0==1
        split_zero(q,n,f,Y,W,U)
        return "zero_norm"
    for p,j in factor(f).items():
        for w,a in zip(W,q[1:]):
            content=valuation(p,gcd((w-a*f*(D0%2))//2,a*f))
            assert content<=6*j+1
    return "split" if D0==1 else "positive" if D>0 else "negative"


def stats():
    counts=Counter()
    examples={}
    for v in range(1,6):
        for a in range(1,5):
            for b in range(a+1,7):
                for c in range(b+1,9):
                    for eps in (-1,1):
                        q=v,a,b,eps*c
                        if a*b*eps*c==v**3 or not ratios_ok(q):
                            continue
                        m,k,r=primary(q)
                        if not 5<=r<=95 or k>16:
                            continue
                        K=min(9,r-1)
                        counts["primary"]+=1
                        ls=lines(q,r)
                        if not ls:
                            counts["no_lines"]+=1
                        for l,h in ls:
                            counts["patterns"]+=1
                            for x in range(-K,K+1):
                                for y in range((x*l+K)%r-K,K+1,r):
                                    for z in range((x*h+K)%r-K,K+1,r):
                                        pt=x,y,z
                                        if not any(pt):
                                            continue
                                        assert x*y*z!=0
                                        scale=(6*k)**2
                                        kind=record(q,pt,m,k,scale)
                                        if k==1:
                                            assert record(q,pt,m,k,1)==kind
                                        counts[kind]+=1
                                        examples.setdefault(kind,dict(q=q,n=pt,line=(l,h),m=m,k=k,r=r))
    assert {"zero","zero_norm","positive","negative","split"}<=examples.keys()
    return dict(counts=dict(counts),examples=examples)


def point_count(r,l,h,K):
    def num(t):
        return (K-t)//r-((-K-1-t)//r)
    return sum(num(l*x)*num(h*x) for x in range(-K,K+1))


def dual(r,l,h,A):
    # Enumerate the dual points w with w_1+l*w_2+h*w_3 divisible by r.
    points=[]
    for y,z in product(range(-A,A+1),repeat=2):
        for x in range((-l*y-h*z+A)%r-A,A+1,r):
            points.append((x,y,z))
    return points


def lattice_tests():
    count=Counter()
    seen=set()
    for r in (5,7,11,13,17,23,31,41,59,61,71,83,91):
        for l,h in [(1,1),(2,3),(3,5),(r-1,r-2),(r//2,7),(4,9),(5,19)]:
            if gcd(l*h,r)!=1:
                continue
            key=(r,l%r,h%r)
            if key in seen:
                continue
            seen.add(key)
            count["lattices"]+=1
            for K in range(1,1+r//2):
                physical=point_count(r,l,h,K)
                if K<=4:
                    assert physical==sum((y-l*x)%r==(z-h*x)%r==0
                                        for x,y,z in product(range(-K,K+1),repeat=3))
                A=r//(2*K)
                big=dual(r,l,h,A)
                assert len(big)==len(set(big))
                assert K**3*len(big)<=16*r*r*physical
                count["tent"]+=1
                for a in range(1,1+r//(4*K)):
                    small=[w for w in big if 0<max(map(abs,w))<=a]
                    count["transfer"]+=1
                    assert len(small)*K*K<=256*a*r*physical
                    if not small:
                        continue
                    count["nonempty"]+=1
                    step=small[0]
                    L=max(map(abs,step))
                    inc=tuple(i*((3*a+L-1)//L) for i in step)
                    assert 3*a<=max(map(abs,inc))<=4*a
                    seen_points=set()
                    for j in range(1+r//(16*K*a)):
                        image={tuple(w[i]+j*inc[i] for i in range(3)) for w in small}
                        assert seen_points.isdisjoint(image)
                        seen_points.update(image)
                    assert seen_points<=set(big)
                    assert 16*K*a*len(seen_points)>=r*len(small)
                    count["translated"]+=len(seen_points)
    return dict(count)


def cube_classes():
    count=Counter()
    # Modulo p^e, roots of any one cube congruence lie in at most three
    # classes modulo p^ceil(e/3), including at 2 and 3.
    for p,max_e in [(2,12),(3,8),(5,6),(7,5),(11,4),(13,4)]:
        for e in range(1,max_e+1):
            m=p**e
            d=p**((e+2)//3)
            groups={}
            for y in range(m):
                groups.setdefault(pow(y,3,m),set()).add(y%d)
            count["moduli"]+=1
            count["inputs"]+=m
            count["classes"]+=len(groups)
            assert all(len(c)<=3 for c in groups.values())
    return dict(count)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    print(json.dumps(dict(points=stats(),lattice=lattice_tests(),cubes=cube_classes()),indent=2))
