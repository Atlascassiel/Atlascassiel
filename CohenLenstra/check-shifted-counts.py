"""Finite arithmetic for ShiftedCounts.md. No third-party libraries."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm, prod
import json


@lru_cache(None)
def primes(n):
    assert n>0
    ps=[]
    p=2
    while p*p<=n:
        if n%p==0:
            ps.append(p)
            while n%p==0:
                n//=p
        p+=1
    if n>1:
        ps.append(n)
    return tuple(ps)


@lru_cache(None)
def field(n):
    # Choose a prime and an element of exact order n, checked by its prime factors.
    p=n+1
    while any(p%i==0 for i in range(2,isqrt(p)+1)):
        p+=n
    for g in range(2,p):
        w=pow(g,(p-1)//n,p)
        if pow(w,n,p)==1 and all(pow(w,n//q,p)!=1 for q in primes(n)):
            return p,w
    raise AssertionError(n)


@lru_cache(None)
def marks(v,a,b,c):
    m=a*b*c-v**3
    assert m%2
    keep=[]
    for x,y,z in product(range(4),repeat=3):
        S=x**3*b*c+y**3*a*c+z**3*a*b
        T=x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
        P=x*y*z
        D=(S*S-6*v*v*P*S-4*m*T+3*v*P*P*(4*a*b*c-v**3))%16
        if D%4!=1 and D not in (8,12):
            continue
        vals=[(a,a*y*z-v*x*x),(b,b*x*z-v*y*y),(c,c*x*y-v*z*z)]
        if any(A%2==0 and (i%2!=D%2 or (D%2==0 and A%4==0)) for i,A in vals):
            continue
        keep.append((x,y,z))
    return keep


@lru_cache(None)
def marked_sum(q,i,j,k):
    re=im=0
    for x,y,z in marks(*q):
        t=(i*x+j*y+k*z)%4
        re+=(1,0,-1,0)[t]
        im+=(0,1,0,-1)[t]
    assert im==0
    return re


def actual_lines(q,r):
    v,a,b,c=q
    return [(i,j) for i in range(1,r) if (a*i**3-b)%r==0
            for j in [v*pow(a*i,-1,r)%r] if (a*j**3-c)%r==0]


def data():
    nonzero=[i for i in range(-4,5) if i]
    qs=list(product(range(1,5),nonzero,nonzero,nonzero))
    qs.extend([(1,1,1,92),(1,1,1,78)])
    for q in qs:
        v,a,b,c=q
        m=a*b*c-v**3
        if not m%2:
            continue
        r=prod(p for p in primes(abs(m)) if p>5)
        if r<=1 or gcd(m//r*v,r)!=1:
            continue
        lines=actual_lines(q,r)
        if lines:
            yield q,r,lines


def spectrum(q,r,lines,J):
    v,a,b,c=q
    Q=tuple(t%4 for t in q)
    coeff=Counter()
    for i,j,k in product(range(-J,J+1),repeat=3):
        n=sum((i+l*j+t*k)%r==0 for l,t in lines)
        if not n:
            continue
        G=a*i**3+b*j**3+c*k**3-3*v*i*j*k
        assert G%r==0
        if (i,j,k)==(0,0,0):
            continue
        coeff[k]+=n*marked_sum(Q,i%4,j%4,k%4)*(J+1-abs(i))*(J+1-abs(j))*(J+1-abs(k))
    mean=len(lines)*len(marks(*Q))*(J+1)**3
    return mean,{k:t for k,t in coeff.items() if t}


@lru_cache(None)
def waves(r,P,J):
    period=4*r
    order=lcm(period,P)
    p,w=field(order)
    values=[sum((J+1-abs(k))*pow(w,k*u%order,p) for k in range(-J,J+1))%p
            for u in range(order)]
    return p,pow(w,order//P,p),[[values[(i*(order//period)-h*(order//P))%order]
                                 for i in range(period)] for h in range(P)]


def direct(q,r,lines,J,P):
    p,root,W=waves(r,P,J)
    out=[0]*P
    keep=marks(*(t%4 for t in q))
    lift=pow(r,-1,4)
    # Visit each actual lattice point and its compatible mark by CRT.
    for l,t in lines:
        for x in range(r):
            y,z=l*x%r,t*x%r
            for i,j,k in keep:
                X=x+r*((i-x)*lift%4)
                Y=y+r*((j-y)*lift%4)
                Z=z+r*((k-z)*lift%4)
                xy=W[0][X]*W[0][Y]%p
                for h in range(P):
                    out[h]+=xy*W[h][Z]
    return [u*pow(r,-1,p)%p for u in out]

def check():
    J=3
    totals=Counter()
    examples={}
    trimmed=Counter()
    for q,r,lines in data():
        mean,spec=spectrum(q,r,lines,J)
        A0=mean+sum(spec.values())
        assert A0>=0
        totals['primary']+=1
        totals['patterns']+=len(lines)
        totals['composite']+=len(primes(r))>1
        for P in (2,3,4,5,6,8):
            p,root,W=waves(r,P,J)
            prediction=[(mean+sum(u*pow(root,-h*k%P,p) for k,u in spec.items()))%p
                        for h in range(P)]
            measured=direct(q,r,lines,J,P)
            assert measured==prediction
            totals['grids']+=1
            totals['shifted_samples_including_origin']+=P
            bands=Counter()
            for k,u in spec.items():
                bands[k%P]+=u
            assert (sum((u-mean)*(measured[-h]-mean) for h,u in enumerate(measured))
                    -P*sum(u*u for u in bands.values()))%p==0
            residual=P*mean-sum(measured[1:])
            R=A0-P*bands[0]
            assert (residual-R)%p==0
            if P in (4,6):
                twice_cosine={4:(2,0,-2,0),6:(2,1,-1,-2,-1,1)}[P]
                def twice_error(h):
                    return sum(u*twice_cosine[(h*k)%P] for k,u in spec.items())
                outer=twice_error(1)+twice_error(-1)
                twice_raw=2*mean-sum(twice_error(h) for h in range(2,P-1))
                assert twice_raw==2*R+outer
                assert all((2*(measured[h]-mean)-twice_error(h))%p==0 for h in range(P))
                for cap in (64,1024,4096,16384,65536):
                    cut=max(-2*cap,min(2*cap,twice_raw))
                    assert abs(cut)<=2*cap
                    if not bands[0] and 2*A0+abs(outer)<=2*cap:
                        assert cut==2*A0+outer
                        trimmed['unchanged_under_hypotheses']+=1
                    if cut!=twice_raw:
                        trimmed['clipped']+=1
                    trimmed['tests']+=1
            if not bands[0]:
                totals['recovery_exact']+=1
                if not spec or A0==mean:
                    continue
                kind='unbiased'
            else:
                totals['nonzero_correction']+=1
                kind='excess' if R>A0 else 'deficit'
            case=dict(q=q,r=r,P=P,mean=mean,spectrum=spec,actual=A0,
                      surviving=bands[0],reconstruction=R)
            if kind not in examples and mean and A0:
                examples[kind]=case
            if R<0:
                totals['negative']+=1
                examples.setdefault('negative',case)
    return dict(totals=totals,examples=examples,trimmed=trimmed)


def collisions():
    seen=defaultdict(list)
    for v in range(1,10):
        for a,b,c in product([k for k in range(-8,9) if k],repeat=3):
            m=a*b*c-v**3
            if m:
                seen[a,b,m].append((v,c))
    count=0
    for (a,b,m),lst in seen.items():
        for j,(v,c) in enumerate(lst):
            for u,d in lst[:j]:
                assert v!=u and v**3-u**3==a*b*(c-d)
                count+=1
    return dict(groups=len(seen),pairs=count,maximum=max(map(len,seen.values())))


def prime_average():
    # Finite integer form of the energy estimate, with signed coefficients.
    values={n:(119*n*n+31*n+3)%197-98 for n in range(-750,751)}
    values.pop(0)
    lo=17
    ps=[p for p in range(lo,2*lo+1) if primes(p)==(p,)]
    diag=sum(c*c for c in values.values())
    total=0
    for P in ps:
        rows=Counter()
        for n,c in values.items():
            rows[n%P]+=c
        total+=P*sum(c*c for c in rows.values())
    cross=sum(c*d*sum(p for p in ps if (i-j)%p==0)
              for i,c in values.items() for j,d in values.items() if i!=j)
    assert total==sum(ps)*diag+cross
    L=sum(abs(c) for c in values.values())
    assert 2*max(values)<lo**3
    assert total<=2*lo*(len(ps)*diag+2*L**2)
    return dict(aggregate=total,diagonal=diag*sum(ps),cross=cross,primes=ps)


if __name__=='__main__':
    print(json.dumps(dict(grid=check(),determinant=collisions(),energy=prime_average()),
                     indent=2,sort_keys=True))
