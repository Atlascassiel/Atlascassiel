"""Exact checks for ParityTails.md. Run with python -I -B check-parity-tails.py."""
import hashlib
import json
import runpy
from collections import Counter
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path

source=Path(__file__).with_name("check-shifted-counts.py")
if hashlib.sha256(source.read_bytes().replace(b"\r\n",b"\n")).hexdigest()!="bb5396280af15139e71f6670d711c4d90ad7636fd4b70fbf8e7524f6f2a68ddb":
    raise ValueError("Expected check-shifted-counts.py from 01243cc.")
prev=runpy.run_path(str(source))


def weight(n,h):
    assert 1<=abs(h)<n and n%2==0
    return (n-abs(h))*((n-2) if h%2 else -n)


def direct(n,A):
    return sum(weight(n,h)*(A[h]+A[-h]) for h in range(1,n))


def predicted(n,k,P,p,w):
    def wave(sign):
        a=sum(sign**i*pow(w,i*k%P,p) for i in range(n))
        b=sum(sign**i*pow(w,-i*k%P,p) for i in range(n))
        return a*b
    return (n*n-(n-1)*wave(-1)-wave(1))%p


def pair_test():
    checked=0
    for n in range(2,124,2):
        weights=Counter()
        for i,j in product(range(n),repeat=2):
            if i!=j:
                weights[i-j]-=(n-1)*(-1)**(i+j)+1
                checked+=1
        assert sum(weights.values())==0 and len(weights)==2*n-2
        for h,c in weights.items():
            assert c==weight(n,h)
    return checked


def sign(a,b):
    # Sign of a+b*sqrt(2) over the reals.
    if not b or a*b>=0:
        return int(a>0 or b>0)-int(a<0 or b<0)
    return (1 if a>0 else -1)*(1 if a*a>2*b*b else -1)


def rays(q,r,line):
    l,t=line
    Q=tuple(s%4 for s in q)
    # At P=8 and bandwidth 4 only k=+4,-4 reach the midpoint.
    rays=set()
    for i,j in product(range(-4,5),repeat=2):
        if (i+l*j+4*t)%r==0 and prev["marked_sum"](Q,i%4,j%4,0):
            g=gcd(i,j,4)
            rays.add((i//g,j//g,4//g))
    return sorted(rays)


def check():
    stats=Counter()
    examples={}
    J=4
    for q,r,lines in prev["data"]():
        stats["primary"]+=1
        for line in lines:
            stats["patterns"]+=1
            M,spec=prev["spectrum"](q,r,[line],J)
            assert all(u==spec.get(-k,0) for k,u in spec.items())
            for P,n in [(8,4),(11,6),(17,8)]:
                p,w,_=prev["waves"](r,P,J)
                A=prev["direct"](q,r,[line],J,P)
                got=direct(n,A)%p
                pred=sum(u*predicted(n,k,P,p,w) for k,u in spec.items())%p
                assert got==pred and predicted(n,0,P,p,w)==0
                assert (M+sum(spec.values())-A[0])%p==0
                stats["modular_checks"]+=1
                if P!=8:
                    continue
                # D=(a+b sqrt(2))/4 at a primitive complex eighth root.
                a=sum(u*{0:0,1:0,2:4,3:0,4:-8}[abs(k)] for k,u in spec.items())
                b=sum(u*{0:0,1:1,2:0,3:-1,4:0}[abs(k)] for k,u in spec.items())
                d=(w+pow(w,-1,p))%p
                assert d*d%p==2 and (4*got-n*n*(a+b*d))%p==0
                active=rays(q,r,line)
                label=["none","one","several"][min(2,len(active))]
                stats["midpoint_"+label]+=1
                stats["irrational"]+=int(b!=0)
                H=3*(spec.get(4,0)+spec.get(-4,0))
                X=sum(spec.values())
                for T in (128,512,2048,8192):
                    exceeds=sign(a-4*T,b)>0 or sign(a+4*T,b)<0
                    stats["threshold_tests"]+=1
                    if exceeds:
                        stats["large_"+label]+=1
                    # Multiply the inequality by four. W=D-X+H.
                    left=(a+4*H,b) if exceeds else (4*H,0)
                    right=(a-4*X+4*H,b)
                    u,v=sign(*left),sign(*right)
                    c=(4*abs(X) if 2*abs(X)>T else 0)+(8*T if H else 0)
                    assert sign(c+2*v*right[0]-u*left[0],2*v*right[1]-u*left[1])>=0
                if active and H and X and a:
                    examples.setdefault(label,dict(q=q,r=r,line=line,spec=spec,
                        mean=M,error=X,four_times_D=[a,b],midpoint=H,rays=active))
    return stats,examples


def same_line():
    counts=Counter()
    for P in range(8,126):
        for z in range(P):
            for M in (3,7,11,15,20):
                hits=[]
                for m in range(1,M+1):
                    a=2*(m*z//P)+1
                    e=2*m*z-P*a
                    if 5*M*abs(e)<=2*P:
                        hits.append((m,a,e))
                counts["lists"]+=1
                if not hits:
                    continue
                counts["nonempty"]+=1
                counts["multiple_hits"]+=int(len(hits)>1)
                l,b,f=hits[0]
                counts["least_even"]+=int(l%2==0)
                assert gcd(l,b)==1
                assert hits==[(k*l,k*b,k*f) for k in range(1,M//l+1,2) if 5*M*k*abs(f)<=2*P]
                for (m,a,u),(n,c,v) in product(hits,repeat=2):
                    assert -P<n*u-m*v<P and m*c==n*a
                    counts["ordered_checks"]+=1
    return dict(counts)


def slices():
    from functools import lru_cache
    N=96
    p,w=prev["field"](N)
    roots=[pow(w,i,p) for i in range(N)]
    L=[sum((5-abs(k))*roots[k*i%N] for k in range(-4,5))%p for i in range(N)]

    @lru_cache(None)
    def planes(v):
        # Convolution counts grid points by their dot product with v.
        if not v:
            return [1]+[0]*(N-1)
        hist=[0]*N
        for u,b in enumerate(planes(v[:-1])):
            if b:
                for t,a in enumerate(L):
                    hist[(u+v[-1]*t)%N]+=a*b
        return [x%p for x in hist]

    @lru_cache(None)
    def compare(Q,inv,v):
        g=gcd(*v)
        assert N%g==0 and N//g%8==0
        plane=planes(v)
        shifts=Counter((inv*sum(x*y for x,y in zip(v,a)))%4 for a in prev["marks"](*Q))
        G=[sum(count*plane[(j*12+s*24)%N] for s,count in shifts.items())*
           pow(g*N*N,-1,p)%p for j in range(8)]
        def coeff(m):
            return prev["marked_sum"](Q,*[(inv*m*k)%4 for k in v])*prod(5-abs(m*k) for k in v)
        odd={m:coeff(m) for m in range(-4,5) if m%2 and abs(m)*max(map(abs,v))<=4}
        for j in range(8):
            assert (G[j]-G[(j+4)%8]-2*sum(b*roots[m*j*12%N] for m,b in odd.items()))%p==0
        for j in range(8):
            for n in (4,6):
                signed=sum((n-abs(h))*(G[(h*j)%8]-G[(h*j+4)%8]) for h in range(1-n,n))
                expanded=sum(b*sum(roots[m*j*(a-c)*12%N] for a in range(n) for c in range(n))
                             for m,b in odd.items())
                assert (signed-2*expanded)%p==0
        return g,odd.get(1,0),odd.get(3,0)

    stats=Counter()
    for q,r,lines in prev["data"]():
        Q=tuple(x%4 for x in q)
        for l,t in lines:
            for i,j,k in product(range(-4,5),range(-4,5),range(1,5)):
                if (i+l*j+t*k)%r:
                    continue
                g,c1,c3=compare(Q,pow(r,-1,4),(i,j,k))
                stats["direction_occurrences"]+=1
                stats["nonprimitive"]+=int(g>1)
                stats["third_nonzero"]+=int(c3!=0)
                stats["opposite_signs"]+=int(c1*c3<0)
    stats["unique_inputs"]=compare.cache_info().misses
    stats["weighted_tests_on_unique_inputs"]=16*stats["unique_inputs"]
    stats["field_prime"]=p
    return dict(stats)


def mod9(q):
    v,a,b,c=q
    m=a*b*c-v**3
    assert m%3
    good=[]
    for x,y,z in product(range(9),repeat=3):
        S=x**3*b*c+y**3*a*c+z**3*a*b
        T=x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
        P=x*y*z
        D=(S*S-6*v*v*P*S-4*m*T+3*v*P*P*(4*a*b*c-v**3))%9
        if not D:
            continue
        tests=((a,a*y*z-v*x*x),(b,b*x*z-v*y*y),(c,c*x*y-v*z*z))
        if any(Y%3==0 and (((a0%3==0)!=(D%3==0)) or (D%3==0 and Y%9==0))
               for a0,Y in tests):
            continue
        good.append((x,y,z))
    assert all((2*x%9,2*y%9,2*z%9) in setgood for setgood in (set(good),) for x,y,z in good)
    return good


def local_weights():
    p,w=prev["field"](9)
    stats=Counter()
    examples={}
    for q,r,lines in prev["data"]():
        if (q[1]*q[2]*q[3]-q[0]**3)%3==0:
            continue
        good=mod9(q)
        Q=tuple(s%4 for s in q)
        stats["primary"]+=1
        for l,t in lines:
            for i,j,k in product(range(-4,5),range(-4,5),range(1,5)):
                if (i+l*j+t*k)%r:
                    continue
                stats["frequencies"]+=1
                hist=Counter((i*x+j*y+k*z)%9 for x,y,z in good)
                assert all(hist[a]==hist[gcd(9,a)%9] for a in range(9))
                one=hist[0]-hist[3]
                three=hist[0]+2*hist[3]-3*hist[1]
                nine=len(good)
                for h in range(1,19,2):
                    v=one+(three-one)*(h%3==0)+(nine-three)*(h%9==0)
                    assert (sum(count*pow(w,h*x%9,p) for x,count in hist.items())-v)%p==0
                    stats["unit_and_divisor_checks"]+=1
                d=prev["marked_sum"](Q,i%4,j%4,k%4)
                assert d==prev["marked_sum"](Q,-i%4,-j%4,-k%4)
                stats["change"]+=int(d*(one-three)!=0)
                if not d:
                    continue
                for key,x,y in (("first_third",one,three),("first_ninth",one,nine),
                                  ("third_ninth",three,nine)):
                    if x==y:
                        continue
                    label=key+("_flip" if x*y<0 else "_zero" if not x*y else "_magnitude")
                    stats[label]+=1
                    examples.setdefault(label,dict(q=q,r=r,line=[1,l,t],frequency=[i,j,k],
                                         dyadic=d,mod9=[one,three,nine]))
    return dict(counts=dict(stats),examples=examples)


def all_mod9():
    stats=Counter()
    signs=Counter()
    table=Counter()
    for q in product(range(9),repeat=4):
        if (q[1]*q[2]*q[3]-q[0]**3)%3==0:
            continue
        stats["primary_classes"]+=1
        good=mod9(q)
        residues=Counter((i%3,j%3,k%3) for i,j,k in good)
        assert all(count==27 for count in residues.values())
        stats["lift_checks"]+=9**3
        n=len(residues)
        stats["max_good"]=max(n,stats["max_good"])
        for w in product(range(3),repeat=3):
            hist=Counter((w[0]*i+w[1]*j+w[2]*k)%3 for i,j,k in residues)
            assert hist[1]==hist[2]
            A=hist[0]-hist[1]
            assert 2*A==3*hist[0]-n
            stats["frequencies"]+=1
            if w!=(0,0,0):
                table[n,A]+=1
                signs["positive" if A>0 else "negative" if A<0 else "zero"]+=1
    return dict(counts=dict(stats),signs=dict(signs),transforms=[[n,a,c] for (n,a),c in sorted(table.items())])


def model():
    samples=[]
    for n in (6,10,20,40,80,160,320):
        P=n*n
        p,w=prev["field"](n)
        choices=[]
        for j in range(n):
            z=P+j*n
            A=[(2+pow(w,j*h%n,p)+pow(w,-j*h%n,p))*pow(2,-1,p)%p for h in range(n)]
            assert z%n==0 and z//n%n==j
            D=0 if j==0 else (2-n if j==n//2 else 1)
            assert (direct(n,A)-n*n*D)%p==0
            assert (predicted(n,j,n,p,w)-n*n*D)%p==0
            choices.append(D)
        assert sum(choices)==0
        T=isqrt(n)
        total=-sum(t for t in choices if abs(t)>T)
        assert total==n-2
        samples.append([n,P,T,total,n])
    return samples


if __name__=="__main__":
    counts,examples=check()
    print(json.dumps(dict(ordered_pairs=pair_test(),counts=dict(counts),
          midpoint_examples=examples,cosine_model=model(),same_line=same_line(),slices=slices(),local_weights=local_weights(),all_mod9=all_mod9()),indent=2,sort_keys=True))
