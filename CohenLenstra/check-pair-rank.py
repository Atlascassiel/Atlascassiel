"""Verify the rank bounds with exact arithmetic. Run with assertions enabled."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parent
unit_file = root / "check-unit-lines.py"
assert sha256(unit_file.read_bytes()).hexdigest() == "2036b61ca0e9cd7a0d7fc1f2d77c6487b502cc642b4e37b4d968f8c6fa5acda9"
unit = runpy.run_path(str(unit_file))
one, R, cyclic = unit["one"], unit["R"], unit["cyclic"]


def limits(p):
    if p == 2:
        return 9,12
    if p == 3:
        return 13,19
    return (3*p-1,12*p-19) if p % 3 == 1 else (3*p+3,12*p-15)


def bad_count(p,r,ks,k12):
    u = p+1-r
    H = u*(sum(ks)+k12)-3*ks[0]*ks[1]
    return H + (0,3*p+1,2*sum(ks)+2)[r]


def rings():
    rows = []
    totals = Counter()
    for p in (2,3,5,7,11,13,19):
        c = next(c for c in range(1,p) if all((t*t-t+c) % p for t in range(p)))
        prime_values = set()
        for i, (h,f) in enumerate(((1,0),(0,0),(1,c))):
            G = unit["Directions"](p,h,f)
            r = 2-i
            assert len(G.zeros)==r
            options = G.units if p <= 5 else [a[0] for a in G.cosets]
            values = set()
            t = Counter()
            for a,b,L in product(options,repeat=3):
                A = (a,b,G.times(G.cube[L],G.inv[a],G.inv[b]))
                assert G.times(*A)==G.cube[L]
                ks = tuple(G.kappa*int(z in G.images) for z in A)
                k12 = G.kappa*int(G.classes[a]==G.classes[b])
                coeff = [G.times(L,G.inv[z]) for z in A]
                count = Counter()
                for x in product(G.rows,repeat=3):
                    z = [G.times(a,G.cube[v]) for a,v in zip(A,x)]
                    w = G.times(L,*x)
                    gamma = [G.times(coeff[i],x[j],x[k],G.inv[x[i]],G.inv[x[i]]) for i,j,k in cyclic]
                    if (not w[1] and any(not z0[1] for z0 in z)) or all(not v[1] for v in gamma):
                        count[sum(not G.norm(v) for v in x)] += 1
                bad = bad_count(p,r,ks,k12)
                assert sum(count.values())==bad and count[1]==0
                assert count[2] == (0,3*p,2*sum(ks))[r]
                assert count[3] == (0,1,2)[r]
                values.add(bad)
                t.update(models=1,triples=(p+1)**3,forbidden=bad)
            rows.append(dict(p=p,r=r,bad=sorted(values),totals=t))
            totals.update(t)
            prime_values.update(values)
        assert (min(prime_values),max(prime_values))==limits(p)
    return dict(totals=totals,rows=rows)


def products():
    N=512
    lo=hi=F(1)
    primes=[]
    for p in range(2,N+1):
        if any(p % d==0 for d in range(2,isqrt(p)+1)):
            continue
        primes.append(p)
        low,high=limits(p)
        assert high < 12*p and 0 < low <= high < (p+1)**3
        lo *= 1-F(high,(p+1)**3)
        hi *= 1-F(low,(p+1)**3)
    lower=54*lo*(1-F(12,N))/F(22,7)**3
    upper=54*hi/F(314,100)**3
    assert lower > F(17,50) and upper < F(19,25)
    def bound(x,up):
        return (x.numerator*10**6+(x.denominator-1)*up)//x.denominator
    return dict(N=N,primes=len(primes),lower_millionths=bound(lower,False),
                upper_millionths=bound(upper,True),
                product_lower_millionths=bound(lo,False),product_upper_millionths=bound(hi,True))


def thresholds():
    def P(r):
        return (3**r-1)*(3**r-2)
    n=0
    for r in range(101):
        for z in (F(17,100)*P(r),F(38,25)*P(r)):
            score=0
            for j in range(102):
                test = 38*P(j)<25*z
                assert test==(j<r)
                n+=1
                if j>0 and test:
                    score+=2*3**j
            assert score==max(0,3**r-3)
            assert 3**r+2*(r==0)==3+score
    return dict(max_rank=100,comparisons=n)

def lattice():
    totals=Counter()
    cases=[]
    examples={}
    for B,d in [(7,3299),(7,3896),(8,5703),(9,9748),(14,45131),(16,125848)]:
        labels=R["planes"]["order_three_lines"](d,None)
        classes=[(n,s*r) for n,r in labels for s in (-1,1)]
        options={f:one["theta_row"](d,f,B) for f in classes}
        triples=[(f,g,R["inverse"](R["compose"](d,f,g)))
                 for f,g in product(classes,repeat=2) if f!=R["inverse"](g)]
        reps=sorted({min(tuple(sorted(row)),tuple(sorted(map(R["inverse"],row))))
                     for row in triples})
        assert len(reps)==8 and B**4<=d<2*B**4
        t=Counter()
        for f,g,h in reps:
            for chosen in product(options[f],options[g],options[h]):
                t["ideals"]+=1
                Y,alpha,(u,v)=one["generators"](d,chosen)
                a,b,c=q=tuple(s for w,s in alpha)
                m=prod(q)-v**3
                M=abs(m)
                if v==0 or M<2 or gcd(v,M)!=1:
                    continue
                n=tuple(unit["exact"](v*w-u*s,2*y) for y,(w,s) in zip(Y,alpha))
                if not all(n) or gcd(*n)!=1:
                    continue
                x,y,z=n
                l=y*pow(x,-1,M)%M
                k=v*pow(a*l,-1,M)%M
                assert (a*l**3-b)%M==0 and (z-k*x)%M==0
                assert unit["coordinates"]((v,*q),n)==(Y,u,-d)
                rows=one["basis"](M,(1,l,k))
                mu,diag=one["orthogonal"](rows)
                assert all(abs(t0)<=F(1,2) for t0 in mu.values())
                assert all(diag[i]>=(F(3,4)-mu[i,i-1]**2)*diag[i-1] for i in (1,2))
                assert diag[0]<=4*sum(t0*t0 for t0 in n)
                y0=rows[0]
                found=y0 in (n,tuple(-s for s in n))
                large=M>45*B**7
                if large:
                    assert 3*max(Y)*max(map(abs,y0)) < M
                    assert found
                # The cross terms define norms of ideals in the class of g/h.
                L2=sum(Y[j]*Y[k] for i,j,k in cyclic)
                rhs=4*sum(v0*v0 for v0 in n)*L2
                independent=(g!=h)
                if M*M>rhs:
                    t["cauchy"]+=1
                    assert found
                elif independent and M**6*d>4*rhs**3:
                    t["additional_by_class"]+=1
                    assert found
                if independent and M**6*d>4*(45*B**7)**6:
                    t["independent_cut"]+=1
                    assert found
                if not found:
                    # Compute the norm of the ideal from an integer lift.
                    scalar=y0[0]*pow(x,-1,M)%M
                    e=tuple(unit["exact"](yi-scalar*ni,M) for yi,ni in zip(y0,n))
                    traces=tuple(unit["exact"](u*w+d*v*s,2*y1) for y1,(w,s) in zip(Y,alpha))
                    N=sum(Y[j]*Y[k]*e[i]**2+traces[i]*e[j]*e[k] for i,j,k in cyclic)
                    assert 0<M*M*N<=rhs
                    if independent:
                        t["independent_miss"]+=1
                        assert 4*N**3>=d
                    else:
                        t["equal_miss"]+=1
                t["directions"]+=1
                if M>15*B**7:
                    t["above_15"]+=1
                    if not found:
                        t["misses_above_15"]+=1
                tag=("above_45" if large else "remaining")+("_hit" if found else "_miss")
                t[tag]+=1
                if tag not in examples:
                    examples[tag]=dict(B=B,D=-d,Q=[v,*q],M=M,n=n,l=l,k=k,Y=Y,first=y0)
        totals.update(t)
        cases.append(dict(B=B,D=-d,counts=t))
    return dict(totals=totals,cases=cases,examples=examples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    print(json.dumps(dict(bounds=products(),thresholds=thresholds(),residues=rings(),
                          lattices=lattice()),indent=2,sort_keys=True))
