"""Integer checks for FourthPower.md. No nonstandard packages."""
from collections import Counter
from itertools import product
import json

from pathlib import Path
import hashlib
import runpy
from random import Random

src=Path(__file__).with_name("check-ternary-mark.py")
if hashlib.sha256(src.read_bytes().replace(b"\r\n",b"\n")).hexdigest()!="9e07c6d57fb0e38f906ec0dcb22967e8ce88fa36cc07929dda83bc3963dd58f0":
    raise ValueError("Expected the local checker from 53a3276.")
old=runpy.run_path(str(src))
det,core,vp,cubic,dot=[old[n] for n in ("determinant","full_test","vp","cubic","dot")]



units=[t for t in range(27) if t%3]


def terms(q,s):
    v,a,b,c=q
    x,y,z=s
    P=x*y*z
    B=(b*c*x*x-v*v*y*z,a*c*y*y-v*v*x*z,a*b*z*z-v*v*x*y)
    A=(a*y*z-v*x*x,b*x*z-v*y*y,c*x*y-v*z*z)
    T=c*x**3*y**3+b*x**3*z**3+a*y**3*z**3-3*v*P*P
    return dot(B,s),B,A,T


def reduced(q,s,p):
    m=det(q)
    assert vp(p,m)==4
    M=m//p**4
    if q[0]%p:
        g,B,A,T=terms(q,s)
        if g%(p*p):
            return False
        D=(g//(p*p))**2-4*M*T
        return D%(p*p)!=0 and (D%p!=0 or all(y%p for y in A))
    if all(i%p==0 for i in q):
        g,B,A,T=terms(tuple(i//p for i in q),s)
        return g%p==0 and T%p!=0 and all(y%p for y in A)
    return False


def basic(q,s,p):
    return core(q,tuple(p*p*x for x in s),p)


def mult(s,u,L):
    return tuple(x*u%L for x in s)


def accepted(q):
    pts=set()
    for s in product(range(27),repeat=3):
        val=basic(q,s,3)
        assert val==reduced(q,s,3),(q,s)
        if val:
            pts.add(s)
    return pts


def transform(q,pts):
    # Count the nonzero classes by the order of divisibility of their frequency.
    reps=set()
    for s in pts:
        assert any(x%3 for x in s),s
        i=next(x for x in s if x%3)
        reps.add(mult(s,pow(i,-1,27),27))
    assert {mult(s,u,27) for s in reps for u in units}==pts
    counts=Counter()
    seen=set()
    support=Counter()
    for w in product(range(27),repeat=3):
        if w in seen:
            continue
        orbit={mult(w,u,27) for u in units}
        assert not seen.intersection(orbit)
        seen.update(orbit)
        dots=[dot(s,w) for s in reps]
        value=27*sum(i%27==0 for i in dots)-9*sum(i%9==0 for i in dots)
        counts[value]+=len(orbit)
        if value:
            assert all(cubic(q,r)%81==0 for r in orbit),(q,w,value)
            support[27//len(orbit) if len(orbit)==1 else 18//len(orbit)]+=len(orbit)
    assert len(seen)==27**3
    assert sum(t*t*k for t,k in counts.items())==27**3*len(pts)
    assert sum(t*k for t,k in counts.items())==0
    return dict(points=len(pts),orbits=len(reps),values=dict(counts),support=dict(support))


def tables():
    result=[]
    for b in (1,2,4):
        for M in (1,2,4,5,7,8):
            c=(1+81*M)*pow(b,-1,729)%729
            q=(1,1,b,c)
            assert det(q)//81%9==M
            pts=accepted(q)
            result.append(dict(q=q,M=M,fibers=fibers(q,pts),**check_table(b,M,transform(q,pts))))
    q=(3,3,3,12)
    result.append(dict(q=q,M=1,**check_table(1,1,transform(q,accepted(q)))))
    return result

def normal(v,mod):
    u=next(x for x in v if x%3)
    return mult(v,pow(u,-1,mod),mod)


def fibers(q,pts):
    # Check whole cosets. No need to hypothesize independence of two restrictions.
    stats=Counter()
    seen=set()
    cache={}
    for s in sorted(pts):
        if s in seen:
            continue
        g,L,A,T=terms(q,s)
        assert g%9==0
        if any(x%3 for x in L):
            form=normal(L,9)
            if form not in cache:
                cache[form]=[h for h in product(range(9),repeat=3) if dot(h,form)%9==0]
            coset={tuple((x+3*y)%27 for x,y in zip(s,h)) for h in cache[form]}
            assert len(coset)==81
            for z in coset:
                gg,B,_,tt=terms(q,z)
                assert normal(B,9)==form and (g-gg)%81==0 and (T-tt)%9==0
            stats["normal"]+=1
        else:
            coset={tuple((x+9*y)%27 for x,y in zip(s,h)) for h in product(range(3),repeat=3)}
            assert len(coset)==27
            stats["singular"]+=1
        assert coset<=pts and not coset.intersection(seen)
        seen.update(coset)
    assert seen==pts
    return dict(stats)


def check_table(b,M,t):
    if b!=1:
        expected={0:19656,1458:9,-729:18}
    elif M%3==1:
        expected={0:19674,4374:3,-2187:6}
    else:
        expected={0:19440,3402:3,-1701:6,243:108,-243:120,486:6}
    assert t["values"]==expected
    return t


def chart_checks():
    units729=[x for x in range(729) if x%3]
    roots={}
    for b in (1,2,4):
        for x in units729:
            k=b*x**3%729
            if k in roots:
                assert roots[k][0]==b
            roots[k]=b,x
    assert len(roots)==len(units729)
    rng=Random(49173)
    total=0
    for v in units729:
        for _ in range(100):
            a,b=rng.choices(units729,k=2)
            M=rng.choice((1,2,4,5,7,8))
            c=(v**3+81*M)*pow(a*b,-1,729)%729
            q=(v,a,b,c)
            beta,j=roots[b*pow(a,-1,729)%729]
            k=v*pow(a*j,-1,729)%729
            d=(1+81*(M*pow(v,-3,9)%9))*pow(beta,-1,729)%729
            qp=(1,1,beta,d)
            assert (det(q)-v**3*det(qp))%729==0
            s=tuple(rng.randrange(27) for i in range(3))
            z=(s[0],j*s[1]%27,k*s[2]%27)
            assert basic(q,z,3)==basic(qp,s,3)
            assert (v*cubic(qp,z)-j*k*cubic(q,s))%81==0
            total+=1
    return total


def other_primes():
    rng=Random(877)
    report={}
    for p in (3,5,7,11,13):
        count=Counter()
        for _ in range(320):
            # Exponents of a,b,c below are exact.
            units=[x for x in range(1,2*p) if x%p]
            def unit():
                return rng.choice(units)
            m=p**4
            a,b,c=unit(),unit(),unit()
            v=unit()
            for q in ((1,1,1,1+m*unit()),(p*v,p*a,p*b,p*c),
                      (p*v,a,p*b,p*p*c),(p*v,a,b,p**3*c),
                      (p*p*v,a,p**2*b,p**2*c),(p*p*v,a,p*b,p**3*c),
                      (p*p*v,a,b,p**4*c),(p,p,p,p+p*p*unit())):
                if not det(q) or vp(p,det(q))!=4:
                    continue
                for s in [(1,1,1),(0,1,-1),tuple(rng.randrange(p**4) for _ in range(3))]:
                    good=basic(q,s,p)
                    assert good==reduced(q,s,p),(q,s)
                    count["tests"]+=1
                    if good:
                        count["passed"]+=1
                        core(q,tuple(p*p*x for x in s),p,True)
                        if p>=5 and q[0]%p:
                            g,L,A,T=terms(q,s)
                            assert g%(p*p)==0
                            assert all((q[i+1]*L[i]**2-q[0]*L[(i+1)%3]*L[(i+2)%3])%(p*p)==0
                                       for i in range(3))
                            l=rng.randrange(p*p)
                            w=tuple(l*x+p*p*rng.randrange(p*p) for x in L)
                            if any(x%p for x in L):
                                assert cubic(q,w)%m==0
                                count["normal"]+=1
                        elif q[0]%p==0:
                            count["scaled"]+=1
        report[p]=dict(count)
    return report


def main():
    t=tables()
    other=other_primes()
    print(json.dumps(dict(tables=t,full_frequencies=len(t)*27**3,chart_checks=chart_checks(),
                          other_inputs=other,direct_comparisons=sum(r["tests"] for r in other.values())),
                     sort_keys=True,indent=2))


if __name__=="__main__":
    main()
