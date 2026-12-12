"""TernaryMark.md. Run python -I -B check-ternary-mark.py. No packages required."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json


def determinant(q):
    v,a,b,c=q
    return a*b*c-v**3


def core(q,n,d):
    """Direct core at 3. d=3^e. Unit parts of denominators do not affect the tests."""
    v,a,b,c=q
    x,y,z=n
    m=a*b*c-v**3
    assert m%d==0 and m%(3*d)
    nums=(a*y*z-v*x*x,b*x*z-v*y*y,c*x*y-v*z*z)
    if any(t%d for t in nums):
        return False
    S=x**3*b*c+y**3*a*c+z**3*a*b
    T=x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
    P=x*y*z
    F=S*S-6*v*v*P*S-4*m*T+3*v*P**2*(4*a*b*c-v**3)
    if F%d**4 or F%(9*d**4)==0:
        return False
    ram=(F%(3*d**4)==0)
    for qi,Ai in zip((a,b,c),nums):
        if Ai%(3*d)==0 and ((qi%3==0)!=ram or ram and Ai%(9*d)==0):
            return False
    return True


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def ramanujan(m,z):
    return m*int(z%m==0)-(m//3)*int(z%(m//3)==0)


def root_list(q,d):
    v,a,b,c=q
    return [l for l in range(d) if (a*l**3-b)%d==0]


def unit(q,d,l):
    v,a,b,c=q
    L=3*d
    k=v*pow(a*l,-1,L)%L
    assert (a*k**3-c)%d==0
    A=v*pow(determinant(q)//d,-1,3)%3
    t=((b*pow(l,-3,L)*l*k-v)//d)*pow(determinant(q)//d,-1,3)%3
    rho=A if t==2 else 0
    pts=[(1,l+d*i,(k+d*j)%L) for i,j in product(range(3),repeat=2) if (l*i+k*j-rho)%3]
    return (l,k,t,rho),pts


def shared(q):
    v,a,b,c=q
    assert v%3==a%3==0 and a%9 and b*c%3
    V,A=v//3,a//3
    L=1 if (c-b)%3==0 else -1
    M=A*b*c-9*V**3
    C=(c*L**3-b)//3
    S=c*L**3+b
    x0=(V+C*C*pow(A*L,-1,3))*pow(b,-1,3)%3
    if C%3:
        G=b*c*x0**3-3*V*V*x0*L
        B=A*A*C*C+4*A*V**3*L**3+2*A*S*G-4*M*(x0**3*S-3*V*(x0*L)**2)
        assert B%3==0
        missed=[-B//3*pow(2*A*A*C*c,-1,3)%3]
    else:
        missed=[0,1,2]
    pts=[(3*x,(L+3*h)%9,1) for x,h in product(range(3),repeat=2) if x!=x0 or h not in missed]
    return (L,x0,missed),pts


def sorted_input(q):
    if q[0]%3:
        return q,(0,1,2)
    order=tuple(sorted(range(3),key=lambda i:q[i+1]%3!=0))
    return (q[0],)+tuple(q[i+1] for i in order),order


def e1(q):
    sorted_q,order=sorted_input(q)
    if q[0]%3:
        l,=root_list(q,3)
        record,pts=unit(q,3,l)
        kind="unit"
    else:
        record,p=shared(sorted_q)
        pts=[tuple(v[order.index(j)] for j in range(3)) for v in p]
        kind="shared"+str(len(record[2]))
    return kind,order,record,pts


def expand(pts,L):
    return {tuple(t*x%L for x in n) for n in pts for t in range(L) if t%3}


def e1_census():
    counts=Counter()
    examples={}
    for v,a,b,c in product(range(9),repeat=4):
        q=(v,a,b,c)
        if determinant(q)%9 not in (3,6):
            continue
        kind,order,record,pts=e1(q)
        expected=expand(pts,9)
        exact={n for n in product(range(9),repeat=3) if core(q,n,3)}
        assert len(expected)==(48 if kind=="shared1" else 36)
        assert exact==expected,(q,kind,record,len(exact),list(exact^expected)[:3])
        examples.setdefault(kind,dict(q=q,order=order,record=record,directions=pts))
        counts[kind]+=1
    return dict(classes=dict(counts),tests=729*sum(counts.values()),examples=examples)


def all_primary():
    stats=Counter()
    unique=set()
    for q in product(range(27),repeat=4):
        if determinant(q)%9 not in (3,6):
            continue
        kind,order,record,pts=e1(q)
        stats[kind]+=1
        p=order
        if q[0]%3:
            v,a,b,c=q
            l,=root_list(q,3)
            k=v*pow(a*l,-1,3)%3
            u=(1,l,k)
        else:
            u=tuple((0,record[0],1)[p.index(j)] for j in range(3))
        candidates=[tuple((t*x+3*y)%9 for x,y in zip(u,h))
                    for t in (1,2) for h in product(range(3),repeat=3)]
        accepted={n for n in candidates if core(q,n,3)}
        assert accepted==expand(pts,9),(q,pts,record)
        stats["checked_preimages"]+=len(candidates)
        unique.add(tuple(sorted(pts)))
    stats["distinct_tables"]=len(unique)
    return dict(stats)


def unit_transform(d,record,w):
    l,k,t,rho=record
    h=w[0]+l*w[1]+k*w[2]
    j=w[0]%3
    if all(x%3==0 for x in w):
        return 6*ramanujan(3*d,h)
    if j and (w[1]-j*l)%3==(w[2]-j*k)%3==0:
        return -3*ramanujan(3*d,h+d*j*rho)
    return 0


def shared_transform(record,w):
    l,x0,missed=record
    B=l*w[1]+w[2]
    total=9*ramanujan(9,B) if all(x%3==0 for x in w) else 0
    return total-sum(ramanujan(9,B+3*(x0*w[0]+h*w[1])) for h in missed)


def e1_spectrum():
    checked={}
    for q in product(range(9),repeat=4):
        if determinant(q)%9 not in (3,6):
            continue
        kind,order,record,pts=e1(q)
        key=tuple(sorted(pts))
        if key in checked:
            continue
        pts=expand(pts,9)
        hist=Counter()
        for w in product(range(9),repeat=3):
            # Exact sum over ninth roots by the projection of all accepted n.
            vals=Counter((i*w[0]+j*w[1]+k*w[2])%9 for i,j,k in pts)
            assert all(vals[x]==vals[1] for x in (2,4,5,7,8)) and vals[3]==vals[6]
            value=vals[0]-vals[3]
            if kind=="unit":
                formula=unit_transform(3,record,w)
            else:
                formula=shared_transform(record,tuple(w[i] for i in order))
            assert formula==value,(q,record,w,value,formula)
            hist[value]+=1
        checked[key]=kind,tuple(sorted(hist.items()))
    by_type=Counter(checked.values())
    return dict(distinct=len(checked),frequencies=729*len(checked),
                spectra=[dict(kind=t,number=n,histogram=list(h)) for (t,h),n in sorted(by_type.items())])


def combined(q,d,record,w):
    l,k,t,_=record
    s=d//3
    A=q[0]*pow(determinant(q)//d,-1,3)%3
    h=w[0]+l*w[1]+k*w[2]
    j=w[0]%3
    if not any(x%3 for x in w):
        return 18*ramanujan(3*d,h) if ((l*w[1]-k*w[2])//3)%3==0 else 0
    if not j or (w[1]-j*l)%3 or (w[2]-j*k)%3 or h%d:
        return 0
    beta=(l*w[1]-k*w[2])//3
    zeros=sum((h//d+i*beta+(s//3)*j*i*i+j*A*((t-A*i)%3==2))%3==0 for i in range(3))
    return 9*d*(1-zeros)


def branch_tests():
    stats=Counter()
    examples={}
    for e in (2,3,4,5,6):
        d=3**e
        L=3*d
        for a,l,v in [(1,1,1),(-2,2,-1),(5,4,2)]:
            for delta in (0,1,2):
                b=a*l**3+d*delta
                for M in (1,2):
                    c=(v**3+d*M)*pow(a*b,-1,L)%L
                    q=(v,a,b,c)
                    roots=root_list(q,d)
                    assert len(roots)==3
                    records=[]
                    pts=[]
                    for root in roots:
                        rec,p=unit(q,d,root)
                        records.append(rec)
                        pts.extend(p)
                    stats["tuples"]+=1
                    assert len(set(pts))==18 and all(core(q,x,d) for x in pts)
                    if e<=3:
                        direct={(1,y,z) for y,z in product(range(L),repeat=2) if core(q,(1,y,z),d)}
                        assert direct==set(pts)
                        stats["projective_tests"]+=L*L
                    l0,k0,_,_=records[0]
                    for y,z,j in product(range(9),range(9),range(3)):
                        x=(d*j-l0*y-k0*z)%L
                        for off in (0,1,d//3):
                            w=(x+off,y,z)
                            val=sum(ramanujan(L,dot(w,n)) for n in pts)
                            assert val==sum(unit_transform(d,u,w) for u in records)
                            assert val==combined(q,d,records[0],w),(q,w,records,val,combined(q,d,records[0],w))
                            stats["branch_checks"]+=1
                            if x%3 and not off and (y-x*l0)%3==(z-x*k0)%3==0:
                                if e>2:
                                    assert val in (-9*d,0,9*d)
                                examples.setdefault((e,val//(9*d)),dict(q=q,w=w,value=val))
    return dict(counts=dict(stats),examples=[examples[k] for k in sorted(examples) if k[0]<=3])


def vp(p,n):
    assert n
    j=0
    while n%p==0:
        n//=p
        j+=1
    return j


def full_test(q,n,p,trace=False):
    """Use the unreduced integer numerators, with the original prime-two rule."""
    v,a,b,c=q
    x,y,z=n
    m=determinant(q)
    d=p**vp(p,m)
    A=(a*y*z-v*x*x,b*x*z-v*y*y,c*x*y-v*z*z)
    if any(h%d for h in A):
        return False
    N=x*y*z
    S=x**3*b*c+y**3*a*c+z**3*a*b
    T=x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
    F=S*S-6*v*v*N*S-4*m*T+3*v*N*N*(4*a*b*c-v**3)
    if F%d**4:
        return False
    D=F//d**4
    if p==2:
        if D%4!=1 and D%16 not in (8,12):
            return False
    elif D%(p*p)==0:
        return False
    for r,h in zip(q[1:],A):
        if (h//d)%p==0 and ((r%p==0)!=(D%p==0) or (D%p==0 and h%(d*p*p)==0)):
            return False
    if trace:
        g=S-3*v*v*N
        G=Fraction(g,m)
        Y=[Fraction(t,m) for t in A]
        w=[Fraction(r*g-2*m*i**3,m*m) for r,i in zip(q[1:],n)]
        u=Fraction(v*g-2*m*N,m*m)
        exactD=Fraction(F,m**4)
        s=p**min(vp(p,r) for r in q if r)
        assert all(t.denominator%p for t in [G,u,*w])
        assert all(i%s==0 for i in n)
        assert G==b*c*w[0]+a*c*w[1]+a*b*w[2]-3*v*v*u
        for i in range(3):
            j,l=(i+1)%3,(i+2)%3
            B=Fraction(q[j+1]*q[l+1]*n[i]**2-v*v*n[j]*n[l],m)
            assert B.denominator%p and B.numerator%s==0
            assert 2*B*B==n[i]*(q[l+1]*w[j]+q[j+1]*w[l])+2*v*v*Y[j]*Y[l]
            assert w[i]**2-4*Y[i]**3==q[i+1]**2*exactD
    return True


def period_tests():
    from random import Random
    rng=Random(614033)
    stats={}
    witnesses={}
    for p in (2,3,5,7,11):
        counts=Counter()
        def test(q,n):
            m=determinant(q)
            if not m:
                return
            e=vp(p,m)
            L=p**(e+(1 if p==3 else 2))
            good=full_test(q,n,p,True)
            counts["points"]+=1
            if good:
                counts["accepted"]+=1
                counts["highest_e"]=max(counts["highest_e"],e)
                counts["common_primary"]+=int(all(t%p==0 for t in q))
                counts["nonprimitive"]+=int(all(t%p==0 for t in n))
                counts["positive_e"]+=int(e>0)
                counts["shared_v"]+=int(e>0 and q[0]%p==0)
                counts["shared_higher"]+=int(e>1 and q[0]%p==0)
            for step in ((1,0,0),(0,-1,0),(0,0,1),(-3,2,1)):
                nn=tuple(t+L*h for t,h in zip(n,step))
                assert full_test(q,nn,p)==good,(p,q,n,nn,good)
                counts["moves"]+=1
                k=str(p)
                if good and k not in witnesses and not full_test(q,tuple(t+L//p*h for t,h in zip(n,step)),p):
                    witnesses[k]=dict(q=q,n=n,step=step,period=L)
        for _ in range(4200):
            q=tuple(rng.randrange(-16,17) for _ in range(4))
            n=tuple(rng.randrange(-20,21) for _ in range(3))
            test(q,n)
        for e in range(1,9):
            d=p**e
            for y,z in product(range(p),repeat=2):
                test((1,1,1,1+d),(1,1+d*y,1+d*z))
                test((p,d,1,1),(d*y,1+p*z,1))
        for k in (1,2,3):
            s=p**k
            if p!=2:
                test((s**4*p**3,s*((1-s*s)//4),s,s),(s,s,s))
            for _ in range(1400):
                q=tuple(s*rng.randrange(-7,8) for _ in range(4))
                n=tuple(s*rng.randrange(-8,9) for _ in range(3))
                test(q,n)
        for q,n in [((1,1,1,5),(2,2,8)),((1,1,3,3),(4,8,8)),
                    ((3,3,1,1),(0,1,1)),((3,9,1,1),(0,1,1))]:
            test(q,n)
        stats[str(p)]=dict(counts)
    return dict(primes=stats,shorter_failures=witnesses)


def cubic(q,w):
    v,a,b,c=q
    x,y,z=w
    return a*x**3+b*y**3+c*z**3-3*v*x*y*z


def local_groups():
    from itertools import combinations_with_replacement
    result={}
    for p in (3,5):
        stats=Counter()
        scale=p if p==3 else p*p
        if p==3:
            inputs=((v,a,b,c) for v in range(27)
                    for a,b,c in combinations_with_replacement(range(27),3)
                    if (a*b*c-v**3)%27 in (9,18))
        else:
            inputs=[(1,1,1,26),(2,1,1,33),(5,5,5,1),(5,25,1,1)]
        lifts=list(product(range(p),repeat=3))
        seen=set()
        for q in inputs:
            v,a,b,c=q
            assert vp(p,determinant(q))==2
            stats["inputs"]+=1
            for x,y,z in product(range(scale),repeat=3):
                g=b*c*x**3+a*c*y**3+a*b*z**3-3*v*v*x*y*z
                if g%p:
                    continue
                L=((b*c*x*x-v*v*y*z)%p,(a*c*y*y-v*v*x*z)%p,(a*b*z*z-v*v*x*y)%p)
                partition={}
                for i,j,k in lifts:
                    n=(p*(x+scale*i),p*(y+scale*j),p*(z+scale*k))
                    value=full_test(q,n,p)
                    t=(L[0]*i+L[1]*j+L[2]*k)%p
                    assert partition.setdefault(t,value)==value,(q,n,L)
                stats["groups"]+=1
                stats["values"]+=p**3
                if not any(partition.values()):
                    continue
                stats["nonempty"]+=1
                stats["nonconstant"]+=int(not all(partition.values()))
                key=(v%(p*p),a%(p*p),b%(p*p),c%(p*p),L)
                if key not in seen:
                    seen.add(key)
                    for t in range(p):
                        W=tuple(t*u%p for u in L)
                        for h in lifts:
                            w=tuple(u+p*i for u,i in zip(W,h))
                            assert cubic(q,w)%(p*p)==0,(q,n,L,w)
                            stats["frequency_lifts"]+=1
        result[str(p)]=dict(stats)
    q=(1,1,1,10)
    n=(0,3,6)
    w=(1,0,0)
    assert full_test(q,n,3) and dot(n,w)==0 and cubic(q,w)==1
    points=[k for k in product(range(27),repeat=3) if full_test(q,k,3)]
    orbit=sum(ramanujan(27,dot(z,w)) for z in points)
    assert orbit==0
    result["example"]=dict(q=q,n=n,w=w,cubic=1,accepted=len(points),transform=0)
    return result


def sharp():
    stats=Counter()
    for e in range(1,10):
        d=3**e
        q=(1,1,1,1+d)
        assert not full_test(q,(1,1,1),3) and full_test(q,(1,1,1+d),3)
        stats["at_3"]+=1
        for p in (5,7,11,13,17,19,23,29,31):
            d=p**e
            q=(1,1,1,1+d)
            def second(t):
                return t*(1+d*t)**2-4*(1-2*t-d*t*t)
            i=4*pow(9,-1,p)%p
            excluded=[i+p*k for k in range(p) if second(i+p*k)%(p*p)==0]
            t,=excluded
            assert not full_test(q,(1,1,1+d*t),p)
            assert full_test(q,(1,1,1+d*(t+p)),p)
            stats["above_3"]+=1
    return dict(stats)


def mass():
    a0=0
    for q in product(range(9),repeat=4):
        if determinant(q)%3:
            a0+=sum(core(q,n,1) for n in product(range(3),repeat=3))
    a1=sum(len(expand(e1(q)[3],9)) for q in product(range(9),repeat=4)
           if determinant(q)%9 in (3,6))
    assert a0==77760 and a1==44064
    total=Fraction(8,9)**4
    contributions=[Fraction(a0,9**4*27),Fraction(9*a1,9**7),Fraction(64,729)*Fraction(1,6)]
    assert sum(contributions)/total==Fraction(55,64)
    return dict(scaled_by_6561=[int(q*6561) for q in contributions],
                total_from_local_integral=str(total),covered=str(sum(contributions)/total))


if __name__=="__main__":
    print(json.dumps(dict(periods=period_tests(),minimum=sharp(),support=local_groups(),
          e1=e1_census(),all_primary=all_primary(),spectra=e1_spectrum(),
          three_lines=branch_tests(),mass=mass()),sort_keys=True,indent=2))
