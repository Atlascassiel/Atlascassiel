"""PairedGrids.md. Run next to the earlier verified check-shifted-counts.py."""
import hashlib
import json
import runpy
from collections import Counter
from math import gcd
from pathlib import Path


source=Path(__file__).with_name("check-shifted-counts.py")
if hashlib.sha256(source.read_bytes().replace(b"\r\n",b"\n")).hexdigest()!="bb5396280af15139e71f6670d711c4d90ad7636fd4b70fbf8e7524f6f2a68ddb":
    raise ValueError("Expected check-shifted-counts.py from 01243cc.")
prev=runpy.run_path(str(source))


def pairs(p):
    for i in range(p):
        for j in range(1,p):
            k=j+int(i+j>=p)
            assert 1<=k<=p and i+k!=p
            assert (k if i+k<p else k-1)==j
            a=i*p+j
            b=i*(p+1)+k
            assert p*b-(p+1)*a==p*int(i+j>=p)-j
            yield a,b


def pairing_check():
    n=0
    for p in range(2,151):
        row=list(pairs(p))
        aa=[a for a in range(p*p) if a%p]
        bb=[b for b in range(p*(p+1)) if b%p and b%(p+1)]
        assert row==list(zip(aa,bb)) and len(row)==p*(p-1)
        assert all(0<abs(p*b-(p+1)*a)<p for a,b in row)
        n+=len(row)
    return n

def repeats():
    records=[]
    for Q,J in [(16,1),(64,3),(128,5),(512,8)]:
        counts=Counter((h//gcd(h,P),P//gcd(h,P)) for P in range(Q,2*Q)
                       for h in range(J+1,P-J))
        for (a,d),n in counts.items():
            first=max((Q+d-1)//d,J//min(a,d-a)+1)
            assert n==max(0,(2*Q-1)//d-first+1)
        records.append([Q,J,sum(counts.values()),len(counts),counts[1,2],
                        sum(v for v in counts.values() if v>1)])
    return records


def multiplier(p,z):
    return 1+p*(p+1)*(z%(p*(p+1))==0)-p*p*(z%(p*p)==0)-(p+1)*(z%(p+1)==0)


def direct_test(q,r,lines,p,J):
    # Compare sums on both grids independently, in the prime field for each grid.
    mean,spec=prev['spectrum'](q,r,lines,J)
    for size,column in [(p*p,0),(p*(p+1),1)]:
        prime=prev['waves'](r,size,J)[0]
        values=prev['direct'](q,r,lines,J,size)
        actual=sum(values[pair[column]] for pair in pairs(p))
        def weight(z):
            t=size*(z%size==0)-p*(z%p==0)
            if column:
                t+=1-(p+1)*(z%(p+1)==0)
            return t
        estimate=mean*p*(p-1)+sum(u*weight(z) for z,u in spec.items())
        assert (estimate-actual)%prime==0

def check():
    stats=Counter()
    examples={}
    J=3
    for q,r,lines in prev['data']():
        stats['primary']+=1
        for p in (2,3,4,5,7):
            direct_test(q,r,lines,p,J)
            stats['direct_grid_checks']+=2
            differences=[]
            for line in lines:
                M,spec=prev['spectrum'](q,r,[line],J)
                error=sum(spec.values())
                total=sum(u*multiplier(p,z) for z,u in spec.items())
                assert multiplier(p,0)==0
                safe=all(z%(p+1) and z%(p*p) for z in spec)
                if safe:
                    assert total==error
                    stats['safe']+=1
                if total!=error:
                    stats['correction_needed']+=1
                entry=dict(q=q,r=r,line=line,p=p,mean=M,spectrum=spec,
                           error=error,difference=total)
                if error and safe:
                    examples.setdefault('exact',entry)
                if error and total!=error and 0 not in spec:
                    examples.setdefault('altered',entry)
                if error and total!=error and 0 in spec:
                    examples.setdefault('constant_third_coordinate',entry)
                assert error+M>=0
                for cap in (M,2*M,3*M+1):
                    assert error-max(-cap,min(cap,error))==max(0,error-cap)
                    stats['cap_tests']+=1
                differences.append(total)
                stats['pattern_grid_pairs']+=1
            cap=128
            clipped=sum(max(-cap,min(cap,d)) for d in differences)
            combined=max(-cap,min(cap,sum(differences)))
            if clipped!=combined:
                stats['clip_order_matters']+=1
                examples.setdefault('clip_order',dict(q=q,r=r,p=p,cap=cap,
                                    differences=differences,correct=clipped,combined=combined))
    return stats,examples

def rows():
    from fractions import Fraction as F
    def f(t):
        return 7*t**3-5*t**2+11*t-3
    def integral(t):
        return 7*t**4/4-5*t**3/3+11*t**2/2-3*t
    def df(t):
        return 21*t**2-10*t+11
    count=0
    for p in range(2,26):
        disp=Counter()
        values=Counter()
        for a,b in pairs(p):
            x,y=F(a,p*p),F(b,p*(p+1))
            disp[a//p]+=y-x
            values[a//p]+=f(y)-f(x)
        for i in range(p):
            assert disp[i]==F(2*i-p+1,2*p*(p+1))
            x,y=F(i,p),F(i+1,p)
            step=F(1,p*(p+1))-F(1,p*p)
            assert values[i]==p*(integral(y)-integral(x))-f(F(i+1,p+1))+step*(df(y)-df(x))/12
            count+=1
    return count


def midpoint():
    from fractions import Fraction as F
    def f(t):
        return 7*t**3-5*t**2+11*t-3
    count=0
    for p in range(2,24):
        for a,b in pairs(p):
            s,t=F(a,p*p),F(b,p*(p+1))
            m,h=(s+t)/2,(t-s)/2
            assert f(t)-f(s)-(21*m*m-10*m+11)*(t-s)==14*h**3
            count+=1
    return count


if __name__=='__main__':
    counts,examples=check()
    print(json.dumps(dict(pairings=pairing_check(),midpoints=midpoint(),rows=rows(),
        repetitions=repeats(),grid=counts,examples=examples),indent=2,sort_keys=True))
