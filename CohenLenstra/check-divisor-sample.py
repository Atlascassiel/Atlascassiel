"""A finite arithmetic test of last-digit cancellation in the divisor search."""
import hashlib
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
from math import prod,gcd,isqrt
from pathlib import Path
import runpy,json


def dependency(name,expected):
    src=Path(__file__).with_name(name)
    assert hashlib.sha256(src.read_bytes().replace(b"\r\n",b"\n")).hexdigest()==expected
    return runpy.run_path(str(src))


core=dependency("check-ternary-mark.py","9e07c6d57fb0e38f906ec0dcb22967e8ce88fa36cc07929dda83bc3963dd58f0")["full_test"]
old=dependency("check-divisor-characters.py","ed48d32dfc8b73d45f83c7cbefe541831b46bc5530fd49c4b892186a282410c0")
primes,expand=old["primes"],old["expand"]


@lru_cache(None)
def small(p,q,w):
    d={2:4,3:3,5:25}[p]
    x,y,z=w
    total=0
    for a,b,c in product(range(d),repeat=3):
        if core(q,(a,b,c),p):
            n=a*x+b*y+c*z
            total+=d*int(n%d==0)-(d//p)*int(n%(d//p)==0)
    assert total%(d-d//p)==0
    return total//(d-d//p)


def direct_lines(p,q,w):
    v,a,b,c=q
    x,y,z=w
    assert gcd(p,v*a*b*c)==1
    # Solve for k=v/(a*l) and check the third row and perpendicularity.
    count=0
    for l in range(1,p):
        if (a*l**3-b)%p:
            continue
        k=v*pow(a*l,-1,p)%p
        assert (a*k**3-c)%p==0
        count+=int((x+l*y+k*z)%p==0)
    return count


def study():
    stats=Counter()
    sizes=Counter()
    sample={}
    vals=[i for i in range(-7,8) if i%5]
    for v,a,b in product((1,3,5,7),(-3,-2,-1,1,2,3),(-3,-2,-1,1,2,3)):
        M=a*b
        for x,y,z in product(vals,repeat=3):
            if z<0:
                continue
            base=(v,a,b,x,y,z)
            F=M*(a*x**3+b*y**3-3*v*x*y*z)+v**3*z**3
            if not F:
                continue
            stats["bases"]+=1
            groups=defaultdict(list)
            for r,mult in expand(base,F).items():
                if r==1 or not mult:
                    continue
                for s in (-1,1):
                    c,rem=divmod(s*r+v**3,M)
                    if not c or rem:
                        continue
                    C=a*x**3+b*y**3+c*z**3-3*v*x*y*z
                    d,rem=divmod(C,s*r)
                    assert not rem and F==s*r*(M*d-z**3)
                    if not d or d%5:
                        continue
                    q=(v,a,b,c)
                    w=(x,y,z)
                    two=small(2,tuple(i%16 for i in q),tuple(i%4 for i in w))
                    three=small(3,tuple(i%9 for i in q),tuple(i%3 for i in w))
                    if not two*three:
                        continue
                    five=25*(1-5*int(d%25==0))
                    assert F%5 and (F//(s*r)+z**3)%(5*M)==0
                    assert five==25*(1-5*int((F//(s*r)+z**3)%(25*M)==0))
                    stats["rows"]+=1
                    stats["negative_five" if five<0 else "positive_five"]+=1
                    step=180*abs(M)
                    groups[(s,r%step)].append((r,c,d,two,three,five,mult))
            for (s,res),rows in groups.items():
                sizes[len(rows)]+=1
                assert len(set((row[3],row[4]) for row in rows))==1
                signs=set(row[5] for row in rows)
                net=sum(five*mu for r,c,d,two,three,five,mu in rows)
                stats["zero_weighted_five"]+=int(not net)
                stats["mixed"]+=int(len(signs)>1)
                stats["distinct_digits"]+=int(len(set(row[0]%(900*abs(M)) for row in rows))>1)
                label="mixed" if len(signs)>1 else "positive" if net>0 else "negative"
                score=max(max(abs(row[1]),abs(row[2])) for row in rows)
                if label not in sample or score<sample[label]["score"]:
                    sample[label]=dict(base=base,s=s,F=F,res=res,rows=sorted(rows),score=score,net=net)
    for example in sample.values():
        v,a,b,x,y,z=example["base"]
        F,s=example["F"],example["s"]
        M=a*b
        w=(x,y,z)
        for r,c,d,two,three,five,mu in example["rows"]:
            q=(v,a,b,c)
            assert small(5,q,w)==five
            assert prod(direct_lines(p,q,w) for p in primes(r))==mu
        lifts=[]
        for j in range(5):
            r=example["res"]+180*abs(M)*j
            c=(s*r+v**3)//M
            q=(v,a,b,c)
            assert small(2,q,w)==two and small(3,q,w)==three
            lifts.append(small(5,q,w))
        assert sorted(lifts)==[-100,25,25,25,25]
        example["full_lifts"]=lifts
        all_divisors={r for i in range(1,isqrt(abs(F))+1) if F%i==0 for r in (i,abs(F)//i)}
        selected=[r for r in all_divisors if gcd(r,30*v*M)==1 and prod(primes(r))==r]
        assert set(selected)==set(expand(example["base"],F))
    return dict(stats=dict(stats),sizes=dict(sizes),examples=sample)



def mixed_pair():
    v,a,b,x,y,z=base=(1,1,2,-19,21,9)
    s=1
    M=a*b
    w=(x,y,z)
    F=M*(a*x**3+b*y**3-3*v*x*y*z)+v**3*z**3
    assert F==45601==31*1471
    divisors=sorted({r for i in range(1,isqrt(F)+1) if F%i==0 for r in (i,F//i)})
    assert divisors==[1,31,1471,45601]
    mu=expand(base,F)
    assert sorted(mu)==divisors
    step=180*M
    allowed=[r for r in divisors if r%step==31]
    assert allowed==[31,1471]
    rows=[]
    for j in range(5):
        r=31+step*j
        c=(r+v**3)//M
        q=(v,a,b,c)
        C=a*x**3+b*y**3+c*z**3-3*v*x*y*z
        assert M*c-v**3==s*r
        assert F==M*C-s*r*z**3
        values=[small(p,q,w) for p in (2,3,5)]
        assert values==[-4,3,-100 if j==0 else 25]
        row=dict(r=r,c=c,C=C,values=values,divides=F%r==0)
        if r in allowed:
            assert C%r==0
            d=C//r
            h=F//r
            assert h==M*d-z**3 and (h+z**3)%(M*5)==0
            mult=prod(direct_lines(p,q,w) for p in primes(r))
            assert mult==mu[r]==1
            assert values[-1]==25*(1-5*int(d%25==0))
            row.update(d=d,complement=h,multiplicity=mult,raw=prod(values)*mult)
        rows.append(row)
    assert sum(prod(r["values"]) for r in rows)==0
    raw=sum(r.get("raw",0) for r in rows)
    assert raw==900
    from fractions import Fraction
    weighted=sum(Fraction(r.get("raw",0),r["r"]**2) for r in rows)
    assert weighted>0
    return dict(base=base,s=s,F=F,divisors=divisors,period=5*step,rows=rows,
                raw=raw,with_inverse_squares=str(weighted))


if __name__=="__main__":
    print(json.dumps(dict(box=study(),pair=mixed_pair()),sort_keys=True,indent=2))
