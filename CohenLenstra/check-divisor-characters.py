"""Exact arithmetic checks for DivisorCharacters.md. Only Python's standard library."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import gcd, prod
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
def lines(v,a,b,c,p):
    return [(l,k) for l,k in product(range(1,p),repeat=2)
            if (a*l**3-b)%p==(a*k**3-c)%p==(a*l*k-v)%p==0]


@lru_cache(None)
def phase(v,a,b,c,X,Y,Z):
    # Return 64 times the real Fourier coefficient from the original mark.
    m=a*b*c-v**3
    assert m%2
    re=im=0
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
        k=(X*x+Y*y+Z*z)%4
        re+=(1,0,-1,0)[k]
        im+=(0,1,0,-1)[k]
    assert not im
    return re


def factor(v,a,b,x,y,z,p):
    if (a*x*x-v*y*z)%p or (b*y*y-v*x*z)%p:
        return 1
    if x%p==y%p==z%p==0:
        return sum((a*l**3-b)%p==0 for l in range(p))
    return 2 if p%3==1 else 0


def expand(base,F):
    v,a,b,x,y,z=base
    D={1:1}
    for p in primes(abs(F)):
        if p<=5 or (v*a*b)%p==0:
            continue
        t=factor(*base,p)
        D.update({p*r:t*w for r,w in D.items()})
    return D


def ratio(v,a,b,c,x,y,z):
    return a*x**3+b*y**3+c*z**3-3*v*x*y*z


def sign(v,a,b,c,x,y,z,j):
    if not (a*b*c-v**3)%2 or not all(t%2 for t in (x,y,z)):
        return 0
    h=phase(*(t%4 for t in (v,a,b,c,x,y,z)))
    if sum(t%2 for t in (a,b,c))==1:
        assert j%2==0 and h==-4*(-1)**((j//2)%2)
    else:
        assert h==0
    return h//4


def compare():
    # The direct loop visits c. The second loop knows only six inputs,
    # the signed small part and the prime factors of F before recovering c.
    small=sorted({i*j for i in (1,2,3,4,5,6,9,10,12,15,18,20,25) for j in (-1,1)})
    stats=Counter()
    votes=Counter()
    examples={}
    for v in range(1,5):
        ab=[i for i in range(-4,5) if i]
        for a,b in product(ab,repeat=2):
            M=a*b
            choices=[]
            for c in range(-8,9):
                if not c:
                    continue
                for s in small:
                    r,rem=divmod(M*c-v**3,s)
                    if rem or r<=1 or gcd(r,30*v)!=1 or prod(primes(r))!=r:
                        continue
                    choices.append((c,s,r))
            if not choices:
                continue
            for x,y,z in product(range(-3,4),repeat=3):
                base=(v,a,b,x,y,z)
                F=M*(a*x**3+b*y**3-3*v*x*y*z)+v**3*z**3
                if not F:
                    continue
                stats['bases']+=1
                raw={}
                for c,s,r in choices:
                    j,rem=divmod(ratio(v,a,b,c,x,y,z),r)
                    if rem:
                        continue
                    direct=1
                    for p in primes(r):
                        n=sum((x+l*y+k*z)%p==0 for l,k in lines(v,a,b,c,p))
                        assert n==factor(*base,p)
                        direct*=n
                    raw[s,r]=(c,j,direct)
                D=expand(base,F)
                via={}
                groups=defaultdict(list)
                for r,t in D.items():
                    if r==1:
                        continue
                    for s in small:
                        c,rem=divmod(s*r+v**3,M)
                        if rem or not 0<abs(c)<=8:
                            continue
                        j,rem=divmod(F//r+s*z**3,M)
                        assert rem==0
                        via[s,r]=(c,j,t)
                        stats['tuples']+=1
                        stats['patterns']+=t
                        if not j:
                            stats['level_zero']+=1
                        if not t:
                            stats['excluded_by_lines']+=1
                        if t>1:
                            stats['multiple']+=1
                        if len(primes(r))>=2:
                            stats['composite']+=1
                        h=sign(v,a,b,c,x,y,z,j)
                        if h and t:
                            groups[s].append((r,c,j,t,h))
                            votes['positive' if h==1 else 'negative']+=t
                assert raw==via
                for s,entries in groups.items():
                    kind=('one' if len(entries)==1 else
                          'both' if len(set(e[4] for e in entries))==2 else 'same')
                    votes['groups_'+kind]+=1
                    if kind not in examples:
                        examples[kind]=[base,F,s,sorted(entries)]
    return dict(stats=stats,odd_sector=votes,examples=examples)


def bits():
    # For every chosen modulus verify the anti-invariance on every odd residue.
    # List all characters of the 2-part by their values on -1 and 5.
    stats=Counter()
    for v,a,b in product(range(4),range(-8,9),range(-8,9)):
        if not a*b:
            continue
        M=a*b
        U=4*abs(M)
        N=U&-U
        if N<8:
            continue
        h=N//4
        exps={((-1)**e*pow(5,i,N))%N:(e,i)
              for e in range(2) for i in range(h)}
        assert len(exps)==N//2 and exps[1+N//2]==(0,h//2)
        for e,i in product(range(2),range(h)):
            assert (2*i*(h//2))%(2*h)==(i%2)*h
            stats['primitive' if i%2 else 'lower']+=1
        for s in (1,-1,3,-3,5,-5):
            for x,y,z in product((1,3),repeat=3):
                def val(t):
                    c,r=divmod(s*t+v**3,M)
                    return 0 if r else phase(v,a%4,b%4,c%4,x,y,z)
                for t in range(1,U,2):
                    if gcd(t,U)!=1:
                        continue
                    u=t*(1+U//2)%U
                    assert u==(t+U//2)%U and u%N==t*(1+N//2)%N
                    ht=val(t)
                    assert ht==-val(u)
                    stats['unit_tests']+=1
                    if ht:
                        stats['nonzero_tests']+=1
    return stats


def zero_check():
    # For primitive zeros test the line formula along the ray. At multiples
    # divisible by p every root is allowed. Also check the exact divisor expansion.
    out=Counter()
    for v in range(1,5):
        co=[n for n in range(-5,6) if n]
        for a,b,c in product(co,repeat=3):
            m=a*b*c-v**3
            if not m:
                continue
            ps=[p for p in primes(abs(m)) if p>5]
            r=prod(ps)
            if r==1 or gcd(v*(m//r),r)>1:
                continue
            for x,y,z in product(range(-3,4),repeat=3):
                if gcd(x,y,z)!=1 or ratio(v,a,b,c,x,y,z):
                    continue
                out['primitive_zeros']+=1
                D={1:1}
                for p in ps:
                    L=lines(v,a,b,c,p)
                    assert sum((x+l*y+k*z)%p==0 for l,k in L)==1
                    D.update({p*d:u*(len(L)-1) for d,u in D.items()})
                for h in (1,2,7,11,13,17,19,35,91,r):
                    actual=prod(sum(h*(x+l*y+k*z)%p==0 for l,k in lines(v,a,b,c,p)) for p in ps)
                    assert actual==sum(u for d,u in D.items() if h%d==0)
                    out['ray_tests']+=1
                    if actual>1:
                        out['multiple_lines']+=1
    for p in (2,3,5,7,11,13):
        # The three coordinates are normalized by x=1.
        for y,z,b,c in product(range(p),repeat=4):
            count=0
            for v in range(p):
                a=3*v*y*z-b*y**3-c*z**3
                assert a*b*c-v**3==-v**3+3*b*c*y*z*v-b*c*(b*y**3+c*z**3)
                count+=(a*b*c-v**3)%p==0
            assert count<=3
            out['prime_fibres']+=1
    return out


def extras():
    out=[]
    # This valid congruence has F=0 and must be outside the divisor formula.
    x=y=z=91
    assert x**3+y**3+z**3-3*x*y*z==0 and ratio(1,1,1,92,x,y,z)==91**4
    for v,a,b,c,x,y,z in ((1,1,1,92,1,1,92),(1,1,1,92,7,7,644),
                          (1,1,1,92,91,91,182),(2,12,7,1,-3,2,8),(3,7,7,1,-1,-1,5)):
        m=a*b*c-v**3
        r=prod(p for p in primes(abs(m)) if p>5)
        F=a*b*(a*x**3+b*y**3-3*v*x*y*z)+v**3*z**3
        t=expand((v,a,b,x,y,z),F)[r]
        direct=prod(sum((x+l*y+k*z)%p==0 for l,k in lines(v,a,b,c,p))
                    for p in primes(r))
        assert direct==t
        out.append([v,a,b,c,x,y,z,r,t])
    return out


if __name__=='__main__':
    print(json.dumps(dict(box=compare(),digits=bits(),extra=extras(),zero=zero_check()),
                     indent=2,sort_keys=True))
