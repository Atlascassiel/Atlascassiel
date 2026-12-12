"""Exact normalized rank slices. Run with Python 3.11 or newer."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
import json


def quotient_count(p, group, target):
    """Adjoin characters of specified orders, starting with the largest order."""
    def torsion(j):
        return p**sum(min(j, a) for a in group)
    return prod(max(0, torsion(e)-p**i*torsion(e-1))
                for i,e in enumerate(sorted(target,reverse=True)))


@cache
def elementary(p, r, b):
    return prod(max(0,p**r-p**i) for i in range(b))


@cache
def normalized(p, group, target):
    t = p**len(group)
    s = quotient_count(p, group, target)
    f = elementary(p,len(group),len(target))
    u = F(s-f,t**sum(target))
    assert abs(u)<=1
    return u


@cache
def P(p, k):
    assert k>=0
    return prod((1-F(1,p**i) for i in range(1,k+1)),start=F(1))


@cache
def weight(p,j):
    return F((-1)**j,p**(j*(j-1)//2))/P(p,j)


def gaussian(p,n,k):
    if k>n:
        return F(0)
    return P(p,n)/P(p,k)/P(p,n-k)


def check_scalar():
    cases = 0
    for p,n in product((3,5,7,11),range(19)):
        running = F(0)
        for k in range(15):
            term = weight(p,k)*P(p,n)/P(p,n-k) if k<=n else 0
            running += term
            theory = F(1) if n==0 else F((-1)**k,p**(k*(k+1)//2))*gaussian(p,n-1,k)
            assert running==theory
            assert abs(running-int(n==0))<=F(1,p**(k*(k+1)//2))/P(p,k)
            cases += 1
    return cases


def reconstruct(p, mean, shift, k):
    return sum(weight(p,j)*mean(shift+j) for j in range(k+1))/P(p,shift)


def bound(p,shift,k):
    return F(1,p**(k*(k+1)//2))/P(p,k)/P(p,shift)


def check_groups():
    extensions = atoms = 0
    for p in (3,5,7):
        for r in range(7):
            for group in combinations_with_replacement(range(1,5),r):
                for target in ((),(1,),(2,),(3,),(3,2),(2,2),(4,3,2)):
                    b = len(target)
                    @cache
                    def moment(j):
                        return normalized(p,group,target+(1,)*j)
                    for j in range(7):
                        assert moment(j+1)==(1-F(p**(b+j),p**r))*moment(j)
                        extensions += 1
                    for shift in range(3):
                        atom = moment(0) if r==b+shift else 0
                        for k in (0,1,2,4,6):
                            v = reconstruct(p,moment,shift,k)
                            assert abs(v-atom)<=bound(p,shift,k)
                            if k>=r-b-shift:
                                assert v==atom
                            atoms += 1
    return dict(extension_checks=extensions,atom_checks=atoms)


def fields():
    f = Path(__file__).resolve().parent / "splitting-pattern-census.txt"
    assert sha256(f.read_bytes()).hexdigest()=="acbf3ee1637669f0add2b48b5cbfbe0f138d02633b004c47fa425058fdc3d34c"
    rows = {}
    for line in f.read_text(encoding="utf8").splitlines():
        if not line.startswith("FIELD|"):
            continue
        tag,disc,h,g = line.split("|")
        d = int(disc)
        group = tuple(literal_eval(g))
        assert -40000<=d<0 and d not in rows
        assert int(h)%(3**sum(group))==0 and int(h)%(3**(sum(group)+1))
        assert all(e>=1 for e in group)
        rows[d] = group
    assert len(rows)==12160
    return rows


def display(value):
    return dict(exact=str(value),decimal=format(float(value),".10f"))


def actual(rows,X):
    counts = Counter(g for d,g in rows.items() if -d<=X)
    rmax = max(map(len,counts))
    N = counts.total()
    @cache
    def mean(j):
        return sum(n*normalized(3,g,(2,)+(1,)*j) for g,n in counts.items())/N
    direct = Counter()
    for g,n in counts.items():
        # Separate verification using the exact number of order-nine elements.
        t = 3**len(g)
        c = 3**sum(min(e,2) for e in g)
        u = F(c-2*t+1,t*t)
        assert u==normalized(3,g,(2,))
        direct[len(g)] += n*(c-2*t+1)
    assert direct[0]==0
    results = []
    for r in range(1,rmax+1):
        m = r-1
        k = rmax-r
        estimate = reconstruct(3,mean,m,k)
        assert estimate*(9**r)*N==direct[r]
        results.append(dict(rank=r,fields=sum(n for g,n in counts.items() if len(g)==r),
                            raw_excess=direct[r],slice_mean=display(estimate),terms=k+1))
    return dict(X=X,fields=N,moments=[display(mean(j)) for j in range(rmax)],slices=results)


def report():
    rows = fields()
    return dict(scalar_cases=check_scalar(),**check_groups(),
                windows=[actual(rows,x) for x in (1000,5000,10000,20000,40000)],
                rank_one_error_at_p3={k:display(bound(3,0,k)) for k in (1,2,3,4,5,6)})


if __name__=="__main__":
    print(json.dumps(report(),sort_keys=True,indent=2))
