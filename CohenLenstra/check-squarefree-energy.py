"""Check the squarefree twist calculation, using Python 3.11+ standard library."""
from array import array
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import comb, factorial, gcd, isqrt, pi
from pathlib import Path
import json
import runpy
import sys

root = Path(__file__).resolve().parent
old = root/"check-short-twist-energy.py"
old_report = root/"ShortTwistEnergyCheck.json"
assert sha256(old.read_bytes()).hexdigest()=="7ac7f886f1b5d112e49d066c160f210b9c0ebc8a293e8e8208aab640ccd23cee"
assert sha256(old_report.read_bytes()).hexdigest()=="f21e20f0fc957bf8bd6ab86ec5f29692210a01061871bfcc5def3785ed4f2ce0"
base = runpy.run_path(str(old))
jac,divisors,strata = (base[k] for k in ("jac","divisors","strata"))
reference = json.loads(old_report.read_text())["windows"]


def mobius(limit):
    """Generate mu on [1,limit] by an ordinary prime sieve."""
    mu = array("b",[1])*(limit+1)
    prime = bytearray([1])*(limit+1)
    mu[0] = 0
    for p in range(2,limit+1):
        if not prime[p]:
            continue
        for j in range(p,limit+1,p):
            prime[j] = 0
            mu[j] = -mu[j]
        for j in range(p*p,limit+1,p*p):
            mu[j] = 0
    return mu


def roots(Y):
    """Largest v with v^2 dividing n, for n from Y to 2Y."""
    a = array("H",[1])*(Y+1)
    assert isqrt(2*Y)<65536
    for v in range(2,isqrt(2*Y)+1):
        for j in range((-Y)%(v*v),Y+1,v*v):
            a[j] = v
    return a


def literal(row,n):
    b = defaultdict(int)
    for q,f in row.items():
        a = gcd(q,n)
        b[a] += f*jac(n,q//a)
    return sum(i*i for i in b.values())


def refine(row,u,v,mu):
    n = u*v*v
    value = literal(row,n)
    assert all(base["squarefree"](q) for q in row)
    by_label = defaultdict(dict)
    mult = defaultdict(int)
    exact = defaultdict(int)
    for q,f in row.items():
        r,a = gcd(q,u),gcd(q,v)
        by_label[a][q] = f
        sign = jac(u,q//r)
        assert abs(sign)==1
        exact[r,a] += f*sign
        for k in divisors(a):
            mult[r,k] += f*sign
    assert value==sum(literal(t,u) for t in by_label.values())
    assert value==sum(t*t for t in exact.values())
    count = 0
    for r in {a for a,b in exact}:
        for a in divisors(v):
            direct = exact[r,a]
            inverted = sum(mu[k//a]*mult[r,k] for k in divisors(v) if k%a==0)
            assert direct==inverted
            count += 1
        for k in divisors(v):
            b = k//gcd(k,r)
            # k need not be squarefree. A nonsquarefree k has no multiples in row.
            if not base["squarefree"](k):
                assert mult[r,k]==0
                continue
            assert mult[r,k]==sum(f*jac(u,q//r) for q,f in row.items() if q%(r*b)==0)
    assert value<=len(list(divisors(v)))**2*sum(t*t for t in mult.values())
    return count


def finite_checks(S):
    pairs = rows = overlap = 0
    mu = mobius(256)
    for u in (1,2,3,5,6,7,13,15,21,30,33,35,39,42,65,105,210):
        assert base["squarefree"](u)
        for v in (1,2,3,4,5,6,8,9,12,15,21,25,27,35,45,63,75,105,121,210,225):
            for row in S:
                pairs += refine(row,u,v,mu)
                overlap += int(gcd(u,v)>1)
                rows += 1
    return dict(stratum_cases=rows,noncoprime=overlap,coefficients=pairs)


# Reuse the exact packed row method in check-short-twist-energy.py. Return the
# individual integer energies before applying the polynomial weights.
def energies(S,Y):
    """Same integer calculation using periodic Jacobi rows, packed without carries."""
    energy = array("q",[0])*(Y+1)
    for row in S:
        fibers = defaultdict(list)
        for q,b in row.items():
            for s in divisors(q):
                fibers[s].append((q//s,b))
        for s,columns in fibers.items():
            # The gcd equals s iff n=s*j and (j,v)=1, with q=s*v.
            # The ordinary symbol at v is zero outside this condition.
            lo,hi = (Y+s-1)//s,2*Y//s
            size = hi-lo+1
            if size<=0:
                continue
            offset = sum(abs(b) for v,b in columns)
            assert 2*offset<65536
            joined = 0
            for v,b in columns:
                period = array("H",(abs(b)+b*jac(s*(lo+j),v) for j in range(v)))
                assert period.itemsize==2
                if sys.byteorder=="big":
                    period.byteswap()
                copies = (size+v-1)//v
                joined += int.from_bytes((period.tobytes()*copies)[:2*size],"little")
            cells = array("H")
            cells.frombytes(joined.to_bytes(2*size,"little"))
            if sys.byteorder=="big":
                cells.byteswap()
            pos = lo*s-Y
            for a in cells:
                energy[pos] += (a-offset)**2
                pos += s
    return energy


def score(x,data):
    X,Y = x["X"],x["Y"]
    S = strata(data,X)
    energy = energies(S,Y)
    V = isqrt(2*Y)
    v = roots(Y)
    mu = mobius(V)
    # Independent inclusion-exclusion by square divisors of the input indices.
    sf = array("b",[1])*(Y+1)
    for k in range(2,V+1):
        if mu[k]:
            for i in range((-Y)%(k*k),Y+1,k*k):
                sf[i] += mu[k]
    assert all(a==int(b==1) for a,b in zip(sf,v))
    for j in range(0,Y+1,max(1,Y//100)):
        assert energy[j]==sum(literal(row,Y+j) for row in S)
    m = Y//16
    den = factorial(15)*m**16
    coeff = [(-1)**i*comb(16,i) for i in range(17)]
    scores = [0]*(V+1)
    mass = [0]*(V+1)
    for i in range(1,Y//2+1):
        w = sum(coeff[k]*(i-k*m)**15 for k in range(i//m+1))
        for j in ((i,Y-i) if 2*i<Y else (i,)):
            scores[v[j]] += w*energy[j]
            mass[v[j]] += w
    assert sum(mass)==den
    assert Fraction(sum(scores),den)==Fraction(x["numerator"],x["denominator"])
    partial = [sum(scores[k::k]) for k in range(1,V+1)]
    assert sum(mu[k]*partial[k-1] for k in range(1,V+1))==scores[1]
    if X<=256:
        literal_check = 0
        weights,scale = base["weights"](Y)
        assert scale==den
        for i in range(1,Y):
            if base["squarefree"](Y+i):
                literal_check += weights[i]*sum(literal(row,Y+i) for row in S)
        assert literal_check==scores[1]
    # Exact rational sum. The zeta(2) normalization is displayed separately.
    raw = Fraction(scores[1],den)
    norm = float(raw)*pi*pi/6
    def show(a):
        return format(a,".8f")
    cutoffs = []
    for B in (1,2,4,8,16,32,64,128):
        if B>V:
            continue
        trunc = sum(mu[k]*partial[k-1] for k in range(1,B+1))
        err = trunc-scores[1]
        bound = sum(abs(mu[k])*partial[k-1] for k in range(B+1,V+1))
        assert abs(err)<=bound
        cutoffs.append(dict(B=B,difference=show(err/den),upper_units_1e8=(bound*10**8+den-1)//den))
    sf_mass = Fraction(mass[1],den)
    return dict(X=X,Y=Y,fields=x["fields"],energy=x["energy"],unrestricted=x["score"],
                squarefree_samples=sum(sf[1:-1]),squarefree_mass=show(float(sf_mass)),
                numerator=raw.numerator,denominator=raw.denominator,
                mass_numerator=sf_mass.numerator,mass_denominator=sf_mass.denominator,
                raw=show(float(raw)),normalized=show(norm),per_field=show(norm/x["fields"]),
                error=show(norm/x["energy"]-1),max_root=V,perfect_square=show(
                    sum(scores[j] for j in range(1,V+1) if Y<=j*j<=2*Y)/den),
                literal_checked=X<=256,truncations=cutoffs)


def report():
    data = base["census"]()
    return dict(inversion=finite_checks(strata(data,4096)),
                windows=[score(x,data) for x in reference])


if __name__=="__main__":
    print(json.dumps(report(),sort_keys=True,indent=2))
