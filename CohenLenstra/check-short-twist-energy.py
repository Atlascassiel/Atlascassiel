"""Finite tests of the shorter twist average. Python 3.11+, standard library."""
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb, cos, factorial, fsum, gcd, isqrt, pi, sin, sqrt
from pathlib import Path
import json

root = Path(__file__).resolve().parent
source = root/"splitting-pattern-census.txt"
assert sha256(source.read_bytes()).hexdigest()=="acbf3ee1637669f0add2b48b5cbfbe0f138d02633b004c47fa425058fdc3d34c"


def jac(n,q):
    """Jacobi by quadratic reciprocity."""
    assert q>0 and q%2
    a = 1
    n %= q
    while n:
        while n%2==0:
            n //= 2
            if q%8 in (3,5):
                a = -a
        if q%4==n%4==3:
            a = -a
        n,q = q%n,n
    return a if q==1 else 0


def squarefree(x):
    return x>0 and all(x%(i*i) for i in range(2,isqrt(x)+1))


@cache
def symbol(n,q):
    """Independent calculation by counting local square roots for squarefree q."""
    assert q%2 and squarefree(q)
    val = 1
    for p in range(3,isqrt(q)+1,2):
        if q%p==0:
            val *= sum(x*x%p==n%p for x in range(p))-1
            q //= p
    if q>1:
        val *= sum(x*x%q==n%q for x in range(q))-1
    return val


def stripped(n,q):
    s = gcd(n,q)
    return s,jac(n,q//s)


def kernel_checks():
    rows = [i for i in range(1,440,2) if squarefree(i)]
    tested = nontrivial = 0
    for a in rows:
        for b in rows:
            g = gcd(a,b)
            u,v = a//g,b//g
            for n in (1,2,3,5,6,14,35,g,3*g,2*a,3*b,17*g**2):
                r,A = stripped(n,a)
                s,B = stripped(n,b)
                assert abs(A)==abs(B)==1
                got = A*B if r==s else 0
                assert got==jac(n,u*v)==symbol(n%u,u)*symbol(n%v,v)
                tested += 1
                nontrivial += int(r==s and r>1 and a!=b)
    assert stripped(3,15)==(3,-1) and stripped(3,39)==(3,1)
    return dict(odd_moduli=len(rows),tests=tested,shared=nontrivial)


def census():
    cubics = Counter()
    groups = {}
    for line in source.read_text(encoding="utf-8").splitlines():
        row = line.split("|")
        if row[0]=="CUBIC":
            cubics[-int(row[1])] += 1
        if row[0]=="FIELD":
            d = -int(row[1])
            assert d not in groups
            groups[d] = tuple(literal_eval(row[3]))
    assert len(groups)==12160 and set(cubics)<=set(groups) and cubics.total()==4637
    assert all(2*cubics[d]+1==3**len(t) for d,t in groups.items())
    return {d:cubics[d] for d in groups}


def strata(rows,X):
    samples = defaultdict(dict)
    for d,m in rows.items():
        if X<2*d<=2*X:
            c = 1 if d%2 else (8 if d%8==0 else 4)
            q = d//c
            assert q*c==d and q%2 and squarefree(q)
            key = (c,q%4)
            assert q not in samples[key]
            samples[key][q] = 2*m-1
    return list(samples.values())


def length(X):
    # Least multiple of 16 greater than or equal to X^(9/5).
    a,b = 0,X*X
    while b-a>1:
        m = (a+b)//2
        if (16*m)**5 < X**9:
            a = m
        else:
            b = m
    assert (16*a)**5<X**9<=(16*b)**5
    return 16*b


def weights(Y):
    assert Y%16==0
    m = Y//16
    den = factorial(15)*m**16
    coeff = [(-1)**i*comb(16,i) for i in range(17)]
    vals = [sum(coeff[i]*(n-i*m)**15 for i in range(n//m+1)) for n in range(Y//2+1)]
    vals += vals[-2::-1]
    assert min(vals)==0 and sum(vals)==den
    return vals,den


def direct(S,Y):
    # Exact integral weights at the integer sample positions.
    v,den = weights(Y)
    total = 0
    for row in S:
        table = [[(s,t*b) for s,t in (stripped(k,q) for k in range(q))]
                 for q,b in row.items()]
        for n in range(Y+1,2*Y):
            buckets = {}
            for r in table:
                s,a = r[n%len(r)]
                buckets[s] = buckets.get(s,0)+a
            total += v[n-Y]*sum(a*a for a in buckets.values())
    return Fraction(total,den)


def pairs(S):
    out = Counter()
    for row in S:
        for a,b in combinations(row,2):
            g = gcd(a,b)
            t = (a//g)*(b//g)
            assert t>1 and t%4==1
            out[t] += 2*row[a]*row[b]
    return out


def dual_sum(t,Y):
    # Pair h with -h. The truncated absolute error is bounded in the note.
    j = max(1,(48*t+Y-1)//Y)
    def term(h):
        x = pi*h*Y/t
        return jac(h,t)*cos(3*x)*(sin(x/16)/(x/16))**16
    return 2*fsum(term(h) for h in range(1,j+1))/sqrt(t)


def divisors(q):
    for k in range(1,isqrt(q)+1):
        if q%k==0:
            yield k
            if k*k!=q:
                yield q//k


def packed(S,Y):
    """Same integer calculation using periodic Jacobi rows, packed without carries."""
    from array import array
    import sys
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
    # Symmetry saves half of the weight evaluations.
    m = Y//16
    den = factorial(15)*m**16
    coeff = [(-1)**i*comb(16,i) for i in range(17)]
    total = check = 0
    for n in range(1,Y//2+1):
        v = sum(coeff[i]*(n-i*m)**15 for i in range(n//m+1))
        total += v*(energy[n]+(energy[Y-n] if n<Y-n else 0))
        check += v*(2 if n<Y-n else 1)
    assert check==den
    return Fraction(total,den)


def exact_pairs(counts,E,Y):
    w,den = weights(Y)
    return E+sum(Fraction(v*sum(a*jac(k+Y,t) for k,a in enumerate(w)),den)
                 for t,v in counts.items())


def rounded(x,places=8):
    return format(x,"."+str(places)+"f")


def window(rows,X):
    S = strata(rows,X)
    Y = length(X)
    N = sum(map(len,S))
    E = sum(b*b for a in S for b in a.values())
    R = sum(m*(m-1)//12 for d,m in rows.items() if X<2*d<=2*X)
    assert E==N+48*R
    count = pairs(S)
    exact = packed(S,Y)
    if X<=512:
        assert exact==direct(S,Y)
    if X<=128:
        assert exact==exact_pairs(count,E,Y)
    approx = E+fsum(b*dual_sum(t,Y) for t,b in count.items())
    # Ceiling in units of 10^-24, replacing pi by 3 and sqrt(t) by its floor.
    units = 0
    for t,b in count.items():
        top = 2*abs(b)*(16*t)**16*10**24
        bot = 15*(3*Y)**16*((48*t+Y-1)//Y)**15*isqrt(t)
        units += (top+bot-1)//bot
    assert units<10**14
    assert abs(float(exact)-approx)<1e-9,(float(exact),approx)
    return dict(X=X,Y=Y,fields=N,cubics=sum(m for d,m in rows.items() if X<2*d<=2*X),
                planes=R,energy=E,tail_units=units,score=rounded(float(exact)),numerator=exact.numerator,
                denominator=exact.denominator,dual=rounded(approx),conductors=len(count),
                direct_checked=(X<=512),exact_pairs_checked=(X<=128))


@cache
def mu(q):
    # q is squarefree, since it divides a modulus in the census.
    assert squarefree(q)
    return (-1)**sum(p>1 and all(p%j for j in range(2,isqrt(p)+1)) for p in divisors(q))


def inversion(S,X):
    """Test the coprimality expansion before any character values are used."""
    raw = Counter()
    via = Counter()
    fibers = 0
    expanded = 0
    for i,row in enumerate(S):
        groups = defaultdict(list)
        for a,b in combinations(row,2):
            g = gcd(a,b)
            if 16*g<X:
                raw[i,g,(a//g)*(b//g)] += 2*row[a]*row[b]
        for q,b in row.items():
            for g in divisors(q):
                if 16*g<X:
                    u = q//g
                    assert u>1
                    for k in divisors(u):
                        groups[g,k].append((u,b))
        fibers += len(groups)
        for (g,k),columns in groups.items():
            for u,a in columns:
                for v,b in columns:
                    via[i,g,u*v] += mu(k)*a*b
                    expanded += 1
    assert via==raw
    return dict(groups=fibers,ordered_terms=expanded,coefficients=len(raw))


def report():
    rows = census()
    return dict(kernel=kernel_checks(),
                mobius={str(X):inversion(strata(rows,X),X) for X in (64,128,256,512,4096)},
                repeated=sorted(-d for d,m in rows.items() if 2048<d<=4096 and m>1),
                windows=[window(rows,X) for X in (64,128,256,512,4096)])


if __name__=="__main__":
    print(json.dumps(report(),sort_keys=True,indent=2))
