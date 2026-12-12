"""Exact checks for the shared-prime no-survivor test. Python 3.11+, standard library."""
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from math import comb, exp, isqrt, prod
from pathlib import Path
import json

root = Path(__file__).resolve().parent
source = root/"PrimeQuotientPoissonData.txt"
census = root/"splitting-pattern-census.txt"
assert sha256(source.read_bytes()).hexdigest()=="a4e5f554c002bf599596f99e8ea0acd325c36a4bad0a34c1204b9d4d45079b9a"
assert sha256(census.read_bytes()).hexdigest()=="acbf3ee1637669f0add2b48b5cbfbe0f138d02633b004c47fa425058fdc3d34c"


def show(x):
    return format(float(x),".10f")


def field_data():
    types = {}
    for line in census.read_text(encoding="utf-8").splitlines():
        row = line.split("|")
        if row[0]=="FIELD":
            types[int(row[1])] = (int(row[2]),tuple(3**j for j in literal_eval(row[3])))
    full = {D for D,(h,t) in types.items() if len(t)>=2}
    assert len(types)==12160 and len(full)==70
    records = [l.split("|") for l in source.read_text(encoding="utf-8").splitlines()]
    qs = literal_eval(records[0][-1])
    assert qs==[q for q in range(2049,4097) if all(q%j for j in range(2,isqrt(q)+1))]
    assert records[-1]==["END","12160","90","255"]
    groups = {}
    for tag,disc,h,mods,labels in records[1:-1]:
        D = int(disc)
        m = tuple(literal_eval(mods))
        row = tuple(literal_eval(labels))
        assert types[D]==(int(h),m)
        assert tag=="FIELD" and len(qs)==len(row) and D not in groups
        for v,q in zip(row,qs):
            assert -1<=v<prod(m)
            assert (v>=0)==(pow(D,(q-1)//2,q)==1)
        groups[D] = (m,row)
    assert set(groups)==full | {D for D,(h,t) in types.items() if t and -D<=300} | {-14260}
    return groups,qs,len(types)


def critical(n,h,a):
    t = 0
    while a*h**(t+1)<=n:
        t += 1
    assert a*h**t<=n<a*h**(t+1)
    return t


def intersection(rows,steps):
    """Probability that each of the first required split primes hits its subgroup.
    Labels are 0 nonsplit, 1 split and inside, 2 split but outside.
    A rational prime is drawn once for all fields on each draw."""
    size = len(rows[0])
    assert len(steps)==len(rows) and all(len(row)==size for row in rows)
    ways = Counter(zip(*rows))

    @cache
    def go(state):
        if not any(state):
            return F(1)
        idle = 0
        advances = Counter()
        for column,count in ways.items():
            active = [i for i,x in enumerate(state) if x and column[i]]
            if not active:
                idle += count
            elif all(column[i]==1 for i in active):
                advances[tuple(x-(i in active) for i,x in enumerate(state))] += count
        if idle==size:
            return F(0)
        return sum((count*go(nxt) for nxt,count in advances.items()),F(0))/(size-idle)
    return go(tuple(steps))


def direct_pair(left,right,t):
    # Different implementation. Classify the first non-idle prime in the two streams.
    a = left.count(1)
    b = right.count(1)
    x = F(a,len(left)-left.count(0))
    y = F(b,len(right)-right.count(0))
    counts = Counter(zip(left,right))
    n = len(left)-counts[0,0]
    p = {(i,0):x**i for i in range(t+1)}
    p.update({(0,j):y**j for j in range(t+1)})
    for i in range(1,t+1):
        for j in range(1,t+1):
            p[i,j] = (counts[1,0]*p[i-1,j]+counts[0,1]*p[i,j-1]+counts[1,1]*p[i-1,j-1])/n
    return p[t,t]


def signed_rows(mods,labels):
    # For the rank-two fields in this census A = C_(3^j) x C_3.
    # There is one kernel K = 3A with quotient C_3^2. It is cyclic.
    # To generate a nontrivial K one must avoid having every hit in 3K.
    m,v = mods
    assert v==3 and m in (3,9,27,81)
    def stream(d):
        return tuple(0 if x<0 else (1 if x//m==0 and x%d==0 else 2) for x in labels)
    signals = [(1,stream(3))]
    if m!=3:
        signals.append((-1,stream(9)))
    return signals


def literal(mods,labels,t):
    # Direct enumeration of the subgroup generated in A by the t oriented ideal labels.
    # The t labels in this census have at most 243 possible values.
    m,v = mods
    assert t==2
    eligible = Counter(i for i in labels if i>=0)
    generated = 0
    K = frozenset(range(0,m,3))

    @cache
    def line(i):
        return {(i*j)%m+m*(((i//m)*j)%v) for j in range(m)}
    for i,x in eligible.items():
        for j,y in eligible.items():
            if not line(i)<=K or not line(j)<=K:
                continue
            span = {((a+b)%m)+m*((a//m+b//m)%v) for a in line(i) for b in line(j)}
            generated += x*y*(span==K)
    return F(generated,eligible.total()**t)


def joint_model():
    # Four dependent quadratic characters. Each of their eight allowed sign
    # vectors is repeated equally often, with full independent C3 coordinates.
    rows = [[] for _ in range(4)]
    for x,y,z in product((0,1),repeat=3):
        for values in product(range(3),repeat=4):
            for i,b in enumerate((x,y,z,x^y^z)):
                rows[i].append(0 if b else 1+int(values[i]!=0))
    cases = 0
    for state in product(range(4),repeat=4):
        assert intersection(rows,state)==F(1,3**sum(state))
        cases += 1
    return cases


def dependence(groups,qs):
    sample = [-24340,-27991,-31,-14260]
    assert isqrt(prod(sample))**2==prod(sample)
    signs = Counter()
    streams = []
    for D in sample:
        m,labels = groups[D]
        streams.append([0 if x<0 else 1+int(x%3!=0) for x in labels])
    for j,q in enumerate(qs):
        assert all(D%q!=0 for D in sample)
        sign = "".join("0" if row[j] else "1" for row in streams)
        assert sign.count("1")%2==0
        signs[sign] += 1
    assert len(signs)==8
    b = [1]*4
    exact = intersection(streams,b)
    independent = prod(intersection([v],[1]) for v in streams)
    return dict(discriminants=sample,square_root=isqrt(prod(sample)),inert_words=signs,
                joint=show(exact),independent=show(independent),
                ideal_law_tests=joint_model())


def bitrows(row):
    split = sum(1<<i for i,x in enumerate(row) if x)
    hit = sum(1<<i for i,x in enumerate(row) if x==1)
    return split,hit


@cache
def shapes(k,t):
    result = []
    for index in range(1,(t+1)**k):
        active = sum(1<<i for i in range(k) if (index//((t+1)**i))%(t+1))
        result.append((active,index))
    jumps = {mask:sum((t+1)**i for i in range(k) if mask>>i&1) for mask in range(1,1<<k)}
    return result,jumps


def grid_joint(v,t,scale,full):
    # Exact integer interval arithmetic, with one division per state and endpoint.
    n = len(v)
    states,jumps = shapes(n,t)
    cases = {}
    low = [scale]
    high = [scale]
    for active,index in states:
        if active not in cases:
            positions = [i for i in range(n) if active>>i&1]
            idle = full
            for i in positions:
                idle &= ~v[i][0]
            den = (full^idle).bit_count()
            assert den
            moves = []
            mask = active
            while mask:
                good = full
                for i in positions:
                    good &= v[i][1] if mask>>i&1 else ~v[i][0]
                if good:
                    moves.append((jumps[mask],good.bit_count()))
                mask = (mask-1)&active
            cases[active] = den,moves
        den,moves = cases[active]
        lo = hi = 0
        for jump,w in moves:
            lo += w*low[index-jump]
            hi += w*high[index-jump]
        low.append(lo//den)
        high.append((hi+den-1)//den)
    return low[-1],high[-1]


def triple_sum(rows,weights,t,length):
    scale = 10**16
    full = (1<<length)-1
    bits = {d:[(sign,bitrows(v)) for sign,v in sig] for d,sig in rows.items()}
    bottom = top = checks = count = expanded = 0
    for d,e,f in combinations(rows,3):
        weight = weights[d]*weights[e]*weights[f]
        lo = hi = 0
        for (a,v),(b,w),(c,z) in product(bits[d],bits[e],bits[f]):
            lower,upper = grid_joint((v,w,z),t,scale,full)
            if expanded%227==0:
                def back(x):
                    return [0 if (x[0]>>j)&1==0 else (1 if (x[1]>>j)&1 else 2) for j in range(length)]
                value = intersection([back(r) for r in (v,w,z)],(t,t,t))
                assert lower<=value*scale<=upper
                checks += 1
            if a*b*c==1:
                lo += lower
                hi += upper
            else:
                lo -= upper
                hi -= lower
            expanded += 1
        assert hi>=max(lo,0)
        bottom += max(lo,0)*weight.numerator//weight.denominator
        top += (hi*weight.numerator+weight.denominator-1)//weight.denominator
        count += 1
    assert count==comb(len(rows),3)
    return bottom,top,scale,count,expanded,checks


def report():
    groups,qs,n = field_data()
    h,a = 9,48
    t = critical(n,h,a)
    assert t==2
    c = F(a,n)
    rows = {}
    rates = {}
    scores = {}
    retained = {}
    history = []
    for D,(mods,labels) in groups.items():
        if len(mods)<2:
            continue
        signals = signed_rows(mods,labels)
        support = signals[0][1]
        q = F(support.count(1),len(qs)-support.count(0))
        weight = min(F(1),c/q**t) if q else F(0)
        rates[D] = q
        scores[D] = sum(sign*intersection([w],[t]) for sign,w in signals)
        assert scores[D]==literal(mods,labels,t)
        assert 0<=scores[D]<=q**t
        retained[D] = weight
        assert scores[D]*weight<=c
        rows[D] = signals
        if D in (-3299,-3896,-4027,-24340,-27991):
            history.append(dict(D=D,group=mods,split=len(qs)-support.count(0),hits=support.count(1),
                                eligible=str(scores[D]),weight=str(weight),retained=str(scores[D]*weight)))
    pair = F(0)
    independent = F(0)
    tests = count = 0
    for d,f in combinations(rows,2):
        both = F(0)
        for sign,left in rows[d]:
            for sg,right in rows[f]:
                joint = intersection([left,right],(t,t))
                assert joint==direct_pair(left,right,t)
                both += sign*sg*joint
                tests += 1
        assert 0<=both<=min(scores[d],scores[f])
        pair += both*retained[d]*retained[f]
        independent += scores[d]*scores[f]*retained[d]*retained[f]
        count += 1
    first = sum(scores[d]*retained[d] for d in rows)
    assert 0<first<=c*len(rows) and 0<1-first<=1-first+pair<1
    bot,top,precision,triples,expanded,checks = triple_sum(rows,retained,t,len(qs))
    assert 0<=bot<=top and top-bot<10**7
    low3 = 1-first+pair-F(top,precision)
    assert low3>1-first
    # Round the probability interval strictly outwards, to ten decimal places.
    scale = 10**10
    lo,hi = low3*scale,(1-first+pair)*scale
    lower,upper = lo.numerator//lo.denominator,-((-hi.numerator)//hi.denominator)
    assert F(lower,scale)<=low3<=1-first+pair<=F(upper,scale)
    return dict(fields=n,primes=len(qs),tested_rows=len(groups),candidates=len(rows),
                target=[3,3],automorphisms=a,t=t,mean_surjections=str(c*len(rows)),
                ideal_mean=show(c*len(rows)),admission_cap=str(c),
                clipped=sum(w<1 for w in retained.values()),unthinned=show(sum(scores.values())),
                observed_mean=show(first),mean_fraction=str(first),
                pair_sum=show(pair),independent_pair_sum=show(independent),variance=show(first+2*pair-first*first),
                triple_count=triples,triple_terms=expanded,triple_exact_checks=checks,
                triple_lower=bot,triple_upper=top,triple_scale=precision,
                pair_count=count,intersection_checks=tests,
                empty_lower_units=lower,empty_upper_units=upper,units=scale,
                poisson_at_moment=show(exp(-float(c*len(rows)))),examples=history,dependence=dependence(groups,qs))


if __name__=="__main__":
    print(json.dumps(report(),sort_keys=True,indent=2))
