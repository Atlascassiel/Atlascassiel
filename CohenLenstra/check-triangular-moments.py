"""A triangular modulus for exact Sylow counts. Python 3.11+, standard library."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parent
previous = root / "check-map-marks.py"
census = root / "MapMarksCheck.json"
assert sha256(previous.read_bytes()).hexdigest() == "018efef9c80c9b0109386b9d2320b8575009309128b18a0a5fecf01e75fcfc63"
assert sha256(census.read_bytes()).hexdigest() == "2eb48956e44ce14b8a082d9af2ac337f7a70fd884a1c2c14750252d46a2191bd"
mm = runpy.run_path(str(previous))
hom,onto,roots = (mm[key] for key in ("hom","onto","root_types"))
divide,shapes,name = (mm[key] for key in ("divide","shapes","name"))


def group(label):
    return () if label=="0" else tuple(map(int,label.split(".")))


def modulus(p,d):
    return p**(d*(d+1)//2)


def degree(p,N):
    d = 0
    while modulus(p,d)<=N:
        d += 1
    return d


def decode(p,v):
    d = len(v)-1
    P = modulus(p,d)
    C = prod(p**i-1 for i in range(1,d+1))
    row = v
    for j in range(1,d+1):
        row = [p**j*a-b for a,b in zip(row,row[1:])]
    # Independently convert powers into counts of elementary quotient subspaces.
    shifted = v
    flags = []
    for i in range(d+1):
        flags.append(divide(shifted[0],prod(p**i-p**j for j in range(i))))
        shifted = [b-p**i*a for a,b in zip(shifted,shifted[1:])]
    assert min(flags)>=0
    signed = sum((-1)**i*p**(i*(i-1)//2)*n for i,n in enumerate(flags))
    assert row[0]==C*signed and row[0]*pow(C,-1,P)%P==signed%P
    return dict(d=d,modulus=P,unit=C,moments=v,combined=row[0],
                flags=flags,signed=signed,recovered=signed%P)


@cache
def smaller(p,g):
    return tuple((t,onto(p,g,t)) for t in shapes(sum(g)-1) if onto(p,g,t))


@cache
def sources(p,g,d):
    possible = {g}
    possible.update(t for t,_ in smaller(p,g))
    types = set()
    for b in possible:
        for j in range(d+1):
            types.update(roots(p,b,j))
    for t in types:
        assert len(t)<=len(g)+d
        assert sum(t)<=sum(g)+d
        assert max(t,default=0)<=max(g,default=0)+1
    return tuple(sorted(types))


def input_totals(p,sample,types):
    return {t:sum(n*hom(p,t,a) for a,n in sample.items()) for t in types}


def invert(p,g,d,totals):
    # Only ordinary Hom totals enter this routine.
    @cache
    def mixed(b,j):
        marked = divide(sum(c*totals[t] for t,c in roots(p,b,j).items()),p**(sum(b)*j))
        proper = sum(m*mixed(t,j) for t,m in smaller(p,b))
        n = divide(marked-proper,onto(p,b,b))
        assert n >= 0
        return n
    return [mixed(g,j) for j in range(d+1)]


def recover(p,g,sample,d):
    types = sources(p,g,d)
    table = input_totals(p,sample,types)
    result = decode(p,invert(p,g,d,table))
    assert result["recovered"]==sample.get(g,0)%result["modulus"]
    result.update(target=name(g),inputs=len(table),max_generators=max(map(len,table)))
    return result


def census_tests(raw):
    stats = raw["tests"]
    observed = defaultdict(dict)
    for row in stats["groups"]:
        p,g,n = row["p"],group(row["type"]),row["fields"]
        assert g not in observed[p]
        observed[p][g] = n
    results = []
    for prev in stats["totals"]:
        p,g = prev["p"],group(prev["type"])
        sample = observed[p]
        N = sum(sample.values())
        d = degree(p,N)
        rec = recover(p,g,sample,d)
        assert rec["recovered"]==prev["recovered"]==sample.get(g,0)
        rec.update(p=p,previous_b=prev["b"],fields=N)
        results.append(rec)
    return results


def subgroup_tests():
    # Compare against actual subgroups, without grouping by maps.
    checks = 0
    for p,limit in ((2,5),(3,4),(5,2),(7,2)):
        for a in shapes(limit):
            table = mm["kernels"](p,a)
            for g in shapes(limit):
                v = [sum(n*p**(len(t)*j) for (t,h),n in table.items() if h==g)
                     for j in range(5)]
                assert recover(p,g,{a:1},4)["moments"]==v
                checks += 1
    return checks

def rank_totals(p,counts,d):
    return [sum(n*p**(r*i) for r,n in enumerate(counts)) for i in range(d+1)]


def histogram(p,totals):
    # Strip the lowest rank at each step, with no upper rank bound supplied.
    assert 0 <= totals[0] < modulus(p,len(totals)-1)
    result = []
    row = totals
    while row[0]:
        amount = decode(p,row)["recovered"]
        assert 0<=amount<=row[0]
        result.append(amount)
        after = [divide(x-amount,p**i) for i,x in enumerate(row)]
        assert after[0]<row[0] or after[1]<row[1]
        row = after
    assert all(x==0 for x in row)
    assert rank_totals(p,result,len(totals)-1)==totals
    return result


def rank_checks():
    # The large sample reuses the summary table, not the disputed shape breakdown.
    cases = []
    for label,p,counts in [
        ("census",3,[7733,4357,70]),
        ("synthetic rank seven",3,[7732,4357,70,0,0,0,0,1]),
        ("published summary below 2^40",3,[188414187788,139513153577,6260628955,23481723,6627]),
        ("synthetic sparse ranks",5,[0,0,91,0,0,0,0,15000,0,0,0,0,1]),
    ]:
        N = sum(counts)
        d = degree(p,N)
        totals = rank_totals(p,counts,d)
        decoded = histogram(p,totals)
        assert decoded==counts
        out = decode(p,totals)
        out.update(label=label,p=p,fields=N,counts=decoded)
        cases.append(out)
    assert cases[0]["flags"]==[12160,4637,70,0,0]
    assert cases[2]["fields"]==334211458670
    return cases


def multiply(a,b):
    z = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j] += x*y
    return z


def absolute(a):
    return sum(map(abs,a))


def collision(p,d):
    # Coefficients in increasing degree. Positive and negative parts give two samples.
    a = [1]
    for i in range(1,d+1):
        a = multiply(a,[p**i,-1])
    P,S = a[0],-a[1]
    assert (P,S)==(modulus(p,d),sum(modulus(p,d)//p**i for i in range(1,d+1)))
    D = multiply(a,[1,0,-1])
    pos,neg = [max(0,v) for v in D],[max(0,-v) for v in D]
    assert sum(pos)==sum(neg)==P+S and pos[0]==P and neg[0]==0
    vals = rank_totals(p,pos,d)
    assert vals==rank_totals(p,neg,d)
    assert rank_totals(p,pos,d+1)!=rank_totals(p,neg,d+1)
    return a,pos,neg,vals


def min_check():
    # Enumerate all possible short quotients with a positive constant term
    # through degree 8. The written proof also allows unbounded degrees.
    candidates = set()
    for size in (1,2):
        for positive in combinations_with_replacement(range(9),size-1):
            for negative in combinations_with_replacement(range(1,9),size):
                w = Counter((0,)+positive)
                w.subtract(negative)
                candidates.add(tuple(w[i] for i in range(9)))
    checked = 0
    examples = []
    for p,d in product((3,5,7,11),range(1,10)):
        a,pos,neg,totals = collision(p,d)
        n = sum(pos)
        assert 2*n < 6*prod(p**i-1 for i in range(1,d+1))
        found = min(absolute(multiply(a,b)) for b in candidates)
        assert found==2*n
        if p==3 and d<=4:
            examples.append(dict(p=p,d=d,fields=n,left=pos,right=neg,totals=totals))
        checked += len(candidates)
    return dict(short_quotients=len(candidates),comparisons=checked,examples=examples)


def stress():
    # High ranks force very large unnormalized totals. No cut on the exponent of A.
    cases = 0
    large = []
    for p,d in product((2,3,5,7),range(1,6)):
        P = modulus(p,d)
        for g in [(),(1,),(1,1),(2,),(2,1),(3,2,1)]:
            other = g+(1,)*(d+3)
            edge = {g:P-1,other:1}
            res = recover(p,g,edge,d)
            assert res["recovered"]==P-1
            assert recover(p,g,{g:P},d)["recovered"]==0
            assert recover(p,g,{g:P},d+1)["recovered"]==P
            for N in (1,P-1,P,P+1):
                amount = N//3
                mixed = Counter({g:amount,other:N-amount})
                assert recover(p,g,mixed,degree(p,N))["recovered"]==amount
                cases += 1
            if p==3 and d==4 and g==(1,1):
                large.append(res)
    assert decode(3,[0])["recovered"]==0
    return dict(comparisons=cases,boundaries=cases//4,example=large)


def report():
    raw = json.loads(census.read_bytes())
    real = census_tests(raw["fields"])
    extra = census_tests(raw["extra"])
    assert len(real)==16 and len(extra)==8
    return dict(census=real,extra=extra,subgroups=subgroup_tests(),
                histograms=rank_checks(),collisions=min_check(),stress=stress())


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(report(),sort_keys=True,indent=2))
