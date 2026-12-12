"""Exact checks for the dyadic calculation in DyadicMarks.md. Python 3."""
from collections import Counter, defaultdict
from itertools import product
import json


def exponent2(n):
    assert n != 0
    return (n & -n).bit_length()-1

def core(q,n):
    v,a,b,c = q
    x,y,z = n
    m = a*b*c-v**3
    e = exponent2(m)
    S = x**3*b*c+y**3*a*c+z**3*a*b
    T = x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
    P = x*y*z
    F = S*S-6*v*v*P*S-4*m*T+3*v*P*P*(4*a*b*c-v**3)
    if F % (1<<(4*e)):
        return False
    D = F >> (4*e)
    # An odd fourth power is 1 modulo 16.
    if D%4 != 1 and D%16 not in (8,12):
        return False
    for k,A in [(a,a*y*z-v*x*x),(b,b*x*z-v*y*y),(c,c*x*y-v*z*z)]:
        if A % (1<<e):
            return False
        Y = A >> e
        if Y%2 == 0:
            if k%2 != D%2 or (D%2==0 and Y%4==0):
                return False
    return True

def table(q,n):
    v = q[0]
    if v%2==0:
        return sum(n)%2==1
    order = sorted(range(3), key=lambda i:q[i+1]%2,reverse=True)
    a,b,c = (q[i+1] for i in order)
    x,y,z = (n[i] for i in order)
    if b%2:
        return (z%2==1 and (x*y)%2==0) or (z%2==0 and (x*y)%2==1 and c%4==2)
    if a%2:
        if x%2==0:
            return (y*z)%2==1 and (x+y+z+v*a+b+c)%4==1
        return (y*z)%2==1 or (y%2==0 and z%2==1 and b%4==2) or (
            z%2==0 and y%2==1 and c%4==2)
    return (x*y*z)%2==1 or any(k%4==2 and h%2==0 and (i*j)%2==1
        for k,h,i,j in [(a,x,y,z),(b,y,x,z),(c,z,x,y)])

def dot(v,w):
    return sum(x*y for x,y in zip(v,w))


parities = list(product(range(2),repeat=3))
mod4 = list(product(range(4),repeat=3))


def fourier_formula(q,h):
    # Output is 64 times the normalized Fourier coefficient.
    if all(i%2==0 for i in h):
        return sum(8*(-1)**(dot(r,h)//2) for r in parities
                   if sum(i%2 for i in q[1:]) != 1 or
                   not (sum(r)==2 and dot(r,q[1:])%2==0)
                   if table(q,r)) + (4*(-1)**(sum(i for i,j in zip(h,q[1:]) if j%2==0)//2)
                                    if sum(i%2 for i in q[1:])==1 else 0)
    if all(i%2==1 for i in h) and sum(i%2 for i in q[1:])==1:
        j = next(i for i in range(3) if q[i+1]%2)
        C = 1-q[0]*q[j+1]-sum(q[1:])+q[j+1]
        return 4*(-1)**(((C-2+sum(h)-h[j])//2)%2)
    return 0


def odd():
    cases = Counter()
    fm = Counter()
    cm = Counter()
    tests = 0
    for q in product(range(4),repeat=4):
        v,a,b,c = q
        if (a*b*c-v**3)%2==0:
            continue
        cells = []
        for n in mod4:
            ok = core(q,n)
            assert ok == table(q,n)
            tests += 1
            if ok:
                cells.append(n)
                cm[n] += 1
        cases[str((v%2,sum(i%2 for i in q[1:])))] += 1
        for h in mod4:
            # Compare both real and imaginary parts by exact fourth-root counts.
            cs = [0,0,0,0]
            for n in cells:
                cs[dot(h,n)%4] += 1
            assert cs[1]==cs[3]
            coeff = cs[0]-cs[2]
            assert coeff==fourier_formula(q,h),(q,h,coeff,fourier_formula(q,h))
            fm[h] += coeff
    assert all(cm[n]==[0,32,72,80][sum(i%2 for i in n)] for n in mod4)
    for h in mod4:
        k = sum(i//2 for i in h)
        pred = 64*[49,-15,-3,5][k] if all(i%2==0 for i in h) else 0
        assert fm[h]==pred,(h,fm[h],pred)
    return {'inputs':tests, 'frequencies':sum(cases.values())*64,'q_cases':cases,
            'points_per_128_by_weight':[0,32,72,80],
            'even_transform_numerators_over_128':[49,-15,-3,5]}


def content():
    counts = Counter()
    examples = {}
    for q in [(1,1,1,3),(1,1,1,5),(1,1,3,3),(1,1,7,7),(4,2,2,8)]:
        v,a,b,c = q
        e = exponent2(a*b*c-v**3)
        for n in product(range(1,17),repeat=3):
            if core(q,n):
                t = min(exponent2(j) for j in n)
                assert 3*t<=2*e
                counts[str((e,t))] += 1
                examples.setdefault(str((e,t)),(q,n))
    assert core((1,1,1,5),(2,2,8)) and core((1,1,3,3),(4,8,8))
    return {'tested':5*16**3,'accepted':dict(counts)}


def orbit_checks():
    # An unnormalized DFT coefficient at a modulus 2^E is stored as
    # an integer vector modulo X^(2^(E-1))+1.
    tested = levels = 0
    for E in (1,2,3):
        k = 1<<E
        rows = list(product(range(k),repeat=3))
        for t in range(E):
            cells = [(w,1+(5*w[0]+7*w[1]+w[2]**2)%9) for w in rows
                     if all(i%(1<<t)==0 for i in w)
                     and any(i%(2<<t) for i in w)]
            mass = sum(val for _,val in cells)
            totals = defaultdict(Counter)
            sizes = Counter()
            Q = 1<<(E-t)
            for w in rows:
                vec = [0]*(k//2)
                for n,val in cells:
                    e = dot(w,n)%k
                    vec[e%(k//2)] += val if e<k//2 else -val
                coeff = 8*int(all(i%Q==0 for i in w))-int(all(i%(Q//2)==0 for i in w))
                error = [7*i for i in vec]
                error[0] -= mass*coeff
                j = min((exponent2(i) for i in w if i),default=E)
                key = (j,tuple(i%(Q//2) for i in w),tuple(i//Q for i in w))
                totals[key].update(dict(enumerate(error)))
                sizes[key] += 1
                tested += 1
            assert set(sizes.values()).issubset({1,7,8})
            assert all(not any(row.values()) for row in totals.values())
            levels += len(totals)
    return {'frequencies':tested,'fixed_valuation_digit_groups':levels}


def paired_sums():
    # One representative of each residue of Gamma_5 modulo 4,
    # with the zero residue represented by a nonzero vector.
    pts = []
    for x,y,z in mod4:
        k = (x+2*y+3*z)%5
        v = (x+4*k,y,z)
        if not any(v):
            v = (20,0,0)
        assert (v[0]+2*v[1]+3*v[2])%5==0
        pts.append(v)
    q = (1,1,2,2)
    cells = [n for n in mod4 if core(q,n)]
    mass = len(cells)
    def compare(weight):
        raw = binary = small = large = 0
        for w in pts:
            t = weight(w)
            C = sum((1,0,-1,0)[dot(w,n)%4] for n in cells)
            j4 = int(all(i%4==0 for i in w))
            j2 = int(all(i%2==0 for i in w))
            raw += C*t
            binary += (7*fourier_formula(q,w)-mass*(8*j4-j2))*t
            small += j4*t
            large += j2*t
        radial = mass*(8*small-large)
        assert 7*raw==binary+radial
        return [7*raw,binary,radial]
    pure_scale = compare(lambda w:int(all(i%4==0 for i in w)))
    pure_digit = compare(lambda w:(1 if tuple(i%4 for i in w)==(1,1,1) else 0))
    both = compare(lambda w:(w[0]-2*w[1]+w[2])**2)
    assert pure_scale[1]==0 and pure_scale[2]!=0
    assert pure_digit[1]!=0 and pure_digit[2]==0
    assert all(both)
    return {'scaled_total_digit_doubling':[pure_scale,pure_digit,both]}


if __name__=='__main__':
    print(json.dumps({'odd':odd(),'even':content(),'split':paired_sums(),'orbits':orbit_checks()},indent=2,sort_keys=True))
