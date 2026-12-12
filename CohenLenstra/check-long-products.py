"""Exact checks of the local cases in LongProducts.md. Standard library only."""
from itertools import product
from collections import Counter
from fractions import Fraction
import json


def quadratics(v,a,b,c,x,y,z):
    return (a*y*z-v*x*x, b*x*z-v*y*y, c*x*y-v*z*z)


def numerator(v,a,b,c,x,y,z):
    m = a*b*c-v**3
    S = x**3*b*c+y**3*a*c+z**3*a*b
    T = x**3*y**3*c+x**3*z**3*b+y**3*z**3*a
    N = x*y*z
    return S*S-6*v*v*N*S-4*m*T+3*v*N*N*(4*a*b*c-v**3)


def unit_chart(p):
    """All primary unit residues with m=0 mod p. Choose one lift with ord_p(m)=1."""
    positive = range(1,p)
    totals = Counter()
    for v,a,b in product(positive,repeat=3):
        c = v**3*pow(a*b,-1,p)%p
        if (a*b*c-v**3)%(p*p)==0:
            c += p
        m = a*b*c-v**3
        assert m%p==0 and m%(p*p)!=0
        inv = pow(m//p,-1,p)
        rho = sum((a*t**3-b)%p==0 for t in positive)
        directions = []
        for n in product(range(p),repeat=3):
            if any(A%p for A in quadratics(v,a,b,c,*n)):
                continue
            assert n==(0,0,0) or all(n)
            if all(n):
                directions.append(n)
        assert len(directions)==(p-1)*rho
        avg = Fraction(p**3,p-1)*len(directions)/p**3-1
        assert avg==rho-1
        totals["primaries"] += 1
        totals["directions"] += len(directions)
        totals["centered_sum"] += int(avg)
        for X,Y,Z in directions:
            for j,k in product(range(p),repeat=2):
                values = []
                y,z = Y+p*j,Z+p*k
                for i in range(p):
                    x = X+p*i
                    A,B,C = (r//p*inv%p for r in quadratics(v,a,b,c,x,y,z))
                    F = numerator(v,a,b,c,x,y,z)
                    assert F%p**4==0
                    D = F//p**4*pow(inv,4,p)%p
                    u = (v*v*A*A-x*x*A-a*a*B*C)*pow(x*a,-1,p)%p
                    assert (D*v*v-u*u+4*A*B*C)%p==0
                    values.append((A,B,C,D))
                # Each Y tests one residue. D has at most four roots along this line.
                assert all(len({row[k] for row in values})==p for k in range(3))
                assert sum(row[3]==0 for row in values)<=4
                sequence = [row[3] for row in values]
                for _ in range(4):
                    sequence = [(b-a)%p for a,b in zip(sequence,sequence[1:])]
                # The lifting variable in trace_lift is i / (X * (m/p)).
                leading = (9*v**8*X**8 * pow(X*a*v,-2,p) * pow(inv*pow(X,-1,p),4,p))%p
                assert leading and set(sequence)=={24*leading%p}
                totals["lift_lines"] += 1
                totals["lift_points"] += p
                totals["possible_failures"] += sum(0 in row for row in values)
    assert totals["centered_sum"]==0
    return dict(totals)


def exceptional(p):
    """Enumerate v and a divisible by p, with b,c units. The other charts permute these."""
    totals = Counter()
    for V in range(p):
        v = p*(V or p)
        for A,b,c in product(range(1,p),repeat=3):
            a = p*A
            assert (a*b*c-v**3)%(p*p)!=0
            for x,y,z in product(range(p),repeat=3):
                totals["tested"] += 1
                if any(g%p for g in quadratics(v,a,b,c,x,y,z)):
                    continue
                if x:
                    assert y==z==0
                    totals["x_unit"] += 1
                    continue
                for X in range(p):
                    F = numerator(v,a,b,c,p*X,y,z)
                    assert F%p**2==0
                    assert (F//p**2-A*A*(c*y**3-b*z**3)**2)%p==0
                    if F%p**3==0:
                        assert (c*y**3-b*z**3)%p==0
                        totals["possible_x_zero_lifts"] += 1
                    totals["x_zero_lifts"] += 1
    return dict(totals)


def regular(p):
    """p does not divide vabc*m. Count all roots and first lifting gradients in n."""
    totals = Counter()
    for v,a,b,c in product(range(1,p),repeat=4):
        m = a*b*c-v**3
        if m%p==0:
            continue
        totals["primaries"] += 1
        for x,y,z in product(range(p),repeat=3):
            totals["tested"] += 1
            F = numerator(v,a,b,c,x,y,z)
            if F%p:
                continue
            totals["roots"] += 1
            num_zero = sum(r%p==0 for r in quadratics(v,a,b,c,x,y,z))
            assert num_zero!=1
            if num_zero:
                totals["multiple_quadratics"] += 1
            gradient = [(numerator(v,a,b,c,x+p,y,z)-F)//p%p,
                        (numerator(v,a,b,c,x,y+p,z)-F)//p%p,
                        (numerator(v,a,b,c,x,y,z+p)-F)//p%p]
            if not any(gradient):
                totals["singular"] += 1
                continue
            assert (y,z)!=(1,0) or gradient[0]!=0
            j = next(j for j,u in enumerate(gradient) if u)
            vals = []
            for h in range(p):
                n = [x,y,z]
                n[j] += h*p
                vals.append(numerator(v,a,b,c,*n)//p%p)
            assert sorted(vals)==list(range(p))
            totals["simple_lift_lines"] += 1
    return dict(totals)


def field_example():
    """Three extra primes in one actual representation of an order-three plane."""
    from math import gcd, prod
    t = (15,8,8,-20,187,377,-445)
    v,a,b,c,x,y,z = t
    m = a*b*c-v**3
    assert m==-5*7**2*19
    D,rem = divmod(numerator(*t),m**4)
    assert rem==0 and D==-3640387
    assert all(r%m==0 for r in quadratics(*t))
    Y = [r//m for r in quadratics(*t)]
    u = -9383
    assert u*u-D*v*v==4*prod(Y)
    ell = (123,-305,-751)
    for q,n,N,h in zip((a,b,c),(x,y,z),Y,ell):
        w,rem = divmod(2*N*n+u*q,v)
        assert not rem and w*w-D*q*q==4*N**3
        assert gcd(q,N)==gcd(N,D)==1
        assert (h*h-D)%(4*N)==(q*h-w)%(2*N)==0
        assert 0<abs(h)<N<(h*h-D)//(4*N)
    assert D%4==1 and all(D%(k*k) for k in range(2,1909))
    primes = (5,7,19)
    assert all(gcd(p,2*D*prod(Y))==1 for p in primes)
    costs = []
    factors = []
    for p in primes:
        e = 2 if m%(p*p)==0 else 1
        W = p**(2*e)
        test = x%p!=0 and all(r%p==0 for r in quadratics(*t))
        U = Fraction(0) if not v%p else Fraction(p**3*test,p-1)-1
        V = (W if e<=1 else 0)-1-U
        H = W if e>=2 else 0
        assert U+V+H==W-1
        factors.append((U,V,H))
        costs.append(p**(e-1))

    def calc(cap):
        # Direct sum with each subset turned on or off.
        direct = 0
        for mask in product((0,1),repeat=3):
            d = prod(p**flag for p,flag in zip(primes,mask))
            cost = prod(n**flag for n,flag in zip(costs,mask))
            if cost<=cap:
                direct += (-1)**(3-sum(mask))*(d*cost)**2
        # Expansion into U,V,H. Only the H choice consumes the repeated prime.
        expanded = sum(prod(row[j] for row,j in zip(factors,choices))
                       for choices in product(range(3),repeat=3)
                       if prod(n for n,j in zip(costs,choices) if j==2)<=cap)
        assert direct==expanded
        return direct
    assert calc(1)==-8640 and calc(7)==20736000
    return dict(discriminant=D, tuple=t, determinant=m, norms=Y, middle=ell,
                UVH={p:list(map(str,row)) for p,row in zip(primes,factors)},
                core_mixed={"cap_one":calc(1),"cap_seven":calc(7)})


def main():
    report = {p:dict(regular=regular(p),primitive=unit_chart(p),
                     exceptional=exceptional(p)) for p in (5,7)}
    report["field"] = field_example()
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
