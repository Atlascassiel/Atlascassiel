"""Independent exact checks for the rank-two change of variables. Standard library only."""
from fractions import Fraction as F
from itertools import permutations
import json
from math import prod
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parent


class Dual:
    """A rational value with seven first derivatives, using the product and chain rules."""
    def __init__(self, v, gradient=None):
        self.v = F(v)
        self.g = tuple(gradient) if gradient is not None else (F(0),)*7

    def __add__(self, other):
        b = dual(other)
        return Dual(self.v + b.v, (x+y for x,y in zip(self.g,b.g)))

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.v, (-x for x in self.g))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        b = dual(other)
        return Dual(self.v*b.v, (x*b.v + self.v*y for x,y in zip(self.g,b.g)))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = dual(other)
        return Dual(self.v/b.v, ((x*b.v-self.v*y)/(b.v*b.v) for x,y in zip(self.g,b.g)))

    def __pow__(self, k):
        assert isinstance(k,int) and k >= 0
        return prod([self]*k, start=Dual(1))


def dual(a):
    return a if isinstance(a,Dual) else Dual(a)


def determinant(matrix):
    a = [list(row) for row in matrix]
    out = F(1)
    for j in range(len(a)):
        i = next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None:
            return F(0)
        if i != j:
            a[i],a[j] = a[j],a[i]
            out = -out
        out *= a[j][j]
        for i in range(j+1,len(a)):
            ratio = a[i][j]/a[j][j]
            a[i] = [x-ratio*y for x,y in zip(a[i],a[j])]
    return out


def coordinates(values, delta):
    """Map seven input coordinates to (D, lambda_2, lambda_3, lambda_4) and back."""
    v,a,b,c,x,y,z = [Dual(t,(F(i==j) for j in range(7))) for i,t in enumerate(values)]
    m = a*b*c-v**3
    if not m.v:
        return False
    norms = [(a*y*z-v*x**2)/m,(b*z*x-v*y**2)/m,(c*x*y-v*z**2)/m]
    if not all(t.v for t in norms):
        return False
    u = (v*(x**3*b*c+y**3*a*c+z**3*a*b)-x*y*z*(2*a*b*c+v**3))/m**2
    D = (u**2-4*prod(norms))/v**2
    if not D.v:
        return False
    k = (D-delta**2)/4

    def mul(r,s):
        h,t = r
        j,l = s
        return (h*j+k*t*l,h*l+t*j+delta*t*l)

    def conj(r):
        return (r[0]+delta*r[1],-r[1])

    def norm(r):
        return mul(r,conj(r))[0]

    def scale(r,s):
        return (r[0]*s,r[1]*s)

    def divide(r,s):
        return tuple(z/norm(s) for z in mul(r,conj(s)))

    beta = ((u-delta*v)/2,v)
    L = []
    for q,n,Y in zip((a,b),(x,y),norms):
        w = (2*Y*n+u*q)/v
        L.append(((w-delta*q)/(2*Y),q/Y))
    L.append(divide(beta,mul(L[0],L[1])))
    seven = [D] + [t for pair in L for t in pair]
    jac = determinant([t.g for t in seven])
    assert abs(jac) == F(2)/m.v**2, (values,jac)
    Y = [norm(t) for t in L]
    assert all((g.v,g.g) == (h.v,h.g) for g,h in zip(Y,norms))
    B = mul(mul(L[0],L[1]),L[2])
    alpha = [scale(L[i],Y[i]) for i in range(2)]
    alpha.append(divide(mul(mul(B,B),B),mul(*alpha)))
    recovered = [B[1]] + [r[1] for r in alpha] + [mul(B,conj(r))[1]/s for r,s in zip(alpha,Y)]
    assert [g.v for g in recovered] == list(values)
    assert all(g.g == tuple(F(i==j) for j in range(7)) for i,g in enumerate(recovered))
    return True


def det_along(D,delta,other,T):
    """Independent formula for m as a polynomial in the free coordinate T."""
    a,b,c,d,h = other
    L,M,H = (a+T,c),(b+T,d),(h,T)
    def multiply(*terms):
        r,s = 1,0
        for x,y in terms:
            r,s = r*x+((D-delta**2)//4)*s*y,r*y+s*x+delta*s*y
        return s
    return c*d*multiply(L,L,M,M,H,H,H) - multiply(L,M,H)**3


def local_checks():
    records = []
    for p in (2,3,5,7,11,13):
        modulus = 16 if p == 2 else p*p
        discs = [n for n in range(modulus) if (n%4 == 1 or n%16 in (8,12))] if p == 2 else list(range(1,modulus))
        mass = F(len(discs),modulus) * (2 if p == 2 else 1)
        assert mass == 1-F(1,p*p)
        types = set()
        for D in discs:
            delta = D%2 if p == 2 else 0
            k = ((D-delta**2)//4 if p == 2 else D*pow(4,-1,p)) % p
            def norm(h,t):
                return (h*h+delta*h*t-k*t*t) % p
            units = sum(norm(h,t)!=0 for h in range(p) for t in range(p))
            if D%p == 0:
                types.add("ramified")
                ideal_sum = 1+F(1,p)
            elif any(not norm(h,1) for h in range(p)):
                types.add("split")
                ideal_sum = 1+F(2,p-1)
            else:
                types.add("inert")
                ideal_sum = 1
            assert F(units,p*p)*ideal_sum == 1-F(1,p*p)
        assert len(types)==3
        records.append(dict(prime=p, residues=len(discs), modulus=modulus,
                            cases=sorted(types), factor=str(mass**4)))
    return records


def main():
    rng = Random(45131)
    report = json.loads((ROOT/"RankTwoReconstructionCheck.json").read_text())
    tested = 0
    for d,row in report["examples"].items():
        t = row["canonical"]
        for order in permutations(range(3)):
            values = (t[0],*(t[1+i] for i in order),*(t[4+i] for i in order))
            assert coordinates(values,int(d)%2)
            tested += 1
    random_count = 0
    for _ in range(80):
        values = tuple(rng.choice((-1,1))*rng.randint(1,40) for _ in range(7))
        for delta in (0,1):
            random_count += int(coordinates(values,delta))
    assert random_count >= 150
    polys = 0
    for D in (-45131,-8,-4,5,8,12,13,16):
        for _ in range(8):
            pars = [rng.randint(-20,20) for _ in range(5)]
            rows = [det_along(D,D%2,pars,t) for t in range(11)]
            for _ in range(9):
                rows = [y-x for x,y in zip(rows,rows[1:])]
            assert rows == [-362880,-362880]
            polys += 1
    print(json.dumps(dict(field_permutations=tested,additional_jacobians=random_count,
                          inverse_composition="values and all 49 derivatives",
                          degree_nine_checks=polys, local_examples=local_checks(),
                          real_factor_times_zeta_factor="pi^6/108 * (6/pi^2)^4 = 12/pi^2"),indent=2))


if __name__ == "__main__":
    main()
