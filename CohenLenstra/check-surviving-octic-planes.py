"""Check the surviving four-line family, its exact conditional density, and its marked ideals."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import comb, gcd, isqrt
import subprocess


# Homogeneous polynomials are stored as coefficients of s^i t^(degree-i).
NORMS = (
    (6561, -17280, 11730, -3200, 225),
    (15309, -17280, -21270, 3200, 525),
    (81, 0, 90, 0, 25),
    (405, 0, -1150, 0, 125),
)
COORDINATES = (
    (-189, 380, -35), (1161, -2000, -215), (0, 2, 0), (5, 0, -25),
)
PRIMES = (2, 3, 5, 7, 11, 29, 43, 71, 109, 149, 157, 173, 1279, 2161, 112481)


def product(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return tuple(result)


BRANCH = tuple(5*x for x in product((729, 0, 130, 0, 25), (729, 0, -2430, 0, 25)))


def value(poly, s, t):
    return sum(c*s**i*t**(len(poly)-1-i) for i, c in enumerate(poly))


def affine(poly, z):
    result = 0
    for c in reversed(poly):
        result = result*z+c
    return result


def coprime_pairs(values):
    return all(gcd(a,b) == 1 for a,b in combinations(values,2))


def determinant(matrix):
    """Bareiss elimination on a copy. Divisions are exact, including after row swaps."""
    a = [row.copy() for row in matrix]
    sign, previous = 1, 1
    for k in range(len(a)-1):
        pivot_row = next((i for i in range(k,len(a)) if a[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            a[k],a[pivot_row] = a[pivot_row],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                numerator = a[i][j]*pivot-a[i][k]*a[k][j]
                a[i][j], remainder = divmod(numerator,previous)
                assert not remainder
            a[i][k] = 0
        previous = pivot
    return sign*a[-1][-1]


def binary_resultant(f, g):
    """Keep the formal degrees. A leading zero can be a root at infinity."""
    n, m = len(f)-1, len(g)-1
    matrix = []
    for poly, shifts in ((f,m),(g,n)):
        for j in range(shifts):
            matrix.append([0]*j + list(reversed(poly)) + [0]*(shifts-1-j))
    return determinant(matrix)


def pari_resultants(gp):
    """Independently check the determinants after moving infinity to (1,1)."""
    def form(poly):
        assert sum(poly) != 0
        degree = len(poly)-1
        terms = [f"({c})*x^{i}*(x+1)^{degree-i}" for i,c in enumerate(poly) if c]
        return "(" + "+".join(terms) + ")"

    pairs = [pair for family in (NORMS,COORDINATES) for pair in combinations(family,2)]
    program = "".join(f"print(abs(polresultant({form(f)},{form(g)},x)))\n" for f,g in pairs)
    run = subprocess.run([gp,"-qf"],input=program+"quit\n",capture_output=True,text=True,check=True)
    assert not run.stderr
    assert list(map(int,run.stdout.splitlines())) == [abs(binary_resultant(f,g)) for f,g in pairs]


def resultant_support():
    assert all(all(p % q for q in range(2,isqrt(p)+1)) for p in PRIMES)
    supports = {}
    all_primes = set()
    for name, polys in (("norm",NORMS),("coordinate",COORDINATES)):
        for i,j in combinations(range(4),2):
            r = abs(binary_resultant(polys[i],polys[j]))
            assert r > 0
            factors = []
            for p in PRIMES:
                if r % p == 0:
                    factors.append(p)
                    while r % p == 0:
                        r //= p
            assert r == 1
            all_primes.update(factors)
            supports[f"{name}_{i+1}_{j+1}"] = factors
    assert all_primes == set(PRIMES)
    return supports


def positive_on_sector(poly):
    """Coefficients after s=543u+545v and t=1000(u+v)."""
    degree = len(poly)-1
    coefficients = [0]*(degree+1)
    for i, c in enumerate(poly):
        for j in range(i+1):
            for k in range(degree-i+1):
                coefficients[j+k] += (c*comb(i,j)*543**(i-j)*545**j
                                      *1000**(degree-i)*comb(degree-i,k))
    return all(c>0 for c in coefficients)


def sector_checks():
    for h in NORMS:
        assert positive_on_sector(h)
        assert positive_on_sector(tuple(a-b for a,b in zip(BRANCH,product(h,h))))
    for i,y in enumerate(COORDINATES):
        signed = tuple(-a for a in y) if i == 3 else y
        assert positive_on_sector(signed)
    return [str(Fraction(value(COORDINATES[0],s,1000),
                         value(COORDINATES[1],s,1000))) for s in (543,545)]


def local_counts(p):
    """Count allowed lifts of each projective direction to precision p^2."""
    allowed, kept = 0, 0
    bad_roots = set()
    derivative = tuple(i*c for i,c in enumerate(BRANCH) if i)
    for z in range(p+1):
        # z=p is the direction (1,0), using the opposite affine chart.
        def at(poly):
            return poly[-1] if z == p else affine(poly,z)

        branch = at(BRANCH)
        lifts = p
        if branch % p == 0:
            deriv = BRANCH[-2] if z == p else at(derivative)
            if deriv % p:
                lifts = p-1
            elif branch % (p*p) == 0:
                lifts = 0
        bad = any(sum(at(f) % p == 0 for f in family) >= 2 for family in (NORMS,COORDINATES))
        if bad:
            bad_roots.add(z)
        else:
            kept += lifts
        allowed += lifts
    assert kept > 0
    return kept, allowed, bad_roots


def exhaustive_local_check(p, kept, allowed):
    """Use affine vectors at p^2 for an independent check at the small odd primes."""
    m = p*p
    squarefree = good = 0
    for s in range(m):
        for t in range(m):
            if value(BRANCH,s,t) % m == 0:
                continue
            squarefree += 1
            bad = any(sum(value(f,s,t) % p == 0 for f in family) >= 2 for family in (NORMS,COORDINATES))
            good += not bad
    assert (good,squarefree) == (p*(p-1)*kept,p*(p-1)*allowed)


def local_table():
    # The fixed parity is s odd and t even. All norms are odd and only Y_3 is even.
    assert value(BRANCH,1,0) % 4 == 1
    assert [value(h,1,0)%2 for h in NORMS] == [1,1,1,1]
    assert [value(y,1,0)%2 for y in COORDINATES] == [1,1,0,1]
    fraction, table, bad_roots = Fraction(1), {}, {}
    for p in PRIMES[1:]:
        kept, allowed, bad = local_counts(p)
        fraction *= Fraction(kept,allowed)
        table[p] = {"kept_lifts":kept,"squarefree_lifts":allowed,"bad_directions":len(bad)}
        bad_roots[p] = bad
        if p <= 11:
            exhaustive_local_check(p,kept,allowed)
    return str(fraction),table,bad_roots


PARI_CHECK = r"""
testfield(s,t) = {
  my(U=5*s^2+27*t^2,N=5*s^2-27*t^2,V=10*s*t,G=(5*U^2-7*V^2)*(U^2-27*V^2),D=-4*G);
  if(isfundamental(D)!=issquarefree(G),error("squarefree and fundamental disagree"));
  if(!isfundamental(D),return());
  my(cubics=[[-7*V,-U,3*V,5*U],[2*V,-N,6*V,5*N],[2*s*t,-5*s^2+9*t^2,-90*s*t,25*s^2-3645*t^2],[5*t^2-25*s^2,30*s*t,5*s^2-81*t^2,-54*s*t]]);
  my(vectors=[[-2,1,-1,0],[-4,1,-1,0],[1,0,0,1],[1,0,0,1]]);
  my(classes=vector(4),norms=vector(4),coords=vector(4),traces=vector(4));
  for(i=1,4,
    my(A=cubics[i][1],B=cubics[i][2],C=cubics[i][3],E=cubics[i][4]);
    my(a=B^2-A*C,b=B*C-A*E,c=C^2-B*E,T=vectors[i],x=T[1],y=T[2],z=T[3],w=T[4]);
    if(b^2-4*a*c!=D || x*w-y*z!=1,error("form and basis"));
    my(h=a*x^2+b*x*y+c*y^2,j=2*a*x*z+b*(x*w+y*z)+2*c*y*w);
    my(A2=A*x^3+3*B*x^2*y+3*C*x*y^2+E*y^3);
    my(B2=A*x^2*z+B*(x^2*w+2*x*y*z)+C*(2*x*y*w+y^2*z)+E*y^2*w);
    if((2*h*B2-A2*j)^2-D*A2^2!=4*h^3 || 4*h^2>=-D,error("least ideal certificate"));
    classes[i]=qfbred(Qfb(a,b,c));
    if(Vec(classes[i])[1]!=h || qfbpow(classes[i],3)!=qfbpow(classes[i],0),error("independent Gauss check"));
    norms[i]=h;coords[i]=abs(A2);traces[i]=abs(2*h*B2-A2*j)
  );
  my(forms=Set(concat(classes,vector(4,i,qfbpow(classes[i],-1)))));
  my(keep=1);
  for(i=1,4,for(j=i+1,4,if(gcd(norms[i],norms[j])!=1 || gcd(coords[i],coords[j])!=1,keep=0)));
  my(P=qfbcomp(classes[1],classes[2]),M=qfbcomp(classes[1],qfbpow(classes[2],-1)));
  if(#forms!=8 || Set([P,qfbpow(P,-1),M,qfbpow(M,-1)])!=Set([classes[3],qfbpow(classes[3],-1),classes[4],qfbpow(classes[4],-1)]),error("plane closure"));
  print([s,t,D,norms,coords,traces,keep])
};
"""


def survives(X, d, norms, coords, traces):
    for i,j in combinations(range(4),2):
        a,b = norms[i],norms[j]
        v = gcd(coords[i],coords[j])
        m,n = coords[i]//v,coords[j]//v
        common = gcd(a,b)
        remainder = common
        ramified = minus = plus = 1
        for p in PRIMES:
            if remainder % p:
                continue
            part = 1
            while remainder % p == 0:
                part *= p
                remainder //= p
            assert p > 2
            if d % p == 0:
                assert part == p and v % p == 0
                ramified *= p
            elif (n*traces[i]-m*traces[j]) % p == 0:
                assert (n*traces[i]-m*traces[j]) % part**3 == 0
                minus *= part
            else:
                assert (n*traces[i]+m*traces[j]) % part**3 == 0
                plus *= part
        assert remainder == 1 and ramified*minus*plus == common
        w = max(minus,plus)
        short = (a*b)**60 <= X**49
        large_norm = (ramified**2*w)**60 >= X**16
        both = (ramified*w)**60*v**40 >= X**11 and (ramified*w**2*v**3)**60 >= X**31
        if short or large_norm or both:
            return False
    return True


def field_checks(gp, maximum, bad_roots):
    candidates = [(s,t) for t in range(2,maximum+1,2)
                  for s in range(543*t//1000+1,(545*t-1)//1000+1,1) if s%2]
    program = PARI_CHECK + "\ninputs=" + json.dumps(candidates) + ";\n"
    program += "iferr(for(i=1,#inputs,testfield(inputs[i][1],inputs[i][2])),e,print(e);quit(1));\nquit\n"
    run = subprocess.run([gp,"-qf"],input=program,capture_output=True,text=True,check=True)
    assert not run.stderr,run.stderr[-500:]
    rows = [json.loads(line) for line in run.stdout.splitlines()]
    seen, primitive, surviving = set(), set(), set()
    count = 0
    example = None
    for s,t,D,norms,coords,traces,keep in rows:
        assert gcd(s,t) == 1 and D == -4*value(BRANCH,s,t)
        assert norms == [value(f,s,t) for f in NORMS]
        assert coords == [abs(value(f,s,t)) for f in COORDINATES]
        good = coprime_pairs(norms) and coprime_pairs(coords)
        by_residue = all((s*pow(t,-1,p)%p if t%p else p) not in residues
                         for p,residues in bad_roots.items())
        assert keep == good == by_residue
        seen.add(D)
        X = 1 << ((-D-1).bit_length()-1)
        retained = survives(X,-D,norms,coords,traces)
        if retained:
            surviving.add(D)
        if good:
            primitive.add(D)
            count += 1
            assert retained
            if example is None:
                example = {"s":s,"t":t,"D":D,"norms":norms,"absolute_coordinates":coords}
    return {"maximum_parameter_t":maximum,"parameters":len(candidates),
            "squarefree_parameters":len(rows),"distinct_fields":len(seen),"primitive_parameters":count,
            "distinct_primitive_fields":len(primitive),"distinct_surviving_fields":len(surviving),
            "first_primitive_example":example}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp", help="path to the PARI/GP executable")
    parser.add_argument("--max-t", type=int, default=2400)
    args = parser.parse_args()
    if args.max_t < 2:
        parser.error("max-t must be at least 2")
    support = resultant_support()
    pari_resultants(args.gp)
    endpoints = sector_checks()
    fraction,table,bad = local_table()
    fields = field_checks(args.gp,args.max_t,bad)
    print(json.dumps({"conditional_fraction":fraction,"ratio_image_endpoints":endpoints,
                      "resultant_prime_support":support,"local_counts":table,"fields":fields},indent=2))


if __name__ == "__main__":
    main()
