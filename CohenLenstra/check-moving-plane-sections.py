"""Check two short elements of each product ideal in the moving three-torsion family."""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import gcd, lcm
import subprocess


SLOPES = tuple(map(F, ("25/51","26/53","30/61","36/73","1/2","37/73","31/61","27/53","26/51")))


def integer(x):
    assert x == int(x)
    return int(x)


def multiply(a, b, G):
    return a[0]*b[0]-G*a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def norm(a, G):
    return a[0]**2+G*a[1]**2


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def extended(a, b):
    if b == 0:
        return abs(a), 1 if a >= 0 else -1, 0
    g,x,y = extended(b,a%b)
    return g,y,x-(a//b)*y


def shortest(generators, index, G):
    """Compute a lattice basis and Gauss-reduce it in the metric diag(1,G)."""
    assert gcd(*(det(a,b) for a,b in combinations(generators,2))) == index
    r,g = 0,0
    for u,v in generators:
        h,i,j = extended(g,v)
        r,g = i*r+j*u,h
    assert g>0 and index%g == 0
    a,b = (index//g,0),(r%(index//g),g)
    while True:
        if norm(b,G)<norm(a,G):
            a,b = b,a
        aa = norm(a,G)
        dot = a[0]*b[0]+G*a[1]*b[1]
        if 2*abs(dot) <= aa:
            return a
        q = (2*dot+aa)//(2*aa)
        b = b[0]-q*a[0],b[1]-q*a[1]


def field(v,x,y):
    l = 10*v.denominator**2
    Y = l*y
    k = F(36,5)*(1-8*v*v+28*v**4)
    U,N,V = x*x+k*Y*Y,x*x-k*Y*Y,2*x*Y
    B,E = 4*(1-v*v),(4*v*v-36)/5
    b,e = 32*v*v-2,(18-32*v*v)/5
    P,Q = F(16,5)*(3-v)*(1+v)**3,F(16,5)*(3+v)*(1-v)**3
    G = integer(5*(U*U-P*V*V)*(U*U-Q*V*V))
    A,C = 2*k-4*B*E,-2*k-4*b*e
    a,c = integer(U*U-B*E*V*V),integer(N*N-b*e*V*V)
    j,h = integer(32*U*V),integer(-16*N*V)
    assert a == x**4+A*x*x*Y*Y+k*k*Y**4
    assert c == x**4+C*x*x*Y*Y+k*k*Y**4
    assert j%2==h%2==0 and G%4==1 and A!=C
    alpha = (integer(-a*U-E*V*j/2),integer(E*V))
    beta = (integer(-c*N-e*V*h/2),integer(e*V))
    assert norm(alpha,G)==a**3 and norm(beta,G)==c**3
    return G,k,Y,A,C,a,c,j,h,alpha,beta


def product_line(x, values, sign):
    G,k,Y,A,C,a,c,j,h,alpha,beta = values
    h *= sign
    product = multiply(alpha,(beta[0],sign*beta[1]),G)
    N = a*c
    assert norm(product,G)==N**3
    ideal = [(N,0),(-a*(h//2),a),(-c*(j//2),c),(j*h//4-G,-(j+h)//2)]
    gamma = shortest(ideal,N,G)
    small = integer(F(norm(gamma,G),N))
    cube = multiply(multiply(gamma,gamma,G),gamma,G)
    raw = multiply(cube,(product[0],-product[1]),G)
    raw = tuple(integer(F(e,N**3)) for e in raw)
    assert norm(raw,G)==small**3
    L,M = 64+32*sign,64-32*sign
    p,q = L*x*x+M*k*Y*Y,M*x*x+L*k*Y*Y
    u = (L*L+M*M)*k-L*M*C
    delta = A-C
    k0,k1 = delta*x*Y,delta*q
    r0 = -64*delta*x*x*Y*Y*(x*x+k*Y*Y)+p*a
    r1 = x*Y*(-64*delta*(x*x+k*Y*Y)*q+u*a)
    assert r0+k0*j==p*a and r0+k0*h==p*c
    assert r1+k1*j==x*Y*u*a and r1+k1*h==x*Y*(u-delta*L*M)*c
    assert r0*k1-r1*k0==delta*L*M*a*c
    # Multiplication by gcd(a,c) puts the intersection into the product ideal.
    denoms = [F(v).denominator for v in (r0/2,k0,r1/2,k1,p/2,x*Y*u/2,x*Y*(u-delta*L*M)/2)]
    scale = lcm(*denoms)*gcd(a,c)
    vectors = [(integer(scale*r0/2),integer(scale*k0)),(integer(scale*r1/2),integer(scale*k1))]
    assert det(*vectors) != 0
    assert all(det(w,z)%N==0 for w in vectors for z in ideal)
    sizes = [norm(w,G) for w in vectors]
    assert G*N <= small*max(sizes) and small*N <= min(sizes)
    return small,abs(2*raw[0]),abs(raw[1])


def passes(X,d,f,g):
    a,b = f[0],g[0]
    y,z = f[2],g[2]
    v = gcd(y,z)
    common = gcd(a,b)
    while common%2==0:
        common//=2
    r = gcd(common,d)
    split = common//r
    m,n = y//v,z//v
    minus = gcd(split,n*f[1]-m*g[1])
    plus = gcd(split,n*f[1]+m*g[1])
    assert minus*plus==split and v%r==0
    w = max(minus,plus)
    short = (a*b)**60 <= X**49
    large = (r*r*w)**60 >= X**16
    both = (r*w)**60*v**40 >= X**11 and (r*w*w*v**3)**60 >= X**31
    return not short,not (short or large or both)


def pari_fields(gp, rows):
    # PARI tests fundamental discriminants and composes the original two reduced forms.
    data = [[i,-4*f[0],f[5],f[7],f[6],f[8]] for i,(_,_,_,f) in enumerate(rows)]
    proc = r"""
check(v) = {
  my(i=v[1],D=v[2],a=v[3],b=v[4],c=v[5],h=v[6]);
  if(!isfundamental(D),return());
  my(P=Qfb(a,b,(b^2-D)/(4*a)),Q=Qfb(c,h,(h^2-D)/(4*c)),id=qfbpow(P,0));
  if(qfbred(P)!=P || qfbred(Q)!=Q || qfbpow(P,3)!=id || qfbpow(Q,3)!=id,error("base classes"));
  my(K=qfbcomp(P,qfbpow(Q,-1)),J=qfbcomp(P,Q));
  if(#Set([P,Q,K,J,qfbpow(P,-1),qfbpow(Q,-1),qfbpow(K,-1),qfbpow(J,-1)])!=8,error("plane"));
  print([i,component(K,1),component(J,1)])
};
"""
    proc += "\ninputs="+json.dumps(data)+";\niferr(for(i=1,#inputs,check(inputs[i])),e,print(e);quit(1));\nquit\n"
    r = subprocess.run([gp,"-qf"],input=proc,capture_output=True,text=True,check=True)
    assert not r.stderr,r.stderr
    return [json.loads(line) for line in r.stdout.splitlines()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp",default="gp")
    args = parser.parse_args()
    rows = []
    for v in SLOPES:
        for y in range(2,17,2):
            l = 10*v.denominator**2
            lo,hi = (l*y+19)//20,l*y//16
            for x in range(lo+(lo%2==0),min(hi,lo+11)+1,2):
                rows.append((v,x,y,field(v,x,y)))
    checked = pari_fields(args.gp,rows)
    stats = {str(v):{"fields":0,"six_norm_products_pass":0,"six_complete_pairs_pass":0,
                     "first_pair_pass":0} for v in SLOPES}
    examples,fields = {},set()
    for i,hm,hp in checked:
        v,x,y,f = rows[i]
        G,k,Y,A,C,a,c,j,h,alpha,beta = f
        assert -4*G not in fields
        fields.add(-4*G)
        minus,plus = product_line(x,f,-1),product_line(x,f,1)
        assert (minus[0],plus[0])==(hm,hp)
        lines = [(a,abs(2*alpha[0]),abs(alpha[1])),(c,abs(2*beta[0]),abs(beta[1])),minus,plus]
        X = 1<<((4*G-1).bit_length()-1)
        tests = [passes(X,4*G,u,w) for u,w in combinations(lines,2)]
        passed = (all(z[0] for z in tests),all(z[1] for z in tests))
        counts = stats[str(v)]
        counts["fields"]+=1
        counts["six_norm_products_pass"]+=passed[0]
        counts["six_complete_pairs_pass"]+=passed[1]
        counts["first_pair_pass"]+=tests[0][1]
        category = "all_pass" if passed[1] else "excluded"
        if category not in examples:
            examples[category] = {"slope":str(v),"x":x,"y":y,"D":-4*G,"X":X,
                                  "least_norms":[z[0] for z in lines],
                                  "coordinates":[z[2] for z in lines],"pairs":tests}
    totals = {k:sum(s[k] for s in stats.values()) for k in next(iter(stats.values()))}
    print(json.dumps({"parameters":len(rows),"distinct_fundamental_fields":len(fields),
                      "slopes":stats,"totals":totals,"examples":examples},indent=2))


if __name__ == "__main__":
    main()
