"""Verify the two local certificates and sample fields from their common congruence class."""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import runpy
import subprocess


ROOT = Path(__file__).resolve().parent


def common_projective(a,b,p):
    if not (a[-1] or b[-1]):
        return True
    a,b = list(a),list(b)
    while a and not a[-1]:
        a.pop()
    while b and not b[-1]:
        b.pop()
    while len(b)>1:
        inv = pow(b[-1],-1,p)
        while len(a)>=len(b):
            k,d = a[-1]*inv%p,len(a)-len(b)
            for i,c in enumerate(b):
                a[i+d] = (a[i+d]-k*c)%p
            while a and not a[-1]:
                a.pop()
        a,b = b,a
    return not b and len(a)>1


def at_direction(mat,u,w,p):
    n = len(mat)-1
    return tuple(sum(row[j]*u**(n-i)*w**i for i,row in enumerate(mat))%p
                 for j in range(len(mat[0])))


def modular_checks(gp):
    proc = subprocess.run([gp,"-qf",str(ROOT/"check-moving-plane-sieve.gp")],capture_output=True,text=True,check=True)
    assert not proc.stderr,proc.stderr
    minus,plus,seven,nineteen = [json.loads(z) for z in proc.stdout.splitlines()]
    a,c = [729,0,2370,0,25],[729,0,-1470,0,25]
    f,g = [729,0,-2430,0,25],[729,0,130,0,25]
    branch = [sum(f[i]*g[k-i] for i in range(5) if 0<=k-i<=4) for k in range(9)]
    for p in [7,19]:
        directions = [(1,j) for j in range(p)]+[(0,1)]
        sets = [[(at_direction(m,u,w,p),at_direction(y,u,w,p)) for u,w in directions] for m,y in [minus,plus]]
        if p==7:
            bad = sum(common_projective(h,tuple(x%p for x in b),p) for group in sets
                      for h,_ in group for b in (a,c,branch))
            assert [48,bad]==seven==[48,0]
        else:
            counts = [0]*4
            for hn,yn in sets[0]:
                for hp,yp in sets[1]:
                    n = not common_projective(hn,hp,p)
                    y = not common_projective(yn,yp,p)
                    counts[int(n)+2*int(y)]+=1
            assert counts==nineteen==[0,9,55,336]
    return {"mod_7_tests":48,"mod_7_failures":0,"mod_19_direction_pairs":400,
            "mod_19_neither":0,"mod_19_only_norms":9,"mod_19_only_coordinates":55,"mod_19_both":336}


def field_checks(gp):
    old = runpy.run_path(str(ROOT/"check-moving-plane-sections.py"))
    slopes = tuple(map(F,("1/2","3434/7001","3567/7001","3435/7003","3568/7003")))
    rows,inputs = [],[]
    for j,v in enumerate(slopes):
        assert v.denominator%7 and v.denominator%19 and (2*v.numerator-v.denominator)%133==0
        l = 10*v.denominator**2
        P,Q = F(16,5)*(3-v)*(1+v)**3,F(16,5)*(3+v)*(1-v)**3
        for y in range(2,17,2):
            Y = l*y
            lo,hi = (Y+19)//20,Y//16
            for x in range(lo+(lo%2==0),min(hi,lo+7)+1,2):
                vals = old["field"](v,x,y)
                G,k,_,A,C,a,c,b,h,_,_ = vals
                U,V = x*x+k*Y*Y,2*x*Y
                f,g = old["integer"](U*U-P*V*V),old["integer"](U*U-Q*V*V)
                assert G==5*f*g and G%4==1
                inputs.append([j+1,len(rows),5*f,g,a,b,c,h])
                rows.append((v,x,y,vals))
    # Cap the number of exact examples per slope. Store every successfully selected index.
    proc = r"""
checkrow(w) = {
  my(j=w[1],a=w[5],b=w[6],c=w[7],h=w[8],D=-4*w[3]*w[4]);
  if(done[j]>=3,return());
  if(gcd(w[3],w[4])!=1 || !issquarefree(w[3]) || !issquarefree(w[4]),return());
  my(P=Qfb(a,b,(b^2-D)/(4*a)),Q=Qfb(c,h,(h^2-D)/(4*c)),id=qfbpow(P,0));
  if(qfbred(P)!=P || qfbred(Q)!=Q || qfbpow(P,3)!=id || qfbpow(Q,3)!=id,error("base classes"));
  my(M=qfbcomp(P,qfbpow(Q,-1)),T=qfbcomp(P,Q));
  if(#Set([P,Q,M,T,qfbpow(P,-1),qfbpow(Q,-1),qfbpow(M,-1),qfbpow(T,-1)])!=8,error("plane"));
  done[j]++;print([w[2],component(M,1),component(T,1)])
};
"""
    proc += "\ndone=vector(5);inputs="+json.dumps(inputs)+";\niferr(for(i=1,#inputs,checkrow(inputs[i])),e,print(e);quit(1));\nquit\n"
    r = subprocess.run([gp,"-qf"],input=proc,capture_output=True,text=True,check=True)
    assert not r.stderr,r.stderr
    groups = {str(v):[] for v in slopes}
    seen = set()
    passed = 0
    for line in r.stdout.splitlines():
        i,hm,hp = json.loads(line)
        v,x,y,vals = rows[i]
        G,_,_,_,_,a,c,_,_,alpha,beta = vals
        minus,plus = old["product_line"](x,vals,-1),old["product_line"](x,vals,1)
        assert (minus[0],plus[0])==(hm,hp)
        labels = [(a,abs(2*alpha[0]),abs(alpha[1])),(c,abs(2*beta[0]),abs(beta[1])),minus,plus]
        X = 1<<((4*G-1).bit_length()-1)
        ok = all(old["passes"](X,4*G,u,w)[1] for u,w in combinations(labels,2))
        passed += ok
        assert G not in seen
        seen.add(G)
        groups[str(v)].append({"x":x,"y":y,"D":-4*G,"all_six_pass":ok,
                               "least_norms":[z[0] for z in labels],"coordinates":[z[2] for z in labels]})
    assert all(len(xs)==3 for xs in groups.values())
    return {"slopes":len(slopes),"selected_distinct_fields":len(seen),"all_six_pass":passed,
            "selection":"first three squarefree inputs per slope in loop order","fields_by_slope":groups}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp",default="gp")
    args = parser.parse_args()
    print(json.dumps({"finite_certificates":modular_checks(args.gp),"field_checks":field_checks(args.gp)},indent=2))


if __name__ == "__main__":
    main()
