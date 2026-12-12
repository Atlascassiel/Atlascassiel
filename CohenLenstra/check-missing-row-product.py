from fractions import Fraction as Fr
from itertools import product
import json
summary={'product_identity':0,'unit_cases':0,'actual':0,'changed':0,'zero_equivalence':0,'progression_steps':0}
for a,b,c,v,x,y,z in product(range(-3,4),repeat=7):
 m=a*b*c-v**3
 U=a*y*z-v*x*x
 V=b*x*z-v*y*y
 W=c*x*y-v*z*z
 assert a*(b*x*z*W+c*x*y*V-V*W)==y*z*(m*x*x-v*v*U)
 summary['product_identity']+=1
for p in (5,11,17,23,29,41,47,59,71,107):
 d=7
 r=d*p
 f={j:(Fr(2) if j==1 else Fr(p-3,p-2)) for j in range(1,p)}
 assert sum(f.values())==p-1
 for step in range(1,p):
  for h in range(1,p):
   L=[(1+step*k)%p for k in range(h+1) if (1+step*k)%p]
   assert sum(f[j] for j in L)/len(L)-1==Fr(p-1-len(L),(p-2)*len(L))
   summary['progression_steps']+=1
 for a,b,v in product(range(1,min(6,p)),repeat=3):
  if any(t%7==0 or t%p==0 for t in (a,b,v)):continue
  c=v**3*pow(a*b,-1,r)%r + r
  assert (a*b*c-v**3)%r==0
  # Keep an actual line at d. Arrange the examples by CRT.
  for ell in range(1,7):
   if (a*ell**3-b)%7:continue
   k=v*pow(a*ell,-1,7)%7
   for t in range(1,p):
    x=1
    y=t+p*((ell-t)*pow(p,-1,7)%7)
    z=v*pow(a*y,-1,r)%r
    assert z%7==k
    m=a*b*c-v**3
    H,V,W=a*y*z-v*x*x,b*x*z-v*y*y,c*x*y-v*z*z
    assert H%r==m%r==V%d==W%d==0
    H//=r
    V//=d
    W//=d
    s=m//r
    assert a*(b*x*z*W+c*x*y*V-d*V*W)==p*y*z*(s*x*x-v*v*H)
    j=a*y**3*pow(b*x**3,-1,p)%p
    assert (d*V+(j-1)*b*x*z)%p==0
    assert (d*W*j-(j-1)*c*x*y)%p==0
    assert (V%p==0)==(W%p==0)==(j==1)
    assert (d*V*j+(j-1)*v*y*y)%p==0
    assert (d*W-(j-1)*v*z*z)%p==0
    V0,W0=V%p,W%p
    i,k0=(V-V0)//p,(W-W0)//p
    rhs=p*y*z*(s*x*x-v*v*H)-a*(v*y*y*W0+v*z*z*V0+d*V0*W0)
    assert rhs%p==0
    assert a*((v*z*z+d*W0)*i+(v*y*y+d*V0)*k0+d*p*i*k0)==rhs//p
    assert (v*z*z+d*W0)%p and (v*y*y+d*V0)%p
    summary['actual' if j==1 else 'changed']+=1
    summary['unit_cases']+=1
    summary['zero_equivalence']+=1
assert 92*(-14)+498*20+35*(-14)*20 == -1128
for modulus in (5,25):
 solutions=[(i,k) for i,k in product(range(modulus),repeat=2) if (92*i+498*k+35*i*k+1128)%modulus==0]
 assert len(solutions)==len({i for i,k in solutions})==modulus
 summary['pairs_mod_'+str(modulus)]=len(solutions)
print(json.dumps(summary,indent=2,sort_keys=True))
