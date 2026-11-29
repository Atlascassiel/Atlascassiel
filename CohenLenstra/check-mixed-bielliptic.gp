\\ Two elliptic quotient maps, rational torsion and all local hypotheses.

check_bielliptic() = {
  my(F=-24*x^6-1943*x^4-52506*x^2-472311);
  my(U=-5829-216*x^2,V=-17502*x^2-472311);
  my(E=ellinit([139941,543775734]),G=ellinit([-1259739,-14699579274]));
  my(P=[-645,-13608],Q=[4107,-222264]);
  if(poldisc(F)!=-2^31*3^19*7^9*17^3 || !E.disc || !G.disc,error("singular model"));
  if(648^2*F!=U^3+E.a4*U+E.a6 || 472311^2*F!=V^3+G.a4*V*x^4+G.a6*x^6,
     error("elliptic quotient identity"));
  if(!ellisoncurve(E,P) || !ellisoncurve(G,Q) || ellorder(E,P)!=9 || ellorder(G,Q)!=3,
     error("torsion point"));
  print("orders=",[ellorder(E,P),ellorder(G,Q)]," triple_P=",ellmul(E,P,3)," double_Q=",ellmul(G,Q,2));
  my(primes=[2,3,7,17], inputs=[1/2,1/3,0,0], expected=[-4,-5,3,1]);
  for(i=1,#primes,
    my(p=primes[i],t=inputs[i],z=subst(F,x,t),v=valuation(z,p),u=z/p^v);
    if(v!=expected[i] || (v%2==0 && (p!=2 || lift(Mod(u,8))!=3)),error("local squareclass"));
    print("p=",p," x=",t," valuation=",v," unit_mod=",lift(Mod(u,if(p==2,8,p))))
  );
  my(L=-24*x^6-1943*x^4*y^2-52506*x^2*y^4-472311*y^6);
  my(pairs=[[1,2],[1,3],[0,1],[0,1]],mods=[32,9,7^4,17^2],vals=[2,1,3,1]);
  my(aa=lift(chinese(vector(4,i,Mod(pairs[i][1],mods[i])))));
  my(bb=lift(chinese(vector(4,i,Mod(pairs[i][2],mods[i])))));
  my(value=subst(subst(L,x,aa),y,bb));
  if(vector(4,i,valuation(value,primes[i]))!=vals || (value/4)%8!=3,error("binary residue class"));
  print("binary residue class=",[aa,bb]," modulus=",prod(i=1,4,mods[i])," valuations=",vals);
  my(ts=[8,1/6,17/6]);
  for(i=1,#ts,
    my(t=ts[i],s=subst(F,x,t),D=quaddisc(numerator(s)*denominator(s)),K=bnfinit(quadpoly(D)));
    if(D>=0 || bnfcertify(K)!=1 || #K.cyc<2 || K.cyc[1]%9 || K.cyc[2]%3,
       error("specialized class group"));
    print("x=",t," D=",D," certified_invariants=",K.cyc)
  )
}

check_bielliptic();
quit
