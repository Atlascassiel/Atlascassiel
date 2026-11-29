\\ Polynomial and field checks for the curve of Bartz, Levin and Thamminana.

five_rank_checks() = {
  my(f=640*x^5+3641*x^4+8878*x^3+11729*x^2+8392*x+2576);
  my(g=640^4*subst(f,x,x/640), primes=[2,3,5,19], M=570, N=1920*M+1);
  if(f!=(5*x+7)*(128*x^4+549*x^3+1007*x^2+936*x+368),error("quintic factorization"));
  if(pollead(g)!=1 || poldisc(g)!=2^107*3^22*5^15*19,error("monic discriminant"));
  if(subst(f,x,-3-x)!=-(640*x^5+5959*x^4+22786*x^3+44359*x^2+43696*x+17344),
    error("negative interval"));
  if(gcd(N,M)!=1 || M!=prod(i=1,#primes,primes[i]),error("modulus"));
  my(U=-N*(x+y)-M*y,V=M*(x+y),F=sum(i=0,5,polcoef(g,i)*U^i*V^(6-i)));
  if(poldegree(F,x)!=6 || poldegree(F,y)!=6 || poldisc(subst(F,y,1),x)==0,
    error("binary form not a smooth sextic"));
  for(k=0,2,for(j=0,2,
    my(a=M*(k+1),b=1+M*j,v=subst(subst(F,x,a),y,b));
    if(v>=0 || vector(4,i,valuation(v,primes[i]))!=[1,1,1,1],error("sign or valuation"))
  ));
  print("monic discriminant=",factor(poldisc(g))," modulus=",M," translation=",N);
  my(rows=[[-12/5,-113140,[10,10]],[-12,-6093940,[40,10,2]],
    [-92/25,-5160908820,[230,10,2,2,2]]]);
  for(i=1,#rows,
    my(t=rows[i][1],D=quaddisc(denominator(t)^6*subst(f,x,t)),K=bnfinit(quadpoly(D)));
    if(D!=rows[i][2] || bnfcertify(K)!=1 || K.cyc!=rows[i][3],
      error("field certificate at ",t));
    if(sum(j=1,#K.cyc,K.cyc[j]%5==0)<2,error("missing second 5-factor"));
    if(i==3 && (-D)%M,error("specified primes did not all ramify"));
    print("t=",t," D=",D," certified_invariants=",K.cyc)
  );
  print("five-rank checks passed")
}

five_rank_checks();
quit
