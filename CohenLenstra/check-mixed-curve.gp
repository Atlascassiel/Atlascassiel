\\ Exact polynomial, rational Jacobian and quadratic class-group checks.

monic(u)=u/pollead(u);

reduced_divisor(u,v,F,g) = {
  u=monic(u); v=v%u;
  if((F-v^2)%u!=0,error("invalid divisor"));
  while(poldegree(u)>g,
    u=monic((F-v^2)/u); v=(-v)%u
  );
  return([u,v])
}

add_divisors(P,Q,F,g) = {
  my(u=P[1],v=P[2],s=Q[1],t=Q[2]);
  my(e=gcdext(u,s),h=gcdext(e[3],v+t),d=h[3]);
  my(U=u*s/d^2,V=(h[1]*e[1]*u*t+h[1]*e[2]*s*v+h[2]*(v*t+F))/d);
  return(reduced_divisor(U,V,F,g))
}

curve_check() = {
  my(F=64*x^7+196*x^6+264*x^5+216*x^4+120*x^3+45*x^2+10*x+1);
  my(a=18*x^4+20*x^3+15*x^2+6*x+1,b=-6*x^4-8*x^3-3*x^2);
  my(v=4*x^3+6*x^2+4*x+1,q=x+1);
  if(q^2*F!=a^2+64*x^9 || q^2*F!=b^2+v^3,error("norm identities"));
  if(poldisc(F)!=-2^30*3^6 || poldegree(gcd(v,deriv(v)))!=0 ||
     poldegree(gcd(v,b*q*x))!=0,error("smoothness or support"));
  my(P=[x,1],Q=reduced_divisor(v,lift(Mod(b,v)/Mod(q,v)),F,3),O=[x^0,0]);
  my(powersP=vector(10),powersQ=vector(4)); powersP[1]=O; powersQ[1]=O;
  for(i=1,9,powersP[i+1]=add_divisors(powersP[i],P,F,3));
  for(i=1,3,powersQ[i+1]=add_divisors(powersQ[i],Q,F,3));
  if(powersP[10]!=O || powersQ[4]!=O,error("torsion orders"));
  my(classes=Set(concat(vector(9,i,vector(3,j,add_divisors(powersP[i],powersQ[j],F,3))))));
  if(#classes!=27,error("torsion classes are dependent"));
  print("genus=3 discriminant=",poldisc(F)," distinct_rational_divisor_classes=",#classes);
  my(inputs=[-41,-33,-25]);
  for(i=1,#inputs,
    my(t=inputs[i],D=quaddisc(subst(F,x,t)),K=bnfinit(quadpoly(D)));
    if(D>=0 || bnfcertify(K)!=1 || #K.cyc<2 || K.cyc[1]%9 || K.cyc[2]%3,
       error("quadratic specialization disagrees at ",t));
    print("x=",t," D=",D," certified_invariants=",K.cyc)
  )
}

curve_check();
quit
