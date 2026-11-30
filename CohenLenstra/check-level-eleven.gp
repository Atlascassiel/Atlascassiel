\\ X_1(11) is y^2+y=x^3-x^2. Load the independent quadratic form checks first.
read("check-frobenius-orbits.gp");

c11_curve_count(q,k) = {
  my(E=ellinit([0,-1,1,0,0]),t=ellap(E,q));
  return(q^k+1-cfo_power_trace(t,q,k))
};

\\ The Frobenius eigenvalue on one cyclic 11-subgroup has class 2 modulo sign.
c11_trace_allowed(t,Q) = {
  my(s=(2+6*(Q%11))%11);
  return(t%11==s || t%11==(-s)%11)
};

c11_mass(q,e) = {
  if(!isprime(q) || q%12!=11 || q==11 || e<1,error("expected q = 11 mod 12, q != 11"));
  my(k=5^e,Q=q^k,seen=Map(),weight=0,orders=0,cyclic=0,example=[]);
  for(t=1,sqrtint(4*Q),if(t%q && c11_trace_allowed(t,Q),
    my(D=-quaddisc(t^2-4*Q),f=sqrtint((4*Q-t^2)/D));
    if(D*f^2!=4*Q-t^2 || kronecker(-D,11)!=1 || D%3==0 || mapisdefined(seen,D),error("trace discriminant"));
    mapput(seen,D,1);
    my(P=qfbprimeform(-D,q),unit=qfbpow(P,0),h=qfbclassno(-D));
    if(qfbpow(P,k)!=unit || qfbpow(P,k/5)==unit,error("exact ideal order"));
    if(valuation(h,5)==e,
      my(G=quadclassunit(-D));if(G.no!=h || sum(j=1,#G.cyc,G.cyc[j]%5==0)!=1,error("Sylow structure"));
      cyclic++;if(#example==0,example=[D,t,Vec(G.cyc)])
    );
    foreach(divisors(f),a,my(hf=qfbclassno(-D*a^2));if(hf!=cfo_class_number(D,a,h),error("order class number"));
      weight+=hf;orders++)
  ));
  my(expected=c11_curve_count(q,k));
  if(5*weight!=expected || (valuation(weight,5)==e && !cyclic),error("X_1(11) mass"));
  print("[q,e,traces,orders,mass,v5,exact cyclic fields,example] = ",[q,e,#seen,orders,weight,valuation(weight,5),cyclic,example])
};

c11_find_cyclic(q,e,limit) = {
  my(k=5^e,Q=q^k);
  for(D=3,limit,if(isfundamental(-D) && D%3 && kronecker(-D,11)==1 && kronecker(-D,q)==1,
    my(P=qfbprimeform(-D,q),unit=qfbpow(P,0));
    if(qfbpow(P,k)!=unit || qfbpow(P,k/5)==unit,next);
    my(h=qfbclassno(-D));if(valuation(h,5)!=e,next);
    my(sol=qfbsolve(unit,Q));if(!#sol,error("missing primitive norm"));
    my(b=component(unit,2),t=abs(2*sol[1]+b*sol[2]),f=abs(sol[2]));
    if(t^2+D*f^2!=4*Q || t%q==0,error("norm identity"));
    if(!c11_trace_allowed(t,Q),next);
    my(G=quadclassunit(-D));
    if(cfo_reduced_count(D)!=h || G.no!=h || sum(j=1,#G.cyc,G.cyc[j]%5==0)!=1,error("class group check"));
    print("[q,e,D,h,full group,trace residues modulo 11] = ",[q,e,D,h,Vec(G.cyc),[t%11,Q%11]]);
    return(D)
  ));
  return(0)
};

\\ Check the deck-translation count independently over a prime field.
\\ Here q = 1 mod 11 makes all cusps rational already at exponent one.
c11_prime_field(q) = {
  if(!isprime(q) || q%132!=23,error("expected q = 23 mod 132"));
  my(nontrivial=0);
  for(j=1,q-1,if(j==1728%q,next);
    my(v=Mod(j,q)/(1728-j),E=ellinit([3*v,2*v]),t=ellap(E));
    if(c11_trace_allowed(t,q),nontrivial++)
  );
  my(count=ellcard(ellinit([0,-1,1,0,0],q)));
  if(5*nontrivial!=count,error("direct rational j count"));
  print("[q,generic j with selected eigenvalue,total points on X_1(11)] = ",[q,nontrivial,count])
};
