\\ PARI/GP. Run conductor_census(120000) after reading this file.

\\ Find the primitive generator of R*S^k using the principal norm form.
\\ Return its order index. Membership in the original ideal fixes the signs
\\ of all split prime factors, up to the sign of the generator.
form_conductor(D,n,b,k) = {
  my(ell=gcd(n,D), H=ell*(n/ell)^k, tau=D%2, h0=(b-tau)/2);
  my(F=Qfb(1,tau,(D+tau)/4), fac=factor(n), result=List());
  for(i=1,matsize(fac)[1],
    if(ell%fac[i,1],fac[i,2]*=k,if(fac[i,2]!=1,error("ramified exponent")))
  );
  my(solutions=qfbsolve(F,[H,fac],1));
  for(i=1,#solutions,
    my(z=solutions[i][1], v=solutions[i][2]);
    if((z-h0*v)%n,next);
    if(qfeval(F,[z,v])!=H || gcd(z,v)!=1 || !v,error("invalid generator"));
    listput(result,abs(v))
  );
  if(#result!=1,error("nonunique generator ",[D,n,b,k,Vec(result)]));
  return(result[1])
};

\\ Independently reduce the norm form on the actual primitive power ideal.
\\ The first reduced vector has norm H and generates that ideal.
lattice_conductor(K,D,n,b,k) = {
  my(ell=gcd(n,D), H=ell*(n/ell)^k, w=Mod(variable(K.pol),K.pol));
  my(I=idealhnf(K,n,(b-D%2)/2+w), J=idealpow(K,I,k)/ell^((k-1)/2));
  if(idealnorm(K,J)!=H,error("ideal index"));
  my(c1=J[,1],c2=J[,2], a=nfeltnorm(K,c1)/H, c=nfeltnorm(K,c2)/H);
  my(mid=nfeltnorm(K,c1+c2)/H-a-c, Q=Qfb(a,mid,c), reduced=qfbredsl2(Q));
  if(Vec(reduced[1])[1]!=1 || mid^2-4*a*c!=-D,error("power ideal is not principal"));
  my(alpha=J*reduced[2][,1], z=lift(nfbasistoalg(K,alpha)));
  if(idealhnf(K,alpha)!=J || nfeltnorm(K,alpha)!=H,error("principal ideal mismatch"));
  return(abs(polcoef(z,1)))
};

\\ Keep the reduced ideal when its norm is coprime to D. Otherwise use
\\ the integral basis change with columns (u,1) and (-1,0).
coprime_representative(D,a,b,c) = {
  if(gcd(a,D)==1,return([a,b]));
  my(u=0,n=c);
  while(gcd(n,D)>1, u++; n=a*u^2+b*u+c);
  my(mid=-2*a*u-b);
  if(mid^2-4*n*a!=-D,error("basis change"));
  return([n,mid])
};

conductor_census(bound) = {
  my(fund=vector(bound,t,isfundamental(-t)), cubic=vector(bound));
  my(fields=nflist("S3",[1,bound],1), marks=vector(bound), h=vector(bound));
  my(shortprod=vector(bound), lowindex=vector(bound), ncomp=0, replaced=0);
  my(cubes=0, first_order_nine=[], first_replacement=[], both=0);
  for(i=1,#fields,my(D=-nfdisc(fields[i])); if(fund[D],cubic[D]++));
  for(D=3,bound,if(cubic[D]==1,h[D]=qfbclassno(-D)));
  for(a=2,sqrtint(bound\3), for(b=1,a-1, for(c=a+1,(bound+b^2)\(4*a),
    my(D=4*a*c-b^2);
    if(cubic[D]!=1,next);
    my(F=Qfb(1,D%2,(D+D%2)/4), Q=Qfb(a,b,c), Q3=qfbpow(Q,3));
    if(qfbpow(Q3,3)!=F,next);
    my(K=nfinit(quadpoly(-D)), v=form_conductor(D,a,b,9), rep=coprime_representative(D,a,b,c));
    if(lattice_conductor(K,D,a,b,9)!=v,error("reduced-ideal indexes disagree"));
    my(n=rep[1], mid=rep[2], v0=v);
    if(n!=a || mid!=b,
      v0=form_conductor(D,n,mid,9);
      if(lattice_conductor(K,D,n,mid,9)!=v0,error("coprime-ideal indexes disagree"));
      if(qfbred(Qfb(n,mid,(mid^2+D)/(4*n)))!=Q,error("changed ideal class"));
      if(!#first_replacement,first_replacement=[D,a,b,c,v,n,mid,v0]);
      replaced++
    );
    if(Q3==F,
      my(v3=form_conductor(D,a,b,3), ell=gcd(a,D), H3=ell*(a/ell)^3);
      my(hsq=4*H3-D*v3^2);
      if(v*ell!=v3*abs(hsq-H3),error("cube generator mismatch"));
      cubes++,
      if(!#first_order_nine && a*v>D && v0^11>D^7,
        first_order_nine=[D,a,b,c,v,n,mid,v0])
    );
    my(small=(a*v<=D), low=(v0^11<=D^7));
    marks[D]++; shortprod[D]+=small; lowindex[D]+=low; both+=small*low; ncomp++
  )));
  my(U=0,V=0,M=0,S=0,T=0);
  print("D <= X | U | V | all ninth-power pairs | reduced n*v <= D | coprime v^11 <= D^7 | other coprime pairs minus 2U");
  for(D=3,bound,
    if(cubic[D]==1,
      my(lifts=(h[D]%9==0));
      if(marks[D]!=1+3*lifts,error("per-field lift identity ",-D));
      U++; V+=lifts; M+=marks[D]; S+=shortprod[D]; T+=lowindex[D]
    );
    if(D==bound\4 || D==bound\2 || D==bound,
      if(M-T-2*U!=3*V-U-T,error("signed count"));
      print(D," | ",U," | ",V," | ",M," | ",S," | ",T," | ",M-T-2*U)
    )
  );
  print("compared reduced generators = ",ncomp,", changed to a coprime norm = ",replaced,", cube identities = ",cubes,", both finite tests = ",both);
  print("first changed ideal [D,a,b,c,v,n',b',v'] = ",first_replacement);
  print("order-nine example above both cutoffs = ",first_order_nine)
};
