\\ Check two fixed cubic-residue functionals on the 3-virtual units.
\\ Compare with independent ray class groups and selected exact cubic discriminants.

residue_functional(K,generators,q) = {
  my(P=idealprimedec(K,q)[1],zeta=lift(znprimroot(q)^((q-1)/3)));
  return(vector(#generators,i,
    my(v=idealval(K,generators[i],P));
    if(v%3,error("valuation of a virtual unit"));
    my(u=nfeltdiv(K,generators[i],q^v),value=nfmodpr(K,u,P)^((q-1)/3));
    if(value==1,0,if(value==zeta,1,if(value==zeta^2,2,error("cubic residue ",[q,value,zeta]))))
  ))
}

third_torsion(invariants) = prod(i=1,#invariants,gcd(3,invariants[i]));

ray_pair_census(bound) = {
  my(N=0,weight=0,s1=0,s2=0,s12=0,both=0,one=0,two=0,parallel=0,indep=0,cubic_tests=0);
  for(t=1,bound,
    my(D=-t);
    if(D==-3 || !isfundamental(D) || kronecker(D,19)!=1 || kronecker(D,37)!=1,next);
    my(K=bnfinit(quadpoly(D),1),gen=List(),T=third_torsion(K.cyc));
    if(!bnfcertify(K),error("uncertified class group ",D));
    for(i=1,#K.cyc,
      if(K.cyc[i]%3==0,
        my(power=idealpow(K,K.gen[i],K.cyc[i]),v=bnfisprincipal(K,power,3));
        if(v[1]!=0*v[1],error("principal ideal generator ",[D,i]));
        if(idealhnf(K,v[2])!=idealhnf(K,power),error("wrong principal generator ",[D,i]));
        listput(gen,v[2])
      )
    );
    my(x=residue_functional(K,Vec(gen),19),y=residue_functional(K,Vec(gen),37));
    my(z=0*x,x0=(x==z),y0=(y==z),same=(x==y),opp=(lift(Mod(1,3)*(x+y))==z));
    my(kernel=0);
    for(a=0,2,for(b=0,2,if(lift(Mod(1,3)*(a*x+b*y))==z,kernel++)));
    if(kernel!=1+2*x0+2*y0+2*(same+opp),error("residue relation count"));
    my(A=third_torsion(bnrinit(K,19).cyc)/3,B=third_torsion(bnrinit(K,37).cyc)/3);
    my(C=third_torsion(bnrinit(K,19*37).cyc)/9);
    if([A,B,C]!=T*[1+2*x0,1+2*y0,kernel],error("ray and residue mismatch ",[D,T,A,B,C,x,y]));
    if(cubic_tests<6,
      my(M=t*(19*37)^2,fields=nflist("S3",M,1));
      if(#fields!=(C-A-B+T)/2 || sum(i=1,#fields,nfdisc(fields[i])!=-M),error("cubic conductor count ",D));
      print("D=",D," T=",T," rows=",[x,y]," ray sizes=",[A,B,C]," cubics of exact conductor 703=",#fields);
      cubic_tests++
    );
    N++;weight+=T;s1+=A;s2+=B;s12+=C;both+=T*x0*y0;one+=T*x0;two+=T*y0;
    parallel+=T*(!x0 && !y0 && (same || opp));indep+=T*(!x0 && !y0 && !same && !opp)
  );
  if(2*(2*both+parallel)!=s12-s1-s2+weight || s1!=weight+2*one || s2!=weight+2*two,
    error("weighted identities"));
  print("bound=",bound," fields=",N," total 3-torsion=",weight," ray totals=",[s1,s2,s12]);
  print("torsion weights: first zero=",one," second zero=",two," both zero=",both,
    " both nonzero parallel=",parallel," independent=",indep);
  print("all ray pair checks passed")
}

default(parisizemax,512000000);
ray_pair_census(10000);
quit
