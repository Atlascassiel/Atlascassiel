\\ Recover cube tests from all cubic fields with the given fundamental discriminant.

cubic_reading_census(bound,stops) = {
  my(qs=primes([2,stops[#stops]]),L=nflist("S3",[1,bound],1));
  my(mask=vector(bound),cubic=vector(bound));
  for(i=1,#L,
    my(f=L[i],D=nfdisc(f));if(!isfundamental(D),next);
    my(t=-D,pd=poldisc(f),F=0);cubic[t]++;
    for(j=1,#qs,
      my(q=qs[j]);if(kronecker(D,q)!=1 || bittest(mask[t],j-1),next);
      my(inert);
      if(pd%q,inert=polisirreducible(Mod(1,q)*f),
        if(F==0,F=nfinit(f));inert=(idealprimedec(F,q)[1].f==3)
      );
      if(inert,mask[t]=bitor(mask[t],1<<(j-1)))
    )
  );
  my(N=0,totalT=0,invT=0,mismatch=vector(#stops),bad=vector(#stops));
  my(first=vector(#stops),pair=vector(#stops),splitless=vector(#stops));
  for(t=1,bound,
    my(D=-t);if(!isfundamental(D),next);
    N++;
    my(T=1+2*cubic[t],r=valuation(T,3));
    if(T!=3^r,error("cubic count is not a torsion count"));
    totalT+=T;invT+=1/T;
    my(s=0,h=0,k=1,F=0);
    for(i=1,#qs,
      my(q=qs[i]);
      if(kronecker(D,q)==1,
        my(cube=!bittest(mask[t],i-1));s++;h+=cube;
        if(t<=2000,
          if(F==0,F=bnfinit(quadpoly(D),1);if(!bnfcertify(F),error("certification")));
          my(u=bnfisprincipal(F,idealprimedec(F,q)[1],0));
          if(cube!=prod(j=1,#u,(u[j]%gcd(3,F.cyc[j]))==0),error("cube test disagrees"))
        )
      );
      if(q!=stops[k],next);
      my(z=if(s,h/s,0),guess=0);
      if(!s,splitless[k]++);
      if(z==0,guess=-1,while(z<=2/3^(guess+1),guess++));
      if(guess!=r,mismatch[k]++);
      if(abs(z-1/T)>1/10,bad[k]++);
      first[k]+=T*z;pair[k]+=T*z^2;k++
    )
  );
  print("fields=",N," Y=",stops," sum torsion=",totalT," ordinary mean reciprocal=",1.*invT/N);
  print("rank decoder misses=",mismatch," fields without split prime=",splitless);
  print("absolute reading error above one tenth=",bad);
  print("torsion-weighted one-prime frequencies=",1.*first/totalT);
  print("torsion-weighted two-prime frequencies=",1.*pair/totalT);
  print("all cubic reading checks passed")
}

default(parisizemax,512000000);
cubic_reading_census(100000,[13,31,97,199]);
quit
