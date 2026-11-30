\\ Compare two independent tests of whether small prime ideals generate the
\\ entire 3-part. One composes quadratic forms. One enumerates cubic fields.

enlarge_subgroup(H,g) = {
  if(setsearch(H,g),return(H));
  my(cosets=List(H),z=g);
  while(!setsearch(H,z),
    for(i=1,#H,listput(cosets,qfbcomp(H[i],z)));
    z=qfbcomp(z,g)
  );
  my(new=Set(Vec(cosets)));
  if(#new!=#cosets,error("overlapping cosets"));
  return(new)
}

cubic_survivors(bound,stops) = {
  my(s=matrix(bound,#stops),polys=nflist("S3",[1,bound],1));
  for(i=1,#polys,
    my(f=polys[i],D=nfdisc(f));
    if(!isfundamental(D),next);
    my(pd=poldisc(f),nf=0,first=stops[#stops]+1);
    forprime(q=2,stops[#stops],
      if(D%q==0,next);
      my(inert);
      if(pd%q,
        inert=polisirreducible(Mod(1,q)*f),
        if(nf==0,nf=nfinit(f));inert=(idealprimedec(nf,q)[1].f==3)
      );
      if(inert,first=q;break)
    );
    for(j=1,#stops,if(stops[j]<first,s[-D,j]++))
  );
  return(s)
}

small_generators(bound,stops) = {
  my(no_inert=cubic_survivors(bound,stops),primes=[3,5,7,11]);
  my(missed=matrix(#primes,#stops),excess=vector(#stops),max_order=matrix(#primes,#stops));
  my(last=matrix(#primes,#stops),N=0);
  for(t=1,bound,
    my(D=-t);if(!isfundamental(D),next);
    my(h=qfbclassno(D),id=Qfb(1,t%4!=0,(t+(t%4!=0))\4));N++;
    my(ind=quadclassunit(D)[2],K=0);
    if(h!=vecprod(ind),error("independent class numbers disagree ",D));
    for(ip=1,#primes,
      my(p=primes[ip],v=valuation(h,p),size=p^v,factor=h/size,H=[id],j=1);
      for(q=1,stops[#stops],
        if(isprime(q) && #H<size && kronecker(D,q)==1,
          my(g=qfbpow(qfbred(qfbprimeform(D,q)),factor));
          if(qfbpow(g,size)!=id,error("p-primary projection failed"));
          H=enlarge_subgroup(H,g)
        );
        if(q!=stops[j],next);
        if(size%#H,error("subgroup order"));
        if(#H<size,missed[ip,j]++;last[ip,j]=D);
        max_order[ip,j]=max(max_order[ip,j],#H);
        if(p==3,
          my(b=no_inert[t,j]);
          if((#H<size)!=(b>0),error("ideal subgroup and cubic splitting disagree ",[D,q]));
          excess[j]+=2*b;
          if(q==1 && 2*b+1!=prod(i=1,#ind,gcd(3,ind[i])),error("ordinary cubic rank disagrees"));
          if(b>1 || ((t==3299 || t==4027) && q<=19),
            if(K==0,K=bnfinit(quadpoly(D),1);if(!bnfcertify(K),error("class group certificate")));
            my(S=List());
            forprime(l=2,q,if(kronecker(D,l)==1,listput(S,idealprimedec(K,l)[1])));
            my(inv=if(#S,bnfsunit(K,Vec(S))[5][2],K.cyc));
            if(prod(i=1,#inv,gcd(3,inv[i]))!=2*b+1,error("S-class group disagrees ",[D,q]))
          )
        );
        j++
      )
    )
  );
  print("fields=",N," cutoffs=",stops);
  for(ip=1,#primes,print("p=",primes[ip]," fields missed=",Vec(missed[ip,]),
    " maximum generated order=",Vec(max_order[ip,])," last miss=",Vec(last[ip,])));
  print("sum of nontrivial S-class cubic characters=",excess);
  print("all independent small-prime generation checks passed")
}

default(nbthreads,2);
default(threadsizemax,256000000);
default(threadsize,64000000);
default(parisizemax,512000000);
small_generators(400000,[1,2,3,5,7,13,19,31,47,67,97]);
quit
