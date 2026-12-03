\\ PARI/GP. Compare cubic prime-ideal classes with independently labelled
\\ projective lines in the quadratic class-character space.

projective_lines(r) = {
  my(lines=List());
  for(n=1,3^r-1,
    my(v=vector(r,j,(n\3^(j-1))%3),first=1);
    while(!v[first],first++);
    if(v[first]==1,listput(lines,v))
  );
  Vec(lines)
}

label_cubics(K,ix,cubics) = {
  my(r=#ix,lines=projective_lines(r),n=#cubics);
  my(candidates=vector(n,i,lines));
  forprime(q=2,5000,
    if(kronecker(K.disc,q)!=1,next);
    my(logs=bnfisprincipal(K,idealprimedec(K,q)[1],0));
    my(v=vectorv(r,j,logs[ix[j]]%3));
    for(i=1,n,
      if(#candidates[i]==1,next);
      my(split=(#idealprimedec(cubics[i],q)==3));
      candidates[i]=select(u->((u*v)%3==0)==split,candidates[i]);
      if(!#candidates[i],error("lost cubic label at ",[K.disc,q,i]))
    );
    if(vecmax(vector(n,i,#candidates[i]))==1,break)
  );
  if(vecmax(vector(n,i,#candidates[i]))!=1,error("unresolved cubic labels"));
  my(labels=vector(n,i,candidates[i][1]));
  if(Set(labels)!=Set(lines),error("labels do not exhaust the distinct lines"));
  labels
}

cube_at_degree_one(B,q) = {
  my(primes=idealprimedec(B,q));
  if(#primes!=2,error("expected splitting type (1,2)"));
  my(linear=select(P->P.f==1 && P.e==1,primes));
  if(#linear!=1,error("missing unique degree-one prime"));
  my(logs=bnfisprincipal(B,linear[1],0));
  for(j=1,#B.cyc,if(B.cyc[j]%3==0 && logs[j]%3,return(0)));
  1
}

check_fiber(D,prime_bound) = {
  if(!isfundamental(D) || D>=0,error("expected negative fundamental discriminant"));
  my(K=bnfinit(quadpoly(D),1));
  if(!bnfcertify(K),error("quadratic class group certification failed"));
  my(ix=select(j->K.cyc[j]%3==0,[1..#K.cyc]),r=#ix);
  my(polys=nflist("S3",abs(D),1),n=#polys);
  if(2*n+1!=3^r,error("quadratic rank and cubic list disagree"));
  my(cubics=vector(n,i,bnfinit(polys[i],1)));
  for(i=1,n,
    my(B=cubics[i]);
    if(B.disc!=D || !bnfcertify(B),error("cubic class group certification failed"));
    if(sum(j=1,#B.cyc,B.cyc[j]%3==0)!=r-1,error("cubic rank mismatch"))
  );
  my(labels=if(n,label_cubics(K,ix,cubics),[]));
  my(hist=vector(r+1),first=vector(r+1),subspaces=Map(),npr=0);
  forprime(q=2,prime_bound,
    if(kronecker(D,q)!=-1,next);
    my(pass=select(i->cube_at_degree_one(cubics[i],q),[1..n]));
    my(basis=vector(#pass,j,labels[pass[j]]~));
    my(s=if(#pass,matrank(Mod(Mat(basis),3)),0));
    if(2*#pass+1!=3^s || (r-s)%2,error("radical test failed: ",[D,q,pass,s]));
    hist[s+1]++;if(!first[s+1],first[s+1]=q);
    mapput(subspaces,pass,1);npr++
  );
  if(vecsum(hist)!=npr,error("missing prime"));
  print("D=",D," rank=",r," cubics=",n," inert primes through ",prime_bound,
        "=",npr," nullities 0..r=",hist," first primes=",first,
        " distinct passing subspaces=",#Vec(subspaces));
  [hist,first]
}

zero_weight(s) = if(s%2,0,prod(i=1,s\2,1-3^(2*i-1)));

common_primes(bound,prime_bound) = {
  my(polys=nflist("S3",[1,bound],1),fibers=vector(bound,i,List()));
  for(i=1,#polys,
    my(D=nfdisc(polys[i]));if(!isfundamental(D),next);
    my(B=bnfinit(polys[i],1));if(!bnfcertify(B),error("uncertified cubic"));
    \\ A field with 3 coprime to its class number passes at every inert prime.
    listput(fibers[-D],if(B.no%3,0,B))
  );
  my(qs=primes([2,prime_bound]),sums=vector(#qs),N=0,N0=0,variance=0);
  for(d=1,bound,
    if(!isfundamental(-d),next);
    my(K=bnfinit(quadpoly(-d),1));
    if(!bnfcertify(K),error("uncertified quadratic"));
    my(r=sum(i=1,#K.cyc,K.cyc[i]%3==0),bs=Vec(fibers[d]));
    if(2*#bs+1!=3^r,error("incomplete cubic fiber"));
    N++;N0+=(r==0);
    if(r%2==0,
      variance+=2*3^(r/2)*prod(i=1,r/2,1-1/3^(2*i-1))-(r==0));
    for(j=1,#qs,
      my(q=qs[j]);if(kronecker(-d,q)!=-1,next);
      my(m=sum(i=1,#bs,if(bs[i]==0,1,cube_at_degree_one(bs[i],q))));
      my(s=valuation(2*m+1,3));
      if(3^s!=2*m+1 || (s-r)%2,error("impossible count in common-prime census"));
      sums[j]+=2*zero_weight(s)
    )
  );
  my(err2=sum(j=1,#qs,(sums[j]-N0)^2));
  print("common-prime census: ",N," quadratic fields, ",N0," trivial 3-parts, ",
        #qs," primes through ",prime_bound,", theoretical mean square=",variance/N^2,
        ", observed mean square=",err2/(#qs*N^2));
  print("first six primes=",qs[1..6]," estimated field counts=",sums[1..6]);
  if(bound==10000 && [N,N0,variance]!=[3043,2002,2030],error("quadratic baseline"))
}

run_checks() = {
  foreach([-4,-23,-3299,-4027,-3321607,-4447704],D,check_fiber(D,5000));
  check_fiber(-653329427,50000);
  common_primes(10000,5000);
  print("all certified cubic-ideal and projective-subspace checks passed")
}
default(parisizemax,750000000);
iferr(run_checks(),err,print(err);quit(1));
quit
