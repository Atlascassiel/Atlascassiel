\\ PARI/GP. Build cyclic cubic class fields of four complex cubic fields
\\ and compare prime splitting with their certified ideal class groups.

make_fiber(D,all_four) = {
  my(K=bnfinit(quadpoly(D),1));
  if(!bnfcertify(K) || sum(i=1,#K.cyc,K.cyc[i]%3==0)!=2,error("expected rank two"));
  my(fs=nflist("S3",abs(D),1));if(#fs!=4,error("incomplete cubic fiber"));
  my(cubics=vector(4,i,bnfinit(subst(fs[i],x,y),1)),nonics=List());
  for(i=1,4,
    my(B=cubics[i]);
    if(B.disc!=D || !bnfcertify(B),error("uncertified cubic"));
    if(i==1 || all_four,
      my(ray=bnrinit(B,1),subs=subgrouplist(ray,[3]));
      if(#subs!=1,error("expected a unique unramified cyclic cubic extension"));
      my(f=bnrclassfield(ray,subs[1],2),E=nfinit(f));
      if(E.disc!=D^3 || poldegree(f)!=9,error("incorrect nonic discriminant or degree"));
      listput(nonics,[f,poldisc(f),E])
    )
  );
  [cubics,Vec(nonics)]
}

nonic_pattern(E,q) = {
  my(degs);
  if(E[2]%q,
    my(factors=factormod(E[1],q)[,1]);
    degs=vecsort(Vec(apply(poldegree,factors))),
    degs=vecsort(Vec(apply(P->P.f,idealprimedec(E[3],q))))
  );
  if(degs==[3,6],return(1));
  if(degs==[1,1,1,2,2,2],return(0));
  error("unexpected inert splitting at ",q,": ",degs)
}

noncube(B,q) = {
  my(deg1=select(P->P.f==1,idealprimedec(B,q)));
  if(#deg1!=1,error("expected one linear prime"));
  my(logs=bnfisprincipal(B,deg1[1],0));
  for(j=1,#B.cyc,if(B.cyc[j]%3==0 && logs[j]%3,return(1)));
  0
}

quadratic_relation(bound) = {
  my(ds=[-41063,-205315,-65407,-327035],data=vector(4,i,make_fiber(ds[i],0)));
  if(!issquare(prod(i=1,4,ds[i])) || core(ds[1]*ds[2])!=5 || core(ds[3]*ds[4])!=5,
     error("quadratic character relation failed"));
  my(count=0,hist=vector(16),first=vector(16),checked=0);
  forprime(q=2,bound,
    if(sum(i=1,4,kronecker(ds[i],q)==-1)!=4,next);
    my(mask=0);
    for(i=1,4,
      my(b=nonic_pattern(data[i][2][1],q));mask+=b*2^(i-1);
      if(q<=5000,
        for(j=1,4,if(noncube(data[i][1][j],q)!=b,error("cubic/nonic disagreement")));
        checked+=4
      )
    );
    count++;hist[mask+1]++;if(!first[mask+1],first[mask+1]=q)
  );
  if(vecmin(hist)==0 || vecsum(hist)!=count,error("missing joint outcome"));
  print("four discriminants=",ds," bound=",bound," simultaneously inert=",count,
        " joint noncube masks 0..15=",hist," first all cubes=",first[1],
        " independently compared cubic ideal classes=",checked)
}

all_field_moment(disc_bound,prime_bound) = {
  my(all=nflist("S3",[1,disc_bound],1),mult=vector(disc_bound));
  foreach(all,f,my(D=nfdisc(f));if(isfundamental(D),mult[-D]++));
  my(ds=select(d->mult[d]>=4,[1..disc_bound]),data=vector(#ds,i,make_fiber(-ds[i],1)));
  if(vecmax(mult)!=4,error("census expects ranks at most two"));
  my(num=0,total=0,squares=0);
  forprime(q=2,prime_bound,
    my(a=0);
    for(i=1,#ds,
      if(kronecker(-ds[i],q)!=-1,next);
      my(fields=data[i][2],hit=vector(4,j,nonic_pattern(fields[j],q)));
      if(vecmin(hit)!=vecmax(hit),error("four nonics have inconsistent inert pattern"));
      a+=vecsum(hit)
    );
    my(estimate=3*a/4);num++;total+=estimate;squares+=(estimate-#ds)^2
  );
  print("through |D|=",disc_bound,", planes=",#ds,", nonics=",4*#ds,", primes=",num,
        " through ",prime_bound,", mean estimate=",total/num,", observed squared error=",
        squares/num,", infinite-prime variance=",2*#ds);
  if(disc_bound==10000 && #ds!=7,error("independent quadratic count disagreement"))
}

run_checks() = {
  quadratic_relation(200000);
  all_field_moment(10000,30000);
  print("all joint prime and nonic pattern checks passed")
}
default(parisizemax,800000000);
iferr(run_checks(),err,print(err);quit(1));
quit
