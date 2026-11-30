\\ PARI/GP. Compare the complete cubic-field trace with independent ideal
\\ class coordinates. At a polynomial index prime use maximal-order factors.

prime_fluctuations(X, lo, hi) = {
  my(qs=primes([lo,hi]),cubics=nflist("S3",[1,X],1));
  my(trace=matrix(X,#qs),mult=vector(X),census=0,checks=0,indexchecks=0);
  my(moment2=0,twice3=0,sur=0,ranks=Map(),sumq=vector(#qs));
  for(i=1,#cubics,
    my(f=cubics[i],D=nfdisc(f),pd=poldisc(f),nf=0);
    if(!isfundamental(D),next);
    mult[-D]++;
    for(j=1,#qs,
      my(q=qs[j],rho);
      if(D%q==0,next);
      if(pd%q,
        rho=#polrootsmod(f,q),
        if(!nf,nf=nfinit(f));rho=#select(P->P.f==1,idealprimedec(nf,q));indexchecks++);
      trace[-D,j]+=rho-1
    )
  );
  for(m=3,X,
    my(D=-m);if(!isfundamental(D),next);census++;
    my(h=qfbclassno(D),K=0,coords=[],T=1);
    if(h%3==0,
      K=bnfinit(quadpoly(D),1);
      if(!bnfcertify(K) || K.no!=h,error("uncertified class group ",D));
      coords=select(i->K.cyc[i]%3==0,[1..#K.cyc]);T=3^#coords);
    if(T!=2*mult[m]+1,error("cubic multiplicity ",D));
    mapput(ranks,T,if(mapisdefined(ranks,T),mapget(ranks,T),0)+1);
    moment2+=mult[m];twice3+=(T-1)*(T-2);sur+=(T-1)*(T-3);
    for(j=1,#qs,
      my(q=qs[j],sg=kronecker(D,q),v=0);
      if(sg==0,next);
      if(sg==1 && K,
        my(a=bnfisprincipal(K,idealprimedec(K,q)[1],0));
        v=T*prod(k=1,#coords,a[coords[k]]%3==0)-1);
      if(trace[m,j]!=v,error("local trace ",[D,q,trace[m,j],v]));
      checks++;sumq[j]+=v
    );
    if(D==-4027 && [T,mult[m],(T-1)*(T-2)/2,(T-1)*(T-3)]!=[9,4,28,48],error("rank-two control"))
  );
  if(twice3!=2*moment2+sur || sur==0,error("lost rank-two signal"));
  if(indexchecks==0,error("polynomial-index control not exercised"));
  print("discriminant bound ",X,", fundamental fields ",census,", cubic fields ",moment2);
  print("prime interval ",[lo,hi],", primes ",#qs,", certified class groups ",census-mapget(ranks,1));
  print("field-prime comparisons ",checks,", polynomial-index exceptions ",indexchecks);
  print("3-torsion histogram ",Mat(ranks));
  print("limiting prime moments [mean, variance, third] ",[0,moment2,twice3/2],", surjections ",sur);
  print("actual aggregate traces at first five primes ",[qs[1..5],sumq[1..5]]);
  my(ds=select(m->mult[m]>0,[1..X]),pairs=Map(),found=[]);
  for(i=1,#ds,for(k=1,i-1,
    my(key=core(ds[i]*ds[k]),prev=0);
    if(mapisdefined(pairs,key,&prev),found=concat(prev,[-ds[k],-ds[i]]);break(2));
    mapput(pairs,key,[-ds[k],-ds[i]])));
  if(#Set(found)!=4 || !issquare(prod(i=1,4,found[i])),error("quadratic-sign relation"));
  print("four distinct dependent quadratic characters with cubic companions ",found)
}

prime_fluctuations(5000,2,199);

test_cyclic_tower(p,e) = {
  my(h=p^e,K=0,D=0);
  for(m=3,20000,
    if(isfundamental(-m) && qfbclassno(-m)==h,
      my(k=bnfinit(quadpoly(-m),1));
      if(Vec(k.cyc)==[h],K=k;D=-m;break)));
  if(!D || !bnfcertify(K),error("missing certified cyclic field ",[p,e]));
  my(top=quadhilbert(D));
  if(poldegree(top)!=h || !polisirreducible(top),error("Hilbert class polynomial"));
  my(fields=vector(e),discs=vector(e));
  for(a=1,e,
    if(a==e,fields[a]=top,
      my(sub=nfsubfields(top,p^a,1));
      if(#sub!=1,error("unexpected subfield count ",[p,a,#sub]));
      fields[a]=sub[1]);
    discs[a]=poldisc(fields[a]));
  my(checks=0,skip=0,split=0,inert=0,nonzero=0);
  forprime(q=2,997,
    my(sg=kronecker(D,q));if(!sg,next);
    if(prod(a=1,e,discs[a])%q==0,skip++;next);
    my(v=0,prev=1);
    if(sg==1,v=bnfisprincipal(K,idealprimedec(K,q)[1],0)[1];split++,inert++);
    for(a=1,e,
      my(n=p^a,cur=#polrootsmod(fields[a],q));
      my(expected=if(sg==1,n*(v%n==0)-(n/p)*(v%(n/p)==0),0));
      if(cur-prev!=expected,error("cyclic-level difference ",[D,p,a,q,cur-prev,expected]));
      if(expected,nonzero++);
      prev=cur;checks++));
  if(!split || !inert || !nonzero,error("missing Frobenius type"));
  print("cyclic class tower ",[D,p,e],": level checks ",checks,", split/inert primes ",[split,inert],", index primes omitted ",skip)
}

for(i=1,5,my(pe=[[3,2],[3,3],[5,1],[5,2],[7,1]][i]);test_cyclic_tower(pe[1],pe[2]));
