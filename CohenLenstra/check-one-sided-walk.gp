\\ One-sided ray changes at several oriented split primes.
\\ Cubic field counts use independent local algebras, including Frobenius twists.

ray_modulus(K,S) = {
  my(m=1);foreach(S,P,m=idealmul(K,m,P));return(m)
}

localized_rank(R,S) = {
  my(n=#R.cyc);if(!n,return(0));
  if(!#S,return(n));
  my(cols=vector(#S,j,bnrisprincipal(R,S[j],0)));
  return(n-matrank(Mod(matconcat(cols),3)))
}

oriented_ideals(K,Q,mask) = {
  my(S=vector(#Q),T=vector(#Q));
  for(i=1,#Q,my(P=idealprimedec(K,Q[i]),a=1+bittest(mask,i-1));
    if(#P!=2,error("orientation requires a split prime"));
    S[i]=P[a];T[i]=P[3-a]);
  return([S,T])
}

walk_sample(D,steps,Y) = {
  my(K=bnfinit(quadpoly(D),1));if(!bnfcertify(K),error("class group certificate"));
  my(early=List());forprime(q=7,2000,if(q%9==1 && kronecker(D,q)==1,listput(early,q);if(#early==steps,break)));
  my(Q=if(steps,Vec(early),[]),S=oriented_ideals(K,Q,0),m=ray_modulus(K,S[1]),old=bnrinit(K,m,1,3));
  my(r=localized_rank(old,S[2]),patterns=matrix(2,2),transitions=[0,0,0],bothzero=0);
  forprime(q=7,Y,
    if(q%9!=1 || kronecker(D,q)!=1 || setsearch(Set(Q),q),next);
    my(P=idealprimedec(K,q));
    for(e=1,2,
      my(T=concat(S[2],[P[3-e]]),newray=bnrinit(K,idealmul(K,m,P[e]),1,3));
      my(xzero=localized_rank(old,T)==r,yzero=localized_rank(newray,S[2])==r+1);
      my(u=localized_rank(newray,T),d=u-r);
      if(abs(d)>1 || (!xzero && !yzero && d!=-1) || (xzero!=yzero && d!=0) || (xzero && yzero && d<0),
        error("one-sided rank transition ",[D,Q,q,e,r,xzero,yzero,u]));
      if(xzero && yzero,bothzero+=(d==1));
      patterns[1+xzero,1+yzero]++;transitions[2+d]++
    )
  );
  print("D=",D," old primes=",Q," old rank=",r," oriented primes=",vecsum(transitions),
    " down/stay/up=",transitions," x,y zero matrix=",patterns," up among double-zero=",bothzero,"/",patterns[2,2]);
  return(vecsum(transitions))
}

walk_census(Q,X) = {
  my(N=0,ordinary=0,total=0,trivial=0);
  for(d=5,X,
    my(D=-d);if(!isfundamental(D) || !prod(i=1,#Q,kronecker(D,Q[i])==1),next);
    my(K=bnfinit(quadpoly(D),1));if(!bnfcertify(K),error("class group certificate"));
    my(base=prod(i=1,#K.cyc,gcd(K.cyc[i],3)));
    for(mask=0,2^#Q-1,
      my(S=oriented_ideals(K,Q,mask),R=bnrinit(K,ray_modulus(K,S[1]),1,3),rk=localized_rank(R,S[2]));
      ordinary+=base;total+=3^rk;trivial+=(rk==0);N++)
  );
  print("Fixed primes=",Q," X=",X," oriented fields=",N," ordinary=",ordinary," one-sided=",total," trivial=",trivial);
  return(N)
}

frobenius_logs(Q) = {
  return(matrix(#Q,#Q,i,j,if(i==j,0,znlog(Mod(Q[i],Q[j]),znprimroot(Q[j]))%3)))
}

local_matches(E,q,a,c) = {
  my(P=idealprimedec(E,q));
  if(!a,return(if(!c,#P==3,#P==1 && P[1].f==3)));
  if(#P!=1 || P[1].e!=3,return(0));
  my(pi=P[1][2]);if(idealval(E,pi,P[1])!=1,error("uniformizer"));
  my(k=lift(Mod(c,3)/a),g=lift(znprimroot(q)),u=nfeltdiv(E,q*g^k,nfeltpow(E,pi,3)));
  return(nfmodpr(E,u,nfmodprinit(E,P[1]))^((q-1)/3)==1)
}

field_cubic_check(D,Q,L) = {
  my(s=#Q,K=bnfinit(quadpoly(D),1));if(!bnfcertify(K),error("quadratic class group"));
  my(raycount=0,cubiccount=0,nlocal=0,twists=0,cache=Map());
  for(mask=0,2^s-1,
    my(S=oriented_ideals(K,Q,mask),R=bnrinit(K,ray_modulus(K,S[1]),1,3));
    raycount+=3^localized_rank(R,S[2])-1);
  for(j=0,3^s-1,
    my(a=vector(s,i,(j\3^(i-1))%3),c=vector(s,i,sum(k=1,s,L[i,k]*a[k])%3));
    my(f=prod(i=1,s,if(a[i],Q[i],1)),fields,signs=prod(i=1,s,if(a[i] || c[i],1,2)));
    if(!mapisdefined(cache,f,&fields),
      fields=apply(P->nfinit(P),nflist("S3",-D*f^2,1));
      foreach(fields,E,if(E.disc!=D*f^2,error("cubic discriminant")));mapput(cache,f,fields));
    foreach(fields,E,
      my(good=1);for(i=1,s,nlocal++;if(a[i] && c[i],twists++);if(!local_matches(E,Q[i],a[i],c[i]),good=0;break));
      if(good,cubiccount+=2*signs))
  );
  if(cubiccount!=raycount,error("ray and signed cubic counts ",[D,Q,raycount,cubiccount]));
  return([raycount,nlocal,twists])
}

cubic_census(Q,X) = {
  my(L=frobenius_logs(Q),n=0,counts=[0,0,0]);
  for(d=5,X,my(D=-d);if(!isfundamental(D) || !prod(i=1,#Q,kronecker(D,Q[i])==1),next);
    counts+=field_cubic_check(D,Q,L);n++);
  print("Independent cubic comparison at ",Q," log matrix=",L," fields=",n,
    " nontrivial oriented characters=",counts[1]," local checks=",counts[2]," ramified nonzero twists=",counts[3]);
  return(n)
}

main() = {
  my(primes=0);
  foreach([[-47,0],[-87,0],[-4027,0],[-47,1],[-87,1],[-4027,1],[-87,2],[-4027,2]],item,
    primes+=walk_sample(item[1],item[2],10000));
  print("Verified oriented rank changes=",primes);
  walk_census([7,13],20000);walk_census([19,37],20000);
  cubic_census([7,13],750);cubic_census([7,19],450);
  cubic_census([7,13,19],65);
  print("All one-sided walk and independent cubic counts passed")
}

default(parisizemax,768000000);
main();
quit
