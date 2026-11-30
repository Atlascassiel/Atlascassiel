\\ Distinguish unramified cyclic extensions of dihedral quintic fields.
\\ For a completely split rational prime, count the primes of the quintic
\\ which split again in each cyclic class field. Exactly two rules out
\\ the Heisenberg normal closure. The Kondo polynomials and class groups
\\ are from Lemmermeyer, Class groups of dihedral extensions, Section 9.

kondo_quintic(b) = x^5-2*x^4+(b+2)*x^3-(2*b+1)*x^2+b*x+1;

character_lines(p,n) = {
  my(lines=List());
  for(code=1,p^n-1,
    my(v=vector(n,i,(code\p^(i-1))%p),first=1);
    while(v[first]==0,first++);
    if(v[first]==1,listput(lines,v))
  );
  Vec(lines)
}

build_cover(B,D,indices,character) = {
  my(p=5,ray=bnrinit(B,1,1),groups=subgrouplist(ray,[p]),v=vector(#ray.cyc));
  for(j=1,#ray.cyc,
    my(u=bnfisprincipal(B,ray.gen[j],0));
    v[j]=sum(i=1,#indices,character[i]*u[indices[i]])%p
  );
  my(selected=select(H->lift(Mod(v*H,p))==vector(#v),groups));
  if(#selected!=1,error("character did not select one quintic class field"));
  my(P=bnrclassfield(ray,selected[1],2),E=nfinit(P),subs=nfsubfields(E,5,1));
  if(poldegree(P)!=25 || E.disc!=D^10 || E.sign!=[5,10],error("degree-25 invariants"));
  if(#subs!=1 || !nfisisom(subs[1],subst(B.pol,y,x)),error("missing unique quintic subfield"));
  if(#nfgaloisconj(E)!=5,error("unexpected automorphism group"));
  print(" degree-25 discriminant=",E.disc," defining polynomial=",P)
}

prime_filter(b,D,limit) = {
  my(p=5,f=subst(kondo_quintic(b),x,y),B=bnfinit(f,1),Q=bnfinit(quadpoly(D),1));
  if(B.disc!=D^2 || !isfundamental(D) || D>=0,error("inconsistent discriminants"));
  if(!bnfcertify(Q) || !bnfcertify(B),error("class group certification failed"));
  my(rank=#select(t->t%p==0,Q.cyc),indices=select(i->B.cyc[i]%p==0,[1..#B.cyc]));
  my(chars=character_lines(p,#indices),n=#chars,first=vector(n),hist=matrix(n,p+1));
  my(split=0,expected=(p^(rank-1)-1)/(p-1));
  forprime(q=2,limit,
    if(D%q==0,next);
    my(primes=idealprimedec(B,q));
    if(#primes!=p,next);
    my(classes=matrix(#indices,p));
    for(j=1,p,
      my(u=bnfisprincipal(B,primes[j],0));
      for(i=1,#indices,classes[i,j]=u[indices[i]]%p)
    );
    split++;
    for(i=1,n,
      my(count=0);
      for(j=1,p,if((chars[i]*classes[,j])%p==0,count++));
      hist[i,count+1]++;
      if(count==2 && !first[i],first[i]=q)
    )
  );
  my(passed=select(i->!first[i],[1..n]));
  if(#passed!=expected,error("need more split primes or the prediction failed: ",D));
  for(i=1,#passed,for(j=2,p-1,if(hist[passed[i],j+1],error("forbidden intermediate count"))));
  print("D=",D," quadratic=",Q.cyc," quintic=",B.cyc," completely split primes=",split,
    " expected surviving character lines=",expected);
  for(i=1,n,print(" character=",chars[i]," split counts 0..5=",Vec(hist[i,]),
    " first exactly-two witness=",first[i]));
  if(#passed==1,build_cover(B,D,indices,chars[passed[1]]));
}

run_checks() = {
  prime_filter(1,-103,1000);
  prime_filter(19,-38047,5000);
  prime_filter(39,-280847,20000);
  print("all dihedral prime-filter checks passed")
}

default(parisizemax,750000000);
default(nbthreads,2);
default(threadsizemax,200000000);
run_checks();
quit
