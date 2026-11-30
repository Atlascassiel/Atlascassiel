\\ Recover the subgroup of split prime forms directly from principal relations.
\\ No quadratic class number is an input to relation_subgroup.

relation_subgroup(D,bound,display=0) = {
  my(qs=select(q->kronecker(D,q)==1,primes([2,bound])),m=#qs);
  my(id=Qfb(1,D%4!=0,(-D+(D%4!=0))\4),forms=List([id]));
  my(words=Map(),R=matrix(m,m));
  mapput(words,id,vector(m));
  for(i=1,m,
    my(g=qfbred(qfbprimeform(D,qs[i])),z=g,n=1,old=#forms,w);
    while(!mapisdefined(words,z,&w),z=qfbcomp(z,g);n++);
    for(j=1,m,R[j,i]=-w[j]);R[i,i]+=n;
    z=id;
    for(a=1,n-1,
      z=qfbcomp(z,g);
      for(j=1,old,
        my(u=qfbcomp(z,forms[j]),v=mapget(words,forms[j]));
        if(mapisdefined(words,u),error("duplicate normal form"));
        v[i]=a;mapput(words,u,v);listput(forms,u)
      )
    );
    if(#forms!=n*old,error("relative order or coset count"))
  );
  my(invariants=if(m,select(n->n>1,matsnf(R)),[]));
  if(vecprod(invariants)!=#forms,error("Smith determinant"));
  for(i=1,m,
    my(z=id);
    if(4*prod(j=1,m,qs[j]^abs(R[j,i])) < -D,error("nonzero short relation"));
    for(j=1,m,if(R[j,i],z=qfbcomp(z,qfbpow(qfbprimeform(D,qs[j]),R[j,i]))));
    if(z!=id,error("nonprincipal proposed relation"))
  );
  foreach([3,5,7,11],p,
    my(t=1,exp=if(#invariants,valuation(invariants[1],p),0));
    for(j=1,exp,
      t*=p;
      if(sum(i=1,#forms,qfbpow(forms[i],t)==id)!=prod(i=1,#invariants,gcd(t,invariants[i])),
        error("torsion orders disagree with Smith form"))
    )
  );
  if(display,print("D=",D," bound=",bound," split primes=",qs," relation matrix=",R,
    " generated invariant factors=",invariants));
  return([invariants,qs])
}

relation_check(bound,prime_bound) = {
  my(count=0,partial=vector(4),pr=[3,5,7,11]);
  for(t=1,bound,
    my(D=-t);if(!isfundamental(D),next);
    my(v=relation_subgroup(D,prime_bound),h=vecprod(v[1]));
    my(K=bnfinit(quadpoly(D),1));if(!bnfcertify(K),error("class group certificate"));
    my(S=vector(#v[2],i,idealprimedec(K,v[2][i])[1]));
    my(index=if(#S,bnfsunit(K,S)[5][1],K.no));
    if(h*index!=K.no,error("independent S-class index"));
    for(i=1,4,
      my(p=pr[i],small=select(j->j>0,apply(n->valuation(n,p),v[1])));
      my(full=select(j->j>0,apply(n->valuation(n,p),K.cyc)));
      if(small!=full,partial[i]++);
      if((small==full)!=(index%p!=0),error("wrong exact Sylow type"))
    );count++
  );
  print("fields=",count," |D| upper bound=",bound," rational prime bound=",prime_bound,
    " p=",pr," exact Sylow mismatches=",partial);
  print("all independent ideal-relation checks passed")
}

default(parisizemax,512000000);
if(101^2+3299!=4*3^3*5^3,error("worked mixed norm identity"));
relation_subgroup(-3299,5,1);
relation_subgroup(-4027,13,1);
relation_subgroup(-85012,47,1);
relation_check(10000,19);
quit
