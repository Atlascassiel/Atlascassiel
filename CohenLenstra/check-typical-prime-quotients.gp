\\ A cyclic quotient is selected from each field before looking at any test prime.
\\ Counts of split prime classes that are cubes are independently checked by cubic fields.

weighted_cubic_nonpowers(X,qs) = {
  my(fs=nflist("S3",[1,X],1),ds=vector(#fs),num=vector(X),A=vector(#qs));
  for(i=1,#fs,ds[i]=nfdisc(fs[i]);if(isfundamental(ds[i]),num[-ds[i]]++));
  for(i=1,#fs,
    my(D=ds[i]);if(!isfundamental(D),next);
    my(f=fs[i],pd=poldisc(f),nf=0,T=1+2*num[-D]);
    for(j=1,#qs,
      my(q=qs[j]);if(kronecker(D,q)!=1,next);
      my(w);
      if(pd%q,w=polisirreducible(Mod(1,q)*f),
        if(!nf,nf=nfinit(f));w=(idealprimedec(nf,q)[1].f==3));
      if(w,A[j]+=3/T)
    )
  );
  return(A)
}

transposed_counts(X) = {
  my(qs=primes([401,800]),ms=[3,5,7,9,25],ps=[3,5,7,3,5]);
  my(A=matrix(#ms,#qs),N=vector(#ms),all=0,prime3=vector(#qs));
  my(cubes=matrix(2,#qs),true1=0,true2=0,true12=0,box=matrix(12,12));
  for(l=3,X,
    my(D=-l);if(!isfundamental(D),next);
    all++;my(h=qfbclassno(D),K=0,cyc=[],ix=vector(#ms));
    if(gcd(h,105)>1,
      K=bnfinit(quadpoly(D),1);if(!bnfcertify(K)||K.no!=h,error("class group ",D));
      cyc=K.cyc;
      for(i=1,#ms,for(t=1,#cyc,if(cyc[t]%ms[i]==0,ix[i]=t;N[i]++;break)))
    );
    my(T1=prod(t=1,#cyc,gcd(3,cyc[t])),T2=prod(t=1,#cyc,gcd(9,cyc[t])));
    true1+=1/(2*T1);true2+=1/(2*T2);true12+=1/(4*T1*T2);
    my(one=vector(12),two=vector(12));
    for(j=1,#qs,
      my(q=qs[j]);if(kronecker(D,q)!=1,next);
      my(v=if(K,bnfisprincipal(K,idealprimedec(K,q)[1],0),[]));
      for(i=1,#ms,if(ix[i] && v[ix[i]]%ps[i]!=0,A[i,j]++));
      my(b1=prod(t=1,#cyc,v[t]%gcd(3,cyc[t])==0),b2=prod(t=1,#cyc,v[t]%gcd(9,cyc[t])==0));
      prime3[j]+=1-b1;cubes[1,j]+=b1;cubes[2,j]+=b2;
      if(j<=12,one[j]=b1);if(j>#qs-12,two[j-(#qs-12)]=b2)
    );
    box+=Col(one)*Mat(two)
  );
  my(check=weighted_cubic_nonpowers(X,qs));
  if(prime3!=check,error("character-weighted cubic census"));
  print("X=",X," fields=",all," primes in [401,800]=",#qs);
  for(i=1,#ms,
    my(row=Vec(A[i,]),target=(ps[i]-1)/(2*ps[i]));
    print("chosen C",ms[i]," quotient: family=",N[i]," min/median/max/expected=",
      [vecmin(row),vecsort(row)[(#qs+1)\2],vecmax(row),N[i]*target])
  );
  my(vals=concat(vector(12,i,Vec(box[i,]))));
  print("split cubes, split ninth powers: means over primes=",[vecsum(Vec(cubes[1,]))/#qs,vecsum(Vec(cubes[2,]))/#qs],
    " exact field baselines=",[true1,true2]);
  print("mixed distinct-prime pairs=",#vals," observed mean=",vecsum(vals)/#vals," exact baseline=",true12,
    " observed range=",[vecmin(vals),vecmax(vals)]);
  print("independent cubic-field noncube totals agree at every prime")
}
transposed_counts(12000)
