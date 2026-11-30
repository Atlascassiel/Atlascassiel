\\ A fixed list of primes for every imaginary quadratic field in the sample.
\\ At 3 the independent calculation uses every Hasse cubic.

unseen_cubics(X,qs) = {
  my(polys=nflist("S3",[1,X],1),last=vector(X),cnt=vector(X));
  for(i=1,#polys,
    my(f=polys[i],D=nfdisc(f));
    if(!isfundamental(D),next);
    my(pd=poldisc(f),nf=0,first=#qs+1);cnt[-D]++;
    for(j=1,#qs,
      my(q=qs[j]);if(kronecker(D,q)!=1,next);
      my(inert);
      if(pd%q,inert=polisirreducible(Mod(1,q)*f),
        if(!nf,nf=nfinit(f));inert=(idealprimedec(nf,q)[1].f==3));
      if(inert,first=j;break)
    );
    last[-D]=max(last[-D],first)
  );
  return([last,cnt])
}

common_primes(X) = {
  my(pool=primes([401,800]),qs=vector(32,j,pool[1+(17*(j-1)+9)%#pool]));
  if(#Set(qs)!=#qs,error("list repeats a prime"));
  my(ps=[3,5,7],stop=[1,2,4,8,16,32],miss=matrix(#ps,#stop),nontriv=vector(#ps));
  my(cubs=unseen_cubics(X,qs),all=0,cert=0,last=vector(#ps));
  for(m=3,X,
    my(D=-m);if(!isfundamental(D),next);
    all++;my(h=qfbclassno(D));
    if(gcd(h,105)==1,if(cubs[2][m],error("unexpected cubic"));next);
    my(K=bnfinit(quadpoly(D),1));
    if(!bnfcertify(K) || K.no!=h,error("class group check ",D));cert++;
    my(rows=vector(#ps,i,select(j->K.cyc[j]%ps[i]==0,[1..#K.cyc])));
    my(base=vector(#ps,i,matrix(#rows[i],0)),seen=vector(#ps),needed=0,due=1);
    for(i=1,#ps,if(#rows[i],nontriv[i]++;needed++));
    if(3^#rows[1]!=2*cubs[2][m]+1,error("Hasse count ",D));
    for(j=1,#qs,
      if(needed && kronecker(D,qs[j])==1,
        my(coords=bnfisprincipal(K,idealprimedec(K,qs[j])[1],0));
        for(i=1,#ps,
          if(seen[i]==#rows[i],next);
          my(col=Col(vector(#rows[i],a,Mod(coords[rows[i][a]],ps[i]))));
          my(candidate=matconcat([base[i],col]));
          if(matrank(candidate)>seen[i],
            base[i]=candidate;seen[i]++;
            if(seen[i]==#rows[i],needed--;last[i]=max(last[i],j))
          )
        )
      );
      if((seen[1]<#rows[1])!=(cubs[1][m]>j),error("independent quotient comparison ",[D,j]));
      if(j==stop[due],
        for(i=1,#ps,miss[i,due]+=(seen[i]<#rows[i]));
        due++
      )
    )
  );
  print("X=",X," fields=",all," certified class groups=",cert," primes=",qs);
  print("list lengths=",stop);
  for(i=1,#ps,print("p=",ps[i]," nontrivial fields=",nontriv[i]," missed at each length=",miss[i,],
    " latest detection among successes=",last[i]))
}
common_primes(30000)
