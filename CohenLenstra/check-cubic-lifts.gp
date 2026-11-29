\\ Reconstruct 9-, 27- and 81-torsion from the same cubic fields.
\\ The invariant factors below are used only for the independent final check.

represented_prime(a,b,c,avoid) = {
  my(k=0);
  while(1,
    k++;
    for(u=-k,k, for(v=0,k,
      if(max(abs(u),v)!=k, next);
      my(q=a*u^2+b*u*v+c*v^2);
      if(q>1 && gcd(q,avoid)==1 && isprime(q), return(q))
    ))
  )
}

cubic_lift_sample(bound,levels) = {
  my(fields=Map(), forms=Map(), totals=matrix(levels,8), examples=Set([-3299,-4027]));
  my(transitions=Map());
  my(polys=nflist("S3",[1,bound],1));
  for(i=1,#polys,
    my(F=polys[i],D=nfdisc(F),old);
    if(!isfundamental(D),next);
    if(!mapisdefined(fields,D,&old),old=[]);
    mapput(fields,D,concat(old,[F]))
  );
  \\ The sign convention gives one reduced form per proper ideal class.
  for(a=1,sqrtint(bound\3), for(b=1-a,a,
    for(c=a,(bound+b^2)\(4*a),
      if(a==c && b<0,next);
      my(D=b^2-4*a*c, old);
      if(a==1 || !mapisdefined(fields,D),next);
      my(Q=Qfb(a,b,c), unit=Qfb(1,D%2,((D%2)^2-D)/4));
      my(z=Q,first=0);
      for(j=1,levels,z=qfbpow(z,3);if(z==unit,first=j;break));
      if(!first,next);
      if(!mapisdefined(forms,D,&old),old=[]);
      mapput(forms,D,concat(old,[[a,b,c,first]]))
    )
  ));
  for(t=1,bound,
    my(D=-t);
    if(!isfundamental(D),next);
    my(Fs=[],Qs=[]);
    mapisdefined(fields,D,&Fs); mapisdefined(forms,D,&Qs);
    my(K=#Fs,T=vector(levels,j,1),avoid=t,splitCount=matrix(levels,K),primeList=List());
    for(i=1,K,avoid*=abs(poldisc(Fs[i])));
    for(i=1,#Qs,
      my(v=Qs[i],q=represented_prime(v[1],v[2],v[3],avoid));
      if(kronecker(D,q)!=1,error("represented prime did not split at ",[D,q]));
      for(k=v[4],levels,T[k]++);
      if(v[4]==1,listput(primeList,q));
      for(j=1,K,
        my(n=#polrootsmod(Fs[j],q));
        if(n!=0 && n!=3,error("Frobenius is not in A3 at ",[D,q,Fs[j]]));
        if(n==3,for(k=v[4],levels,splitCount[k,j]++))
      )
    );
    if(T[1]!=2*K+1,error("cubic multiplicity and quadratic forms disagree at ",D));
    my(inv=quadclassunit(D)[2],prefix=[valuation(T[1],3)]);
    for(k=1,levels,
      my(Tk=T[k],L=0,split=sum(i=1,K,splitCount[k,i]),E=3*split-K*(Tk-1));
      for(i=1,K,
        if(splitCount[k,i]==Tk-1,L++,
          if(3*(1+splitCount[k,i])!=Tk,error("nontrivial character kernel at ",[D,k])))
      );
      my(S=T[1]-1+E,U=Tk+S,mixed=(T[1]-3)*S);
      my(Tc=prod(i=1,#inv,gcd(3^k,inv[i])),Uc=prod(i=1,#inv,gcd(3^(k+1),inv[i])));
      if(S!=2*Tk*L || [Tk,U]!=[Tc,Uc],error("cubic lift disagrees at ",[D,k,Tk,U,Tc,Uc]));
      my(nextRank=valuation(2*L+1,3), row);
      if(3^nextRank!=2*L+1 || nextRank>prefix[#prefix],error("invalid lift dimension"));
      if(!mapisdefined(transitions,prefix,&row),row=vector(prefix[#prefix]+1));
      row[1+nextRank]++; mapput(transitions,prefix,row); prefix=concat(prefix,nextRank);
      totals[k,]=totals[k,]+[1,K,L,K*(Tk-1),split,E,S,mixed];
      if(k==1 && setsearch(examples,D),
        print("D=",D," T=",Tk," U=",U," represented_primes=",Vec(primeList),
          " cubic_polynomials=",Fs," trivial_evaluations_per_cubic=",splitCount[k,],
          " liftable_cubics=",L," correlation=",E)
      )
    )
  );
  if(bound==100000 && totals[1,]!=[30392,12142,3597,29420,9138,-2006,22278,6264],
    error("first-layer reference count"));
  for(k=1,levels,print("cutoff=",bound," target=",3^(k+1),
    " [fields,cubics,liftable_cubics,nonidentity_tests,split_tests,correlation,marked_cyclic,marked_mixed]=",totals[k,]));
  foreach([[1],[1,1],[1,1,1],[2],[2,1],[2,2]],prefix,
    my(row);if(mapisdefined(transitions,prefix,&row),
      print("rank_history=",prefix," next_rank_counts_from_zero=",row))
  )
}

default(parisizemax,512000000);
cubic_lift_sample(100000,3);
quit
