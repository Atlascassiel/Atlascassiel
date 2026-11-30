\\ The finite character sum uses only D and ell. The norm equation and the
\\ certified PARI class group check it independently.

coefficient_table(D) = {
  my(d=-D,chi=vector(d,a,kronecker(D,a)),h=-sum(a=1,d,a*chi[a])/d);
  if(D>=-4 || !isfundamental(D) || denominator(h)!=1,error("quadratic character"));
  my(s=vector(d),partial=0);
  for(j=0,d-1,s[j+1]=h-partial;if(j>0,partial+=chi[j]));
  return([h,s])
}

character_product(D,ell,table) = {
  my(d=-D,b=lift(1/Mod(ell,d)),j=0,U=Mod(1,ell),aug=0);
  for(a=1,ell-1,
    j=(j+b)%d;my(c=table[j+1]);
    U*=Mod(a,ell)^c;aug+=c
  );
  if(aug!=0,error("nonzero augmentation at a split prime"));
  return(U)
}

check_bernoulli_coefficients(D,ell,table) = {
  my(d=-D,b=lift(1/Mod(ell,d)),totals=vector(ell-1));
  for(a=1,d*ell,if(a%ell,totals[a%ell]-=a*kronecker(D,a)));
  for(a=1,ell-1,if(totals[a]/(d*ell)!=table[1+(a*b)%d],error("Bernoulli coefficient")));
}

prime_generator_unit(D,ell,n) = {
  my(b=D%2,c=(b^2-D)/4,principal=Qfb(1,b,c));
  my(reps=qfbsolve(principal,ell^n,1));if(!#reps,error("primitive principal power"));
  my(x=reps[1][1],y=reps[1][2]);
  my(roots=polrootsmod('z^2-b*'z+c,ell),units=select(a->a!=0,apply(z->x+y*z,roots)));
  if(#units!=1 || gcd(x,y)!=1,error("norm representation at split prime"));
  return(units[1])
}

tame_sample(D,p,limit,show) = {
  my(d=-D,entry=coefficient_table(D),h=entry[1],table=entry[2],t=valuation(h,p));
  my(K=bnfinit(quadpoly(D),1),maxk=max(1,t),qualified=vector(maxk),nonzero=vector(maxk),sums=vector(maxk));
  if(!bnfcertify(K) || K.no!=h,error("class number certificate"));
  my(trials=0,raw=0,norms=0,example=0,pairings=0);
  my(alphas=vector(#K.cyc,i,bnfisprincipal(K,idealpow(K,K.gen[i],K.cyc[i]),1)[2]));
  my(bad=prod(i=1,#K.cyc,idealnorm(K,K.gen[i])));
  forprime(ell=3,limit,
    my(v=valuation(ell-1,p)-valuation(d,p));
    if(v<1 || kronecker(D,ell)!=1,next);
    my(U=character_product(D,ell,table),k=min(v,maxk));
    if(raw<2 && d*ell<=4000000,check_bernoulli_coefficients(D,ell,table);raw++);
    my(P=idealprimedec(K,ell)[1],classvec=bnfisprincipal(K,P,0),n=1);
    for(i=1,#K.cyc,n=lcm(n,K.cyc[i]/gcd(classvec[i],K.cyc[i])));
    if(t>0 && bad%ell,
      my(place=nfmodprinit(K,idealprimedec(K,ell)[2]),product=nfmodpr(K,lift(U),place));
      for(i=1,#K.cyc,
        my(a=valuation(K.cyc[i],p));if(a==0,next);
        my(m=K.cyc[i]/p^a,x=lift(Mod(classvec[i],p^a)/m));
        product*=nfmodpr(K,alphas[i],place)^(2*(h/p^t)*x*p^(t-a))
      );
      if(product^((ell-1)/p^min(k,t))!=1,error("same-prime class and Kummer pairing ",[D,p,ell]));
      pairings++
    );
    if(trials<24,
      my(u=prime_generator_unit(D,ell,n));
      if((U*u^(2*h/n))^((ell-1)/p^k)!=1,error("tame unit identity ",[D,p,ell,k,n]));
      norms++
    );
    for(j=1,k,
      my(root=U^((ell-1)/p^j),vchar=if(root==1,1,if(root^p==1,-1/(p-1),0)));
      qualified[j]++;nonzero[j]+=(root!=1);sums[j]+=vchar;
      if(j==1 && root!=1 && !example,example=ell);
      if(j<=t && denominator(h/n)!=1,error("class order"));
      if(j<=t && valuation(h/n,p)>=j && root!=1,error("local prime order obstruction"))
    );
    trials++
  );
  if(t>=1,
    my(typ=select(x->x>1,apply(a->p^valuation(a,p),K.cyc)));
    my(target=vector(t,j,prod(i=1,#typ,gcd(typ[i],p^(t-j)))/p^t));
    if(#typ>1 && nonzero[1],error("noncyclic class group derivative nonzero"));
    if(show,print("D=",D," p=",p," type=",typ," primes=",qualified," nonzero=",nonzero,
      " first witness=",example," normalized sums=",sums," limiting means=",target))
  );
  return([trials,norms,raw,pairings])
}

run_tame_samples() = {
  my(cases=[[-23,3],[-419,3],[-1423,3],[-4027,3],[-3299,3],[-87,3],[-47,5],[-11199,5],[-151,7]],C=[0,0,0,0]);
  for(i=1,#cases,C+=tame_sample(cases[i][1],cases[i][2],3200,1));
  print("Prime products, independent norm certificates, raw Bernoulli and same-prime pairing comparisons = ",C);
  print("All tame class group derivative tests passed")
}

tame_tower(D,p,ell,levels,certdepth) = {
  my(d=-D,entry=coefficient_table(D),h=entry[1],t=valuation(h,p),table=entry[2]);
  if(!t || levels<1 || (ell-1)%p^max(levels,1+valuation(d,p)) || kronecker(D,ell)!=1,
    error("invalid tame tower ",[D,p,ell,levels]));
  my(U=character_product(D,ell,table),minimal=(U^((ell-1)/p)!=1));
  my(g=znprimroot(ell),inv=lift(1/Mod(ell,d)),increments=vector(levels),height=t);
  for(j=1,levels,
    my(m=p^j,coeff=vector(m),unit=Mod(1,ell));
    for(a=0,ell-2,
      coeff[1+a%m]+=table[1+(lift(unit)*inv)%d];unit*=g
    );
    if(vecsum(coeff)!=0,error("constant Euler zero"));
    my(theta=Polrev(coeff),norm=abs(polresultant(polcyclo(m),theta)));
    if(!norm,error("zero at a primitive character"));
    increments[j]=valuation(norm,p);height+=increments[j];
    if(increments[j]<1 || (increments[j]==1)!=minimal,error("growth criterion"));
    if(j<=certdepth,
      my(real=polsubcyclo(ell,m),pol=polredbest(polcompositum(quadpoly(D),real)[1]));
      my(E=bnfinit(pol,1));
      if(poldegree(pol)!=2*m || !bnfcertify(E) || valuation(E.no,p)!=height,
        error("independent extension class number ",[D,p,ell,j,E.no,height]));
      my(typ=select(a->a>1,apply(a->p^valuation(a,p),E.cyc)));
      if((#typ==1)!=minimal,error("whole class group cyclicity ",[D,p,ell,j,typ]));
      print("Certified degree ",2*m," D=",D," p=",p," ell=",ell," h(extension)=",E.no," p-group=",typ)
    )
  );
  print("Tame tower D=",D," p=",p," ell=",ell," derivative unit=",minimal,
    " successive class number valuations added=",increments);
  return(increments)
}

tame_tower_examples(extended=0) = {
  tame_tower(-23,3,13,1,1);
  tame_tower(-31,3,19,2,if(extended,2,1));
  tame_tower(-419,3,7,1,1);
  my(ell=7);while(kronecker(-4027,ell)!=1 || ell%3!=1,ell=nextprime(ell+1));
  tame_tower(-4027,3,ell,1,1);
  tame_tower(-47,5,61,1,1);
  my(q=2);while(q%81!=1 || kronecker(-31,q)!=1,q=nextprime(q+1));
  tame_tower(-31,3,q,4,0);
  my(r=2);while(r%27!=1 || kronecker(-4027,r)!=1,r=nextprime(r+1));
  tame_tower(-4027,3,r,3,0);
  print("All tame tower norm and class group checks passed")
}

cyclicity_census(X,limits) = {
  my(fields=0,ps=[3,5,7],positive=vector(3),cyclic=vector(3),seen=matrix(3,#limits));
  my(exact9=[0,0],where9=vector(#limits),largest=vector(3));
  for(d=5,X,
    my(D=-d);if(!isfundamental(D),next);
    my(entry=coefficient_table(D),h=entry[1]);fields++;
    if(gcd(h,105)==1,next);
    my(K=bnfinit(quadpoly(D),1));
    if(K.no!=h || !bnfcertify(K),error("quadratic census certificate"));
    for(i=1,#ps,
      my(p=ps[i],t=valuation(h,p));if(!t,next);
      my(rank=sum(j=1,#K.cyc,K.cyc[j]%p==0),first=0);positive[i]++;
      cyclic[i]+=(rank==1);
      if(p==3 && t==2,exact9[1]++;exact9[2]+=(rank==1));
      forprime(ell=3,limits[#limits],
        if((ell-1)%p^(1+valuation(d,p)) || kronecker(D,ell)!=1,next);
        if(character_product(D,ell,entry[2])^((ell-1)/p)!=1,first=ell;break)
      );
      if(first,
        if(rank!=1,error("false cyclicity certificate ",[D,p,first]));
        largest[i]=max(largest[i],first);
        for(j=1,#limits,if(first<=limits[j],
          seen[i,j]++;if(p==3 && t==2,where9[j]++)))
      )
    )
  );
  print("Cyclicity census X=",X," fields=",fields," prime cutoffs=",limits);
  for(i=1,#ps,print("p=",ps[i]," nontrivial=",positive[i]," cyclic=",cyclic[i],
    " certified by a tame prime=",Vec(seen[i,])," largest first witness found=",largest[i]));
  print("Order-nine fields and cyclic subfamily=",exact9," finite prime certificates=",where9);
  print("All finite cyclicity certificates passed")
}

default(parisizemax,768000000);
run_tame_samples();
tame_tower_examples();
cyclicity_census(20000,[31,97,313,997]);
quit
