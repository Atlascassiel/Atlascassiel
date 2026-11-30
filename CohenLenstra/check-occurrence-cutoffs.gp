\\ Compare the exact upstream cutoff with ordinary reduced quadratic forms.
occurrence_forms(D) = {
  my(forms=List());
  for(a=1,sqrtint(D\3),
    forstep(b=-a+(a+D)%2,a,2,
      my(n=b^2+D);
      if(n%(4*a),next);
      my(c=n/(4*a));
      if(c<a || (b<0 && (abs(b)==a || a==c)) || gcd(gcd(a,b),c)!=1,next);
      listput(forms,Qfb(a,b,c))
    )
  );
  return(Vec(forms))
};

occurrence_check(limit) = {
  my(primes=[3,5,7,11,13],hits=matrix(#primes,2,i,j,List()));
  my(sample=vector(limit),numFields=0,groupTests=0,formCount=0);
  \\ The radicand is -m. Its fundamental discriminant is -m or -4m.
  for(m=1,limit,if(issquarefree(m),
    my(D=if(m%4==3,m,4*m));
    if(D<=limit,if(sample[D],error("repeated discriminant"));sample[D]=1)
  ));
  for(D=1,limit,
    if(sample[D]!=isfundamental(-D),error("radicand catalogue mismatch",D));
    if(!sample[D],next);
    numFields++;
    my(F=occurrence_forms(D),h=#F,G=quadclassunit(-D));
    if(G.no!=h || qfbclassno(-D)!=h,error("class number",D));
    formCount+=h;
    for(i=1,#primes,
      my(p=primes[i],e=valuation(h,p));
      if(e!=1 && e!=2,next);
      my(cyclic=0);
      foreach(F,f,if(qfbpow(f,h/p)!=qfbpow(f,0),cyclic=1;break));
      if(cyclic!=(sum(j=1,#G.cyc,G.cyc[j]%p==0)==1),error("primary shape",D,p));
      groupTests++;
      if(cyclic,listput(hits[i,e],D))
    )
  );
  print("cutoff=",limit," fields=",numFields," reduced forms=",formCount," group tests=",groupTests);
  for(i=1,#primes,for(e=1,2,
    my(v=Vec(hits[i,e]),n=#v);
    for(j=2,n,if(v[j]<=v[j-1],error("unordered cutoff")));
    print([primes[i],e,n,if(n,v[1],0),if(n>=10,v[10],0),if(n>=100,v[100],0),if(n,v[n],0)])
  ))
};
