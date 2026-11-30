\\ Three independent tests of the power class of an ideal above a split prime.
\\ The quadratic norm test uses ideal arithmetic and binary forms.

reduced_form_ideals(K,D) = {
  my(v=List(),f=K.pol,parity=D%2);
  for(a=1,sqrtint(abs(D)\3),
    forstep(b=-a+((-a-D)%2),a,2,
      if((b^2-D)%(4*a),next);
      my(c=(b^2-D)/(4*a));
      if(a>c || ((abs(b)==a || a==c) && b<0) || gcd(gcd(a,b),c)!=1,next);
      my(beta=Mod(variable(f)-(b+parity)/2,f));
      listput(v,idealhnf(K,matconcat([nfalgtobasis(K,a),nfalgtobasis(K,beta)])));
    )
  );
  return(Vec(v))
}

norm_represents_one(K,J,D) = {
  my(n=idealnorm(K,J),a=nfeltnorm(K,J[,1]),c=nfeltnorm(K,J[,2]));
  my(b=nfeltnorm(K,J[,1]+J[,2])-a-c);
  if(a%n || b%n || c%n,error("norm form not integral"));
  my(f=Qfb(a/n,b/n,c/n));
  if(b^2-4*a*c!=D*n^2,error("wrong normalized discriminant"));
  return(qfbred(f)==Qfb(1,D%2,((D%2)-D)/4))
}

cubic_list(bound) = {
  my(M=Map(),v=nflist("S3",[1,bound],1));
  for(i=1,#v,
    my(f=v[i],D=nfdisc(f));if(!isfundamental(D),next);
    my(old);if(!mapisdefined(M,D,&old),old=[]);
    mapput(M,D,concat(old,[f]))
  );
  return(M)
}

all_cubics_split(polys,q) = {
  for(i=1,#polys,
    my(f=polys[i]);
    if(poldisc(f)%q,
      if(matsize(factormod(f,q))[1]!=3,return(0)),
      if(#idealprimedec(nfinit(f),q)!=3,return(0))
    )
  );
  return(1)
}

check_norm_readings(D,bound,levels,polys) = {
  my(F=bnfinit(quadpoly(D),1));if(!bnfcertify(F),error("class group certificate"));
  my(K=F.nf,B=reduced_form_ideals(K,D),qs=select(q->kronecker(D,q)==1,primes([2,bound])));
  if(#B!=F.no,error("reduced ideals and class number differ ",D));
  my(hits=vector(#levels),tested=0,roots=vector(#levels,i,prod(j=1,#F.cyc,gcd(levels[i],F.cyc[j]))));
  for(i=1,#levels,
    my(m=levels[i],powers=vector(#B,j,idealpow(K,B[j],m)));
    for(j=1,#qs,
      my(q=qs[j],P=idealprimedec(K,q)[1],v=bnfisprincipal(F,P,0));
      my(in_image=prod(k=1,#F.cyc,(v[k]%gcd(m,F.cyc[k]))==0));
      my(count=sum(k=1,#B,norm_represents_one(K,idealmul(K,P,powers[k]),D)));
      if(count!=in_image*roots[i],error("wrong number of ideal roots ",[D,q,m,count,v]));
      if(m==3 && in_image!=all_cubics_split(polys,q),error("cubic splitting disagrees ",[D,q]));
      hits[i]+=in_image;tested++
    )
  );
  return([#qs,hits,roots,tested])
}

sample_prime_powers() = {
  my(maxD=500,M=cubic_list(4027),levels=[3,9,5,25,7],n=0,tested=0);
  for(t=1,maxD,
    my(D=-t,v);if(!isfundamental(D),next);
    if(!mapisdefined(M,D,&v),v=[]);
    my(z=check_norm_readings(D,29,levels,v));
    n++;tested+=z[4]
  );
  print("norm-form census: fields=",n," degrees=",levels," split-prime/degree tests=",tested);
  foreach([-23,-3299,-4027],D,
    my(v);if(!mapisdefined(M,D,&v),v=[]);
    foreach([97,10000],Y,
      my(z=check_norm_readings(D,Y,[3,9,27],v));
      print("D=",D," bound=",Y," split=",z[1]," hits at 3,9,27=",z[2]," true torsion counts=",z[3])
    )
  );
  print("all norm-form and cubic power-class checks passed")
}

default(parisizemax,512000000);
sample_prime_powers();
quit
