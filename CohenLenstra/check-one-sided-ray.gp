\\ A ray class group at one prime, with its conjugate prime inverted.

one_side(K,ell) = {
  my(P=idealprimedec(K,ell),ray=bnrinit(K,P[1],1),v=bnrisprincipal(ray,P[2],0));
  if(#P!=2,error("expected split rational prime"));
  my(r=#ray.cyc);if(!r,return([]));
  return(Vec(select(x->x>1,matsnf(matconcat([matdiagonal(ray.cyc),v])))))
}

factorial_value(D,ell) = {
  my(d=-D,inv=lift(1/Mod(d,ell)),pos=0,F=vector(ell),value=Mod(1,ell));
  F[1]=value;for(r=1,ell-1,F[r+1]=r*F[r]);
  for(a=1,d,
    pos=(pos+inv)%ell;my(c=kronecker(D,a));
    if(c,value*=F[if(pos,pos,ell)]^(-c))
  );
  return(value)
}

compatible_ramified(f,ell) = {
  my(K=nfinit(f),ps=idealprimedec(K,ell));
  if(#ps!=1 || ps[1].e!=3,return(0));
  my(P=ps[1],pi=P[2]);
  if(idealval(K,pi,P)!=1,error("tame local uniformizer"));
  my(u=nfeltdiv(K,ell,nfeltpow(K,pi,3)),red=nfmodpr(K,u,nfmodprinit(K,P)));
  return(red^((ell-1)/3)==1)
}

one_side_cubics(D,ell) = {
  my(U=0,R=0,allram=0);
  foreach(nflist("S3",-D,1),f,
    if(nfdisc(f)!=D,error("ordinary cubic discriminant"));
    if(#idealprimedec(nfinit(f),ell)==3,U++)
  );
  foreach(nflist("S3",-D*ell^2,1),f,
    if(nfdisc(f)!=D*ell^2,error("ramified cubic discriminant"));
    allram++;R+=compatible_ramified(f,ell)
  );
  return([U,R,allram])
}

ray_sample(ell,limit,independent_limit) = {
  my(N=0,ordinary=0,changed=0,units=0,small=[0,0,0],direct=0,normchecks=0);
  for(d=5,limit,
    my(D=-d);if(!isfundamental(D) || kronecker(D,ell)!=1,next);
    my(K=bnfinit(quadpoly(D),1));
    if(!bnfcertify(K),error("base field certificate"));
    my(A=one_side(K,ell),T=prod(i=1,#K.cyc,gcd(3,K.cyc[i])),B=prod(i=1,#A,gcd(3,A[i])));
    if(d<=independent_limit,
      my(c=one_side_cubics(D,ell));
      if(B!=1+2*(c[1]+c[2]),error("independent local cubic comparison ",[D,ell,B,c]));
      small+=c;direct++;
      my(W=factorial_value(D,ell),order=prod(i=1,#A,A[i]));
      forprime(p=3,ell-1,
        my(e=valuation(ell-1,p)-valuation(d,p));
        if(e<1,next);
        if(min(valuation(order,p),e)!=e-valuation(znorder(W^((ell-1)/p^e)),p),
          error("ray and prime sum valuations ",[D,p,ell,order]));
        normchecks++
      )
    );
    N++;ordinary+=T;changed+=B;units+=(B==1)
  );
  print("One-sided q=",ell," X=",limit," fields=",N," ordinary total=",ordinary,
    " changed total=",changed," prime-to-three order=",units," field-by-field cubics=",direct,
    " cubic 111, matching ramified, all ramified=",small," valuation checks=",normchecks)
}

two_prime_census(q,r,limit,independent_limit) = {
  my(N=0,both=0,M1=0,M2=0,shared=0,verified=0);
  for(d=5,limit,
    my(D=-d);if(!isfundamental(D) || kronecker(D,q)!=1 || kronecker(D,r)!=1,next);
    my(K=bnfinit(quadpoly(D),1));if(!bnfcertify(K),error("quadratic pair certificate"));
    my(A=one_side(K,q),B=one_side(K,r),m=(prod(i=1,#A,gcd(A[i],3))-1)/2,n=(prod(i=1,#B,gcd(B[i],3))-1)/2);
    my(ray=bnrinit(K,1,1,3),rel=matdiagonal(ray.cyc));
    if(#ray.cyc,
      rel=matconcat([rel,bnrisprincipal(ray,idealprimedec(K,q)[1],0),bnrisprincipal(ray,idealprimedec(K,r)[1],0)]));
    my(k=if(#ray.cyc,(vecprod(matsnf(rel))-1)/2,0));
    if(d<=independent_limit,
      my(count=0);foreach(nflist("S3",d,1),f,
        my(E=nfinit(f));if(#idealprimedec(E,q)==3 && #idealprimedec(E,r)==3,count++));
      if(count!=k,error("two-prime common witness"));verified++
    );
    if(k>min(m,n) || ((m+n==0)<1-m-n+k),error("union of cubic witnesses"));
    N++;both+=(m+n==0);M1+=m;M2+=n;shared+=k
  );
  print("Two fixed primes ",[q,r]," X=",limit," fields=",N," both towers minimal=",both,
    " witness totals=",[M1,M2,shared]," finite lower bound=",N-M1-M2+shared," independent common cubics=",verified)
}

default(parisizemax,768000000);
ray_sample(7,40000,1000);
ray_sample(19,40000,1000);
ray_sample(37,20000,650);
two_prime_census(19,37,40000,1500);
print("All one-sided ray, factorial and local cubic comparisons passed");
quit
