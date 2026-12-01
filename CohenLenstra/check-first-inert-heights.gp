\\ Recover factor lengths from first inert primes and splitting in cubic fields.
\\ Test liftability by evaluating the cubic character on every p-power order class.

prime_in_form(Q,avoid) = {
  my(b=0,coeff=Vec(Q));
  while(1,b++;
    for(u=-b,b,for(v=0,b,if(max(abs(u),v)!=b,next);
      my(n=coeff[1]*u^2+coeff[2]*u*v+coeff[3]*v^2);
      if(n>1 && gcd(n,avoid)==1 && isprime(n),return(n))
    )))
};

first_prime(f,D) = {
  my(disc=poldisc(f));
  forprime(q=2,sqrtint((-D)\3),
    if(kronecker(D,q)!=1,next);
    if(disc%q,if(polisirreducible(Mod(1,q)*f),return(q)),
      if(idealprimedec(nfinit(f),q)[1].f==3,return(q)))
  );
  error("no inert prime for ",f)
};

test_heights(D) = {
  my(fs=nflist("S3",-D,1),Q0=Qfb(1,D%2,((D%2)^2-D)/4),forms=List());
  for(a=1,sqrtint((-D)\3),for(b=1-a,a,
    if((b^2-D)%(4*a),next);
    my(c=(b^2-D)/(4*a));if(c<a || (c==a && b<0),next);
    listput(forms,Qfb(a,b,c))
  ));
  my(h=#forms,eMax=valuation(h,3),cuts=vector(#fs,j,first_prime(fs[j],D)));
  my(heights=vector(#fs,j,eMax+1),avoid=(-D)*prod(j=1,#fs,abs(poldisc(fs[j]))));
  for(i=1,h,
    my(Q=forms[i]);if(Q==Q0,next);
    my(z=Q,e=0);while(e<eMax && z!=Q0,z=qfbpow(z,3);e++);
    if(z!=Q0,next);
    my(q=prime_in_form(Q,avoid));if(kronecker(D,q)!=1,error("represented prime",D,q));
    for(j=1,#fs,
      my(n=#polrootsmod(fs[j],q));
      if(n==0,heights[j]=min(heights[j],e),if(n!=3,error("unexpected cubic type",D,q)))
    )
  );
  if(vecmax(heights)>eMax,error("a cubic character escaped every primary class",D));
  my(ps=Set(cuts),labels=vector(#ps,i,vecmax(vector(#fs,j,if(cuts[j]==ps[i],heights[j],0)))));
  my(K=bnfinit(quadpoly(D),1));if(!bnfcertify(K) || K.no!=h,error("independent class group",D));
  my(cyc=select(n->n>0,apply(n->valuation(n,3),K.cyc)));
  if(vecsort(labels)!=vecsort(cyc),error("length mismatch",D,labels,K.cyc));
  for(a=1,eMax+1,
    my(active=select(j->heights[j]>=a,[1..#fs]),marks=Set(vector(#active,j,cuts[active[j]])));
    my(r=sum(j=1,#cyc,cyc[j]>=a));
    if(#marks!=r || #active!=(3^r-1)/2,error("lift space",D,a));
    for(i=1,r,if(sum(j=1,#active,cuts[active[j]]==marks[i])!=3^(r-i),error("higher pivot block",D,a)))
  );
  print("D, class number, cyclic factors, first primes, largest lift exponents ",[D,h,K.cyc,ps,labels]);
  print("cubic records [first prime, largest lift exponent] ",vecsort(vector(#fs,j,[cuts[j],heights[j]])))
};

run() = {
  foreach([-199,-983,-3299,-3956,-4027,-3321607],D,test_heights(D));
  print("PASS all lift levels, multiplicities and full 3-Sylow types for the six fields")
};
iferr(run(),err,print("FAILED ",err);quit(1));
quit(0);
