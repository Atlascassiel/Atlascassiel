\\ Recover ordinary class numbers from exact negative values at the quadratic mirror character.
\\ The split-prime test also uses a generator of the first principal power of a prime over p.

mirror_value(F,i) = {
  my(f=abs(F),n=i+1,P=sum(j=0,n,binomial(n,j)*bernfrac(j)*f^j*'x^(n-j)));
  if(F==1 || !isfundamental(F) || kronecker(F,-1)!=(-1)^n,error("mirror character parity"));
  my(v=-2*sum(a=1,(f-1)\2,kronecker(F,a)*subst(P,'x,a))/(f*n));
  return(v)
}

prime_unit(D,p,prec) = {
  my(b=D%2,one=Qfb(1,b,(b^2-D)/4),generator=qfbred(qfbprimeform(D,p)),power=generator,n=1);
  while(power!=one,power=qfbcomp(power,generator);n++);
  my(solutions=qfbsolve(one,p^n,1));
  if(!#solutions,error("principal prime power has no primitive norm representation"));
  my(pair=solutions[1],x=pair[1],y=pair[2]);
  if(gcd(x,y)!=1 || x^2+b*x*y+(b^2-D)/4*y^2!=p^n,error("primitive norm equation"));
  my(L,vlog,work=prec+5,arch_bound=n*(p-1)+2);
  while(1,
    my(roots=polrootspadic('z^2-b*'z+(b^2-D)/4,p,work));
    my(units=select(u->valuation(u,p)==0,apply(root->x+y*root,roots)));
    if(#units!=1,error("p-adic unit place"));
    L=log(units[1]);vlog=valuation(L,p);
    if(padicprec(L,p)-vlog>=prec,break);
    work*=2
  );
  if(vlog>arch_bound,error("archimedean logarithm bound"));
  return([n,L,vlog])
}

mirror_check(D,p,depths,verbose) = {
  my(pd=(-1)^((p-1)/2)*p,F=quaddisc(pd*D),chi=kronecker(D,p));
  if(D>=-4 || D==pd || !isfundamental(D) || !isprime(p) || p==2,error("invalid field"));
  my(K=bnfinit(quadpoly(D),1),h=K.no,reading=[0,0,0],tests=0);
  if(!bnfcertify(K) || h!=qfbclassno(D),error("class group certificate"));
  if(chi==1,
    reading=prime_unit(D,p,60);
    my(v=bnfisprincipal(K,idealprimedec(K,p)[1],0),ord=1);
    for(j=1,#K.cyc,ord=lcm(ord,K.cyc[j]/gcd(v[j],K.cyc[j])));
    if(ord!=reading[1],error("independent prime order")));
  for(t=1,#depths,
    my(k=depths[t],i=(p-1)*p^(k-1)/2,V=mirror_value(F,i),modulus=p^k);
    if(valuation(V-(1-chi)*h,p)<k,error("ordinary interpolation ",[D,p,k,V,h]));
    if(chi==1,
      my(n=reading[1],L=reading[2],vlog=reading[3],slope=-V/i,delta=slope-2*(h/n)*L);
      if(valuation(delta,p)<k+1,error("slope precision ",[D,p,k,n,h,vlog,delta]));
      my(precision=k+1+valuation(n,p)-vlog);
      my(estimate=-n*V/(2*i*L));
      if(valuation(estimate-h,p)<precision,error("split class number recovery"));
      if(verbose,print("D=",D," p=",p," k=",k," order of prime=",n," log valuation=",vlog,
        " recovered h mod p^",precision," = ",if(precision>0,lift(estimate+O(p^precision)),"vacuous"),
        " derivative precision=",valuation(delta,p))),
      if(verbose,print("D=",D," p=",p," k=",k," mirror=",F," h=",h,
        " special value mod p^k=",lift(Mod(V,modulus))))
    );
    tests++
  );
  return(tests)
}

mirror_census(bound) = {
  my(tally=vector(3),pairs=0);
  for(t=5,bound,
    my(D=-t);
    if(!isfundamental(D),next);
    for(j=1,3,
      my(p=[3,5,7][j],pd=(-1)^((p-1)/2)*p);
      if(D==pd,next);
      my(n=mirror_check(D,p,[1,2],0));
      tally[kronecker(D,p)+2]+=n;pairs++
    )
  );
  print("census X=",bound," field-prime pairs=",pairs," exact values by inert/ramified/split=",tally)
}

mirror_reconstruct(D,p,verbose) = {
  my(pd=(-1)^((p-1)/2)*p,F=quaddisc(pd*D),chi=kronecker(D,p));
  if(D>=-4 || D==pd || !isfundamental(D) || !isprime(p) || p==2,error("invalid field"));
  my(m=sqrtint(-D),bound=sum(a=1,m,m\a),t=1);
  while(p^t<=bound,t++);
  my(reading=if(chi==1,prime_unit(D,p,t+8),[1,0,1]),shift=0);
  if(chi==1,shift=1+valuation(reading[1],p)-reading[3]);
  my(N=0,precision=0);
  while(precision+shift<t,N++;precision+=1+valuation(2*N-1,p));
  if(N==0,N=1;precision=1);
  my(exponents=vector(N,j,(p-1)*(2*j-1)/2));
  my(nodes=apply(s->(1+p)^(-s)-1,exponents));
  my(values=apply(s->(1-kronecker(F,p)*p^s)*mirror_value(F,s),exponents));
  my(estimate=0);
  for(j=1,N,
    my(weight=prod(a=1,N,if(a==j,1,-nodes[a]/(nodes[j]-nodes[a]))));
    estimate+=weight*values[j]/if(chi==1,nodes[j],1)
  );
  if(chi==1,
    estimate=estimate*(reading[1]/2)*log(1+p+O(p^(t+9)))/reading[2],
    estimate/=1-chi
  );
  my(h=if(chi==1,lift(estimate+O(p^t)),lift(Mod(estimate,p^t))));
  if(h<1 || h>bound,error("class number outside Minkowski bound"));
  if(verbose,print("Reconstruction D=",D," p=",p," N=",N," largest exponent=",exponents[N],
    " t=",t," modulus=",p^t," independent upper bound=",bound," recovered h=",h));
  return([h,N,exponents[N]])
}

check_reconstruction(bound) = {
  my(pairs=0,tally=vector(3),max_exp=vector(3));
  for(t=5,bound,
    if(!isfundamental(-t),next);
    my(cert=bnfinit(quadpoly(-t),1));
    if(!bnfcertify(cert),error("independent class number certificate"));
    for(j=1,3,
      my(p=[3,5,7][j]);if(-t==(-1)^((p-1)/2)*p,next);
      my(result=mirror_reconstruct(-t,p,0));
      if(result[1]!=cert.no,error("full class number mismatch ",[-t,p,result]));
      pairs++;tally[kronecker(-t,p)+2]++;max_exp[j]=max(max_exp[j],result[3])
    )
  );
  print("Entire class numbers through ",bound," pairs=",pairs," inert/ramified/split=",tally,
    " highest exponents at 3,5,7=",max_exp)
}

default(parisizemax,512000000);
mirror_check(-23,3,[1,2,3,4],1);
mirror_check(-419,3,[1,2,3],1);
mirror_check(-1423,3,[1,2,3],1);
mirror_check(-4027,3,[1,2,3],1);
mirror_check(-87,3,[1,2,3],1);
mirror_check(-39,5,[1,2,3],1);
mirror_check(-19,7,[1,2],1);
mirror_census(2000);
mirror_reconstruct(-23,3,1);
mirror_reconstruct(-419,3,1);
mirror_reconstruct(-4027,3,1);
mirror_reconstruct(-11199,5,1);
check_reconstruction(600);
print("All mirror special-value and first-derivative comparisons passed");
quit
