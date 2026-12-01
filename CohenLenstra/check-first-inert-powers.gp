\\ Compare one principal-power test per cubic record with same-discriminant pair counts.
\\ All local tests use prime ideals of the maximal cubic order, including at index primes.

class_counts(X) = {
  my(h=vector(X));
  for(a=1,sqrtint(X\3),for(b=1-a,a,
    forstep(d=4*a*(a+(b<0))-b^2,X,4*a,h[d]++)
  ));
  return(h)
};

run(X) = {
  my(h=class_counts(X),seen=vector(X),positive=vector(X),first2=vector(X));
  my(z=vector(5),maxq=sqrtint(X\3),all=matrix(maxq,2));
  forstep(lo=1,X,50000,
    my(fs=nflist("S3",[lo,min(X,lo+49999)],1));
    for(j=1,#fs,
      my(K=nfinit(fs[j]),D=K.disc,d=-D);
      if(!isfundamental(D) || valuation(h[d],3)!=2,next);
      my(q0=0);forprime(q=2,sqrtint(d\3),
        if(idealprimedec(K,q)[1].f==3,q0=q;break)
      );
      if(!q0 || kronecker(D,q0)!=1,error("invalid inert prime",D,q0));
      my(form=qfbprimeform(D,q0),yes=(qfbpow(form,h[d]/3)==qfbpow(form,0)));
      seen[d]++;positive[d]+=yes;first2[d]+=(q0==2);all[q0,1+yes]++
    )
  );
  for(d=3,X,if(isfundamental(-d) && valuation(h[d],3)==2,
    if(seen[d]!=1 && seen[d]!=4,error("wrong cubic fiber",-d,seen[d]));
    if(positive[d]!=if(seen[d]==4,4,0),error("principal-power disagreement",-d));
    z[1]++;z[2]+=seen[d];z[3]+=positive[d];z[4]+=seen[d]-positive[d];
    z[5]+=binomial(first2[d],2)
  ));
  if(z!=[5645,6695,1400,5295,303] || Vec(all[2,])!=[1255,303],error("window totals",z,all[2,]));
  my(fs=[x^3+x^2+12*x+1,x^3+2*x^2+3*x+17,x^3+6*x^2+x+7]);
  if(vector(3,j,poldisc(fs[j]))!=[-6583,-6583,-6583] || !isfundamental(-6583),error("written polynomials"));
  if(h[6583]!=36 || 99^2+6583!=4*2^12,error("norm test"));
  foreach([2,7,17],q,print("prime and numbers of roots of the three cubics ",[q,vector(3,j,#polrootsmod(fs[j],q))]));
  print("slice fields, cubic records, principal, nonprincipal, equal-first pairs at 2 ",z);
  print("nonprincipal and principal first-prime records at 2 ",all[2,]);
  print("PASS one power at each cubic first prime recovers every group on this window")
};
iferr(run(200000),err,print("FAILED ",err);quit(1));
quit(0);
