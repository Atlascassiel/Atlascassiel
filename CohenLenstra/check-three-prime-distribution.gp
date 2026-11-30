\\ Compare all classes modulo cubes with cubic Frobenius traces, field by field.

cubic_traces(X,qs,stops,pairs) = {
  my(energies=matrix(X,#stops),cross=matrix(X,#pairs),lines=vector(X));
  my(polys=nflist("S3",[1,X],1));
  for(i=1,#polys,
    my(f=polys[i],D=nfdisc(f));
    if(!isfundamental(D),next);
    my(pd=poldisc(f),nf=0,traces=vector(#qs),total=0,j=1); lines[-D]++;
    for(k=1,#qs,
      my(q=qs[k]);
      if(kronecker(D,q)==1,
        my(inert);
        if(pd%q,inert=polisirreducible(Mod(1,q)*f),
          if(nf==0,nf=nfinit(f));inert=(idealprimedec(nf,q)[1].f==3));
        traces[k]=if(inert,-1,2)
      );
      total+=traces[k];
      if(q==stops[j],energies[-D,j]+=2*total^2;j++)
    );
    for(j=1,#pairs,cross[-D,j]+=2*traces[pairs[j][1]]*traces[pairs[j][2]])
  );
  return([energies,cross,lines])
}

class_labels(K,P) = {
  my(v=bnfisprincipal(K,P,0),cyc=K.cyc,a=0,b=0,place=1);
  for(i=1,#cyc,
    if(cyc[i]%3==0,a+=place*(v[i]%3);b+=place*((-v[i])%3);place*=3)
  );
  return([a+1,b+1])
}

compare_distributions(X,stops) = {
  my(qs=primes([2,stops[#stops]]),pairs=[[1,2],[1,3],[2,4],[3,5]]);
  my(cubic=cubic_traces(X,qs,stops,pairs),N=0,checked=0,degree=0);
  my(total=vector(#stops),tv=vector(#stops),zero=vector(#stops),pairtotal=vector(#pairs));
  for(m=3,X,
    my(D=-m); if(!isfundamental(D),next);
    my(h=qfbclassno(D),T=1,K=0);
    if(h%3==0,
      K=bnfinit(quadpoly(D),1);
      if(!bnfcertify(K) || K.no!=h,error("class group certificate at ",D));
      T=prod(i=1,#K.cyc,gcd(3,K.cyc[i]));checked++
    );
    if(T!=2*cubic[3][m]+1,error("Hasse correspondence at ",D));
    my(hist=vector(T),lab=vector(#qs),s=0,j=1); N++; degree+=T-1;
    for(k=1,#qs,
      my(q=qs[k]);
      if(kronecker(D,q)==1,
        lab[k]=if(T==1,[1,1],class_labels(K,idealprimedec(K,q)[1]));
        hist[lab[k][1]]++;hist[lab[k][2]]++;s++
      );
      if(q!=stops[j],next);
      my(energy=T*sum(b=1,T,hist[b]^2)-4*s^2);
      if(energy!=cubic[1][m,j],error("trace and class histograms disagree at ",[D,q]));
      total[j]+=energy;
      if(s,tv[j]+=1.*sum(b=1,T,abs(T*hist[b]-2*s))/(4*s*T),
        tv[j]+=1.-1/T;zero[j]++);
      j++
    );
    for(k=1,#pairs,
      my(a=lab[pairs[k][1]],b=lab[pairs[k][2]],eq=0);
      if(type(a)=="t_VEC" && type(b)=="t_VEC",
        eq=T*sum(i=1,2,sum(j=1,2,a[i]==b[j]))-4);
      if(eq!=cubic[2][m,k],error("cross trace at ",[D,k]));
      pairtotal[k]+=eq
    )
  );
  print("X=",X," fields=",N," nontrivial 3-characters=",degree," certified 3-divisible fields=",checked);
  for(j=1,#stops,
    my(n=primepi(stops[j]));
    print("Y=",stops[j]," primes=",n," integer energy=",total[j],
          " n times mean energy=",1.*total[j]/(4*n*N),
          " mean TV=",tv[j]/N," no split primes=",zero[j])
  );
  print("prime pairs=",vector(#pairs,i,[qs[pairs[i][1]],qs[pairs[i][2]]])," signed numerators=",pairtotal);
  print("All quadratic and cubic calculations agree")
}

default(nbthreads,2);
default(parisizemax,"768M");
compare_distributions(12000,[13,31,61,97]);
compare_distributions(40000,[13,31,61,97]);
quit
