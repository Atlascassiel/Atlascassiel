\\ Compare the ranks after inverting split primes with cubic splitting.
\\ All matrix comparisons and positivity checks are over the rationals.

cubic_data(X,qs) = {
  my(counts=vector(X),splitcounts=matrix(X,#qs),gram=matrix(#qs,#qs));
  my(polys=nflist("S3",[1,X],1),fallback=0,traces=vector(#qs));
  for(i=1,#polys,
    my(f=polys[i],D=nfdisc(f)); if(!isfundamental(D),next);
    my(pd=poldisc(f),nf=0,t=vector(#qs)); counts[-D]++;
    for(k=1,#qs,
      my(q=qs[k]); if(kronecker(D,q)!=1,next);
      my(full);
      if(pd%q,full=!polisirreducible(Mod(1,q)*f),
        if(nf==0,nf=nfinit(f));full=(#idealprimedec(nf,q)==3);fallback++);
      splitcounts[-D,k]+=full;t[k]=if(full,2,-1)
    );
    gram+=2*t~*t;traces+=t
  );
  [counts,splitcounts,gram,fallback,traces]
}

orbit_label(K,P) = {
  my(v=bnfisprincipal(K,P,0),place=1,a=0,b=0);
  for(i=1,#K.cyc,
    if(K.cyc[i]%3==0,a+=place*(v[i]%3);b+=place*((-v[i])%3);place*=3)
  );
  min(a,b)
}

check_localized(X,qs) = {
  my(C=cubic_data(X,qs),R=valuation(1+2*vecmax(C[1]),3),N=0,certs=0,marks=0);
  my(rankcount=vector(R+1),uniform=vector(R+1),varsum=vector(R+1));
  my(obs=matrix(#qs,R+1),center=matrix(#qs,R+1),nsplit=vector(#qs));
  my(gram=matrix(#qs,#qs),N3=vecsum(C[1]),signed=vector(#qs));
  for(m=3,X,
    my(D=-m); if(!isfundamental(D),next);
    my(h=qfbclassno(D),K=0,r=0);
    if(h%3==0,
      K=bnfinit(quadpoly(D),1);
      if(!bnfcertify(K) || K.no!=h,error("quadratic certificate at ",D));
      r=sum(i=1,#K.cyc,K.cyc[i]%3==0);certs++
    );
    my(T=3^r,mu=vector(R+1),labels=vector(#qs,k,-1));
    if(T!=1+2*C[1][m],error("cubic fiber size at ",D));
    N++;rankcount[r+1]++;mu[r+1]=1/T;if(r,mu[r]=1-1/T);
    uniform+=mu; for(s=1,R+1,varsum[s]+=mu[s]*(1-mu[s]));
    for(k=1,#qs,
      my(q=qs[k]);if(kronecker(D,q)!=1,next);
      nsplit[k]++;marks++;labels[k]=if(r,orbit_label(K,idealprimedec(K,q)[1]),0);
      my(res=r-(labels[k]!=0));
      if(3^res!=1+2*C[2][m,k],error("localized rank at ",[D,q]));
      signed[k]+=3*3^res-T-2;
      obs[k,res+1]++;for(s=1,R+1,center[k,s]+=(s==res+1)-mu[s])
    );
    if(r,
      for(k=1,#qs,if(labels[k]>=0,
        for(j=k,#qs,if(labels[j]>=0,
          gram[k,j]+=if(labels[k]!=labels[j],-4,if(labels[k]==0,4*T-4,2*T-4))
        ))
      ))
    )
  );
  for(k=1,#qs,for(j=k+1,#qs,gram[j,k]=gram[k,j]));
  if(gram!=C[3],error("the two prime Gram matrices disagree"));
  if(signed!=2*C[5],error("signed torsion comparison"));
  if(qfsign(gram)[2],error("Gram matrix has a negative eigenvalue"));
  for(s=1,R+1,
    my(z=center[,s],certificate=varsum[s]*gram-4*z*z~);
    if(qfsign(certificate)[2],error("negative covariance direction at rank ",s-1))
  );
  my(tv2=0,avg=0,cf=vector(R+1));
  for(s=0,R-1,cf[s+1]=(3^(s+1)-1)*rankcount[s+2]/(2*N3));
  if(vecsum(cf)!=1,error("cubic rank histogram"));
  for(k=1,#qs,
    my(w=obs[k,]/nsplit[k],qbase=uniform/N,dist=vecsum(apply(abs,w-qbase))/2);
    tv2+=dist^2;avg+=vecsum(apply(abs,w-cf))/2;
    if(k<=3,print("q=",qs[k]," split=",nsplit[k]," localized counts=",obs[k,]))
  );
  print("X=",X," quadratic=",N," cubic=",N3," primes=",#qs," split pairs=",marks,
        " certified 3-divisible fields=",certs," prime-index fallbacks=",C[4]);
  print("source counts=",rankcount," uniform-mark probabilities=",uniform/N);
  print("cubic rank probabilities=",cf," gram entries=",#qs^2,
        " positive-semidefinite rank certificates=",R+1);
  print("signed torsion numerators for the first three primes=",signed[1..3]);
  print("sum of squared prime TV distances=",1.*tv2,
        " mean prime-to-cubic TV=",1.*avg/#qs,
        " uniform-to-cubic TV=",1.*vecsum(apply(abs,uniform/N-cf))/2);
  print("PASS: localized ranks, full Gram matrix and all exact positivity checks")
}

check_full_groups(X,qs,ps) = {
  my(fields=0,marks=0,comparisons=0,hits=vector(#ps,k,vector(5)));
  for(m=3,X,
    my(D=-m); if(!isfundamental(D),next);
    my(K=bnfinit(quadpoly(D),1),a=K.cyc);
    if(!bnfcertify(K) || K.no!=qfbclassno(D),error("class group at ",D));
    fields++;
    for(k=1,#qs,
      my(q=qs[k]);if(kronecker(D,q)!=1,next);
      my(v=if(#a,bnfisprincipal(K,idealprimedec(K,q)[1],0),[]~));
      my(res=if(#a,matsnf(matconcat([matdiagonal(a),v])),[]));marks++;
      for(ip=1,#ps,
        my(p=ps[ip],r=sum(i=1,#a,a[i]%p==0));
        my(actual=select(t->t>1,apply(t->gcd(t,p^valuation(t,p)),Vec(res))));
        my(targets=[[],[p],[p^2],[p,p],[p^2,p]]);
        for(t=1,#targets,
          my(B=targets[t],n=if(#B,1+valuation(B[1],p),1),match=(r<=#B+1));
          for(j=1,n,
            my(level=apply(b->gcd(b,p^j),Vec(a)));
            my(o=1); for(i=1,#a,o=lcm(o,level[i]/gcd(v[i],level[i])));
            if(prod(i=1,#a,level[i])/o!=prod(i=1,#B,gcd(B[i],p^j)),match=0)
          );
          if(match!=(actual==B),error("truncated quotient at ",[D,q,p,B,actual]));
          comparisons++;hits[ip][t]+=match
        )
      )
    )
  );
  print("full groups X=",X," certified fields=",fields," split pairs=",marks,
        " exact target comparisons=",comparisons," p=",ps," hits=",hits);
  print("PASS: Smith form and truncated-class tests agree for five target types")
}

default(nbthreads,2);
default(parisizemax,"768M");
check_localized(10000,primes([5,97]));
check_localized(40000,primes([5,97]));
check_full_groups(12000,[5,11,17,31],[3,5,7]);
quit
