\\ Rational finite-window checks. The character Gram matrix needs no class
\\ groups. Periodic summation avoids scanning a window of length 2*X^2.

tw_gram_entry(a,b,L,s) = {
  my(A=#a,B=#b,P=lcm(A,B),z=[s+L,s,s-L]);
  my(cycles=apply(t->(t-1)\P,z),rem=apply(t->(t-1)%P,z));
  my(part0=vector(3),part1=vector(3),total=0,linear=0);
  for(i=1,P,
    my(v=a[1+(i-1)%A]*b[1+(i-1)%B]);
    total+=v;linear+=i*v;
    for(j=1,3,if(rem[j]==i,part0[j]=total;part1[j]=linear)));
  my(tri=vector(3,j,
    z[j]*(cycles[j]*total+part0[j])
    -cycles[j]*linear-P*total*cycles[j]*(cycles[j]-1)/2
    -P*cycles[j]*part0[j]-part1[j]));
  return((tri[1]-2*tri[2]+tri[3])/L^2)
}

tw_divisor_check(ds,f) = {
  my(N=#ds,X=vecmax(-ds),tests=0,terms=vector(X),factors=vector(X));
  for(t=1,X,if(issquarefree(t),factors[t]=factor(t)[,1]));
  for(u=1,30,if(issquarefree(u),
    for(t=1,X,if(issquarefree(t),
      terms[t]=sum(i=1,N,if(ds[i]%t,0,f[i]*kronecker(ds[i],u)))));
    for(v=1,24,
      my(direct=sum(i=1,N,f[i]*sqrt((-ds[i])/eulerphi(-ds[i]))*kronecker(ds[i],u*v^2)),expanded=0);
      for(t=1,X,if(issquarefree(t) && terms[t],
        my(pr=factors[t]);
        expanded+=terms[t]*prod(j=1,#pr,if(v%pr[j],sqrt(pr[j]/(pr[j]-1))-1,-1))));
      if(abs(direct-expanded)>1.e-27,error("divisor expansion ",[u,v]));
      tests++)));
  print("normalized twist/divisor comparisons ",tests)
}

tw_audit(ds,direct) = {
  my(N=#ds,X=vecmax(-ds),L=X^2,s=2*L,ct=vector(N));
  my(cls=vector(N),polys=nflist("S3",[1,X],1),cubics=vector(N));
  for(i=1,N,
    if(!isfundamental(ds[i]),error("nonfundamental input"));
    ct[i]=vector(-ds[i],j,kronecker(ds[i],j));
    my(K=bnfinit(quadpoly(ds[i]),1));
    if(!bnfcertify(K),error("class-group certification ",ds[i]));
    cls[i]=Vec(K.cyc));
  for(k=1,#polys,
    my(D=nfdisc(polys[k]));
    for(i=1,N,if(ds[i]==D,cubics[i]++)));
  my(G=matrix(N,N),diag=matdiagonal(vector(N,i,eulerphi(-ds[i])/(-ds[i]))),entrychecks=0);
  for(i=1,N,for(j=1,i,
    G[i,j]=tw_gram_entry(ct[i],ct[j],L,s);G[j,i]=G[i,j];
    if(direct,
      my(g=sum(h=1-L,L-1,(L-abs(h))*ct[i][1+(s+h-1)%(-ds[i])]*ct[j][1+(s+h-1)%(-ds[j])])/L^2);
      if(g!=G[i,j],error("period/direct mismatch")));
    entrychecks++));
  my(bound=(22/7)^2/12);
  for(k=1,N,
    my(ii=[1..k],low=G-(1-bound)*diag,high=(1+bound)*diag-G);
    if(matdet(vecextract(low,ii,ii))<=0 || matdet(vecextract(high,ii,ii))<=0,error("spectral bounds ",k)));
  if(matdet(G)==0,error("singular rational Gram matrix"));
  my(inverse=G^-1,recovered=0);
  forprime(p=3,7,for(j=1,3,
    my(T=vector(N,i,prod(k=1,#cls[i],gcd(cls[i][k],p^j)))~);
    if(p==3 && j==1 && T!=2*cubics~+vector(N,i,1)~,error("independent Hasse multiplicity"));
    my(mixed=G*T);
    if(direct,
      my(proj=vector(N)~);
      for(h=1-L,L-1,
        my(chars=vector(N,i,ct[i][1+(s+h-1)%(-ds[i])])~);
        proj+=(L-abs(h))*(T~*chars)*chars);
      if(proj/L^2!=mixed,error("direct aggregate twist")));
    if(inverse*mixed!=T,error("reconstruction"));
    recovered+=N));
  my(f=2*cubics~-vector(N,i,1)~,energy=f~*f,sur=sum(i=1,N,4*cubics[i]*(cubics[i]-1)));
  if(energy!=N+sur,error("second surjection identity"));
  my(freq=vector(N,i,f[i]/sqrt(diag[i,i]))~,window=freq~*G*freq);
  print("fields ",N,", X ",X,", half-width ",L,", independent Gram entries ",entrychecks);
  print("torsion coordinates recovered ",recovered,", N + surjections = ",energy,", window energy ",Strprintf("%.7f",window));
  print("positive lower/upper matrix bounds checked at ",2*N," principal minors");
  tw_divisor_check(ds,f);
  if(direct,
    if(matrank(matrix(N,N,i,j,ct[i][1]*ct[j][1]))!=1,error("short-window control"));
    print("direct interval and singular one-point control passed"))
}

tw_audit(select(d->isfundamental(d),[-48..-3]),1);
tw_audit([-3,-4,-8,-23,-31,-87,-199,-4027],0);

if(4/3+4/3*17/60 != 41/18-2*17/60 || 32/45+13/10*2/9 != 1 || -2/5+13/10*4/13 != 0,error("exponent balance"));

tw_squarefree_window() = {
  my(ds=select(d->isfundamental(d),[-48..-3]),N=#ds,X=47,L=ceil(X^(5/2)),s=2*L);
  my(ch=vector(N,i,vector(-ds[i],n,kronecker(ds[i],n))));
  my(f=vector(N),c=vector(N));
  for(i=1,N,
    my(cyc=quadclassunit(ds[i]).cyc,pr=factor(-ds[i])[,1]);
    f[i]=prod(j=1,#cyc,gcd(cyc[j],3))-2;
    c[i]=sqrt(zeta(2)*prod(k=1,#pr,1+1/pr[k])));
  my(data=vector(2*L-1),raw=0,weighted=0,by_mu=0,retained=0,reading=0);
  for(h=1-L,L-1,
    my(n=s+h,chars=vector(N,i,ch[i][1+(n-1)%(-ds[i])]),w=L-abs(h));
    data[h+L]=w*(f*chars~)^2;
    if(issquarefree(n),
      raw+=data[h+L];retained++;
      weighted+=w*sum(i=1,N,c[i]*f[i]*chars[i])^2));
  for(k=1,sqrtint(3*L-1),
    my(mu=moebius(k));if(!mu,next);
    my(first=ceil((L+1)/k^2),last=(3*L-1)\k^2);
    by_mu+=mu*sum(j=first,last,data[j*k^2-L]));
  if(raw!=by_mu,error("squarefree sieve differs from direct test"));
  for(i=1,N,
    my(q=-ds[i],P=factor(q)[,1],expected=eulerphi(q)/q*prod(j=1,#P,1/(1-1/P[j]^2)));
    if(expected!=prod(j=1,#P,1/(1+1/P[j])),error("squarefree Euler weight"));
    reading++);
  print("squarefree window L ",L,", integers retained ",retained,", exact raw numerator ",raw);
  print("squarefree energy ",Strprintf("%.7f",weighted/L^2),", target finite norm ",f*f~,", verified local weights ",reading)
}

tw_squarefree_window();
