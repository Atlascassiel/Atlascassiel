\\ Local ramification probabilities under the field, character, and independent counts.
field_ranks(X) = {
  my(tors=vector(X),cubic=vector(X),fs=nflist("S3",[1,X],1));
  foreach(fs,f,my(D=nfdisc(f));if(isfundamental(D),cubic[-D]++));
  for(n=3,X,
    if(!isfundamental(-n),next);
    my(h=qfbclassno(-n),t=1);
    if(h%3==0,my(G=quadclassunit(-n));if(G.no!=h,error("class number ",n));t=prod(i=1,#G.cyc,gcd(3,G.cyc[i])));
    if(2*cubic[n]!=t-1,error("cubic rank ",n));tors[n]=t
  );
  return(tors)
};

joint_counts(hist,k) = {
  my(joint=hist);
  for(i=0,k-1,
    for(mask=0,2^k-1,if(!bittest(mask,i),joint[mask+1]+=joint[mask+2^i+1]))
  );
  return(joint)
};

bonferroni(mask,k,degree,joint) = {
  my(total=0,free=bitxor(2^k-1,mask),sub=free);
  while(1,
    my(j=hammingweight(sub));if(j<=degree,total+=(-1)^j*joint[mask+sub+1]);
    if(!sub,break);sub=bitand(sub-1,free)
  );
  return(total)
};

patterns(X,ps,tors) = {
  my(k=#ps,H=matrix(2^k,3),bins=matrix(12,3),weights=matrix(4,2),zs=[1/2,1,2,3]);
  for(n=3,X,
    my(t=tors[n]);if(!t,next);
    my(mask=0);for(i=1,k,if(n%ps[i]==0,mask+=2^(i-1)));
    H[mask+1,1]++;H[mask+1,2]+=t-1;H[mask+1,3]+=t==1;
    my(j=omega(n));bins[j,1]++;bins[j,2]+=t-1;bins[j,3]+=t==1;
    for(i=1,#zs,my(w=zs[i]^j);weights[i,1]+=w;weights[i,2]+=w*(t==1))
  );
  my(P=H[,1],Q=H[,2],Z=H[,3],p=vecsum(P),q=vecsum(Q),den=prod(i=1,k,ps[i]+1));
  my(model=vector(2^k,m,prod(i=1,k,if(bittest(m-1,i-1),1,ps[i]))));
  if(vecsum(model)!=den,error("independent probability"));
  my(J=joint_counts(P,k),K=joint_counts(Q,k),U=joint_counts(model,k));
  for(mask=0,2^k-1,
    my(u=prod(i=1,k,if(bittest(mask,i-1),ps[i]+1,1)));
    if(U[mask+1]*u!=den,error("independent divisibility ",mask));
    if(2*(P[mask+1]-Z[mask+1])>Q[mask+1],error("exact trivial-group inequality ",mask));
    for(which=1,2,
      my(hist=if(which==1,P,Q),joint=if(which==1,J,K));
      if(bonferroni(mask,k,2,joint)<hist[mask+1] || bonferroni(mask,k,3,joint)>hist[mask+1],
        error("Bonferroni bounds ",mask));
      if(bonferroni(mask,k,k,joint)!=hist[mask+1],error("full inclusion-exclusion ",mask))
    )
  );
  my(tvP=sum(i=1,#P,abs(P[i]/p-model[i]/den))/2,tvQ=sum(i=1,#Q,abs(Q[i]/q-model[i]/den))/2);
  my(tvPQ=sum(i=1,#P,abs(P[i]/p-Q[i]/q))/2);
  if(tvPQ>tvP+tvQ,error("triangle inequality"));
  print("X=",X,", y=",ps[k],": [fields,nonzero characters,trivial fields] ",[p,q,vecsum(Z)]);
  print("TV(field,model), TV(character,model), TV(field,character): ",[tvP,tvQ,tvPQ]*1.);
  if(k==11,
    print("omega rows [fields,nonzero characters,trivial] ",select(j->j[1],Vec(bins~)));
    print("trivial fraction by weights (1/2)^omega, 1, 2^omega, 3^omega: ",
      vector(#zs,i,weights[i,2]/weights[i,1]))
  )
};

run() = {
  my(tors=field_ranks(100000));
  foreach([10000,100000],X,foreach([7,19,31],y,patterns(X,primes([2,y]),tors)));
  print("All ramification-pattern and cubic-class checks passed.")
};
default(nbthreads,2);
default(parisizemax,512000000);
iferr(run(),e,print("FAIL ",e);quit(1));
quit
