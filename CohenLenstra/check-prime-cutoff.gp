\\ Compare the exact tagged and untagged laws after revealing ramification primes.

sample(X) = {
  my(W=vector(X,i,-1),cubics=nflist("S3",[1,X],1));
  for(n=3,X,if(isfundamental(-n),W[n]=0));
  foreach(cubics,P,my(D=nfdisc(P));if(isfundamental(D),W[-D]+=2));
  for(n=3,X,if(W[n]>=0 && ((qfbclassno(-n)%3==0)!=(W[n]>0)),error("class number at ",n)));
  return(W)
}

cutoffs(X,W) = {
  my(N=sum(n=3,X,W[n]>=0),U=sum(n=3,X,max(0,W[n])),Z=sum(n=3,X,W[n]==0));
  my(previous=0,ys=Set([2,7,19,31,sqrtint(X),sqrtnint(X^2,3),X\4,X\2,X]));
  if(U>=2*N,error("sign criterion"));
  foreach(ys,y,
    my(H=vector(X),J=vector(X),unresolved=0,unresolvedtriv=0,isolated=0);
    for(n=3,X,
      if(W[n]<0,next);
      my(f=factor(n),key=1);
      for(i=1,matsize(f)[1],if(f[i,1]<=y,key*=f[i,1]^f[i,2]));
      H[key]++;J[key]+=W[n];
      if(key!=n || n*y<=X,
        unresolved++;unresolvedtriv+=W[n]==0,
        isolated++
      )
    );
    my(tv=sum(j=1,X,abs(H[j]*U-J[j]*N))/(2*N*U));
    my(singles=sum(j=1,X,H[j]==1),gap=Z/N-tv);
    if(tv<previous || gap<0 || gap>unresolvedtriv/N,error("contraction or loss ",[X,y]));
    if(tv<isolated*min(1,2*N/U-1)/(2*N),error("singleton lower bound ",[X,y]));
    if(y==X && (tv!=Z/N || singles!=N),error("full resolution"));
    if(y==X || y==31 || y==X\4 || y==sqrtint(X),
      print("  y=",y," TV=",tv," ~= ",precision(tv*1.,8),
        " unresolved trivial=",unresolvedtriv," singleton keys=",singles)
    );
    previous=tv
  );
  print("X=",X," [fields, marks, trivial]=", [N,U,Z]," full TV=",Z/N)
}

run() = {
  my(W=sample(100000));
  foreach([10000,100000],X,
    cutoffs(X,W);
    my(N=0,ys=[sqrtnint(X,4),sqrtnint(X,3),sqrtint(X)],bins=matrix(3,2));
    forstep(n=if((X\2)%2,X\2+2,X\2+1),X,2,
      if(W[n]<0,next);N++;
      my(f=factor(n),largest=f[matsize(f)[1],1]);
      for(i=1,3,if(largest<=ys[i],bins[i,1]++;bins[i,2]+=(W[n]==0)))
    );
    print("upper half odd discriminants=",N," cutoffs=",ys,
      " [smooth, smooth and trivial]=",Vec(bins~))
  );
  print("Every exact cutoff and endpoint identity passed.")
}
default(nbthreads,2);
default(parisizemax,512000000);
iferr(run(),E,print("FAIL ",E);quit(1));
quit(0)
