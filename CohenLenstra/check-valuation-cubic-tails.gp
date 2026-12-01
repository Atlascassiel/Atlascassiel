\\ Count quadratic fields and marked cubic fields by class-number valuation.
\\ At the smaller cutoff, check both invariants against quadratic class groups.

entry(tab,k) = { my(n=0); mapisdefined(tab,k,&n); n };

report_tails(X,N,M,counts,marks,largest) = {
  my(B=N-M,K=0,ordinary=0,marked=0,best=0,first=-1);
  if(B<=0,error("nonpositive measured deficit at ",X));
  while((2^K-1)*B<2*N,K++);
  print("X=",X," fields=",N," cubic fields=",M/2," deficit=",B,
    " certificate cutoff K=",K);
  for(k=0,max(largest+2,K),
    my(n=entry(counts,k),q=entry(marks,k+1));
    my(t=N-ordinary,nextTail=t-n,H=ordinary-marked);
    if(2*nextTail>t-B+H,error("tail recurrence failed at ",k));
    if(k<K,best=max(best,H);if(first<0 && 2*H>=B,first=k));
    if(k<=3,print("  k=",k," ordinary=",n," next marks=",q,
      " difference=",n-q," cumulative difference=",H," tail after k=",nextTail));
    ordinary+=n;marked+=q
  );
  if(ordinary!=N || marked!=M || first<0 || (2^K-1)*(B-best)>N,
    error("finite certificate failed"));
  print("  first prefix with at least half the total deficit=",first,
    " maximum before K=",best)
};

valuation_cubics(X,verifyThrough) = {
  my(N=0,M=0,counts=Map(),marks=Map(),largest=0,verified=0);
  forstep(a=1,X,25000,
    my(b=min(X,a+24999),copies=vector(b-a+1));
    foreach(nflist("S3",[a,b],1),f,
      my(D=nfdisc(f));
      if(D>=0 || -D<a || -D>b,error("cubic outside enumeration"));
      if(isfundamental(D),copies[1-D-a]++)
    );
    for(d=a,b,
      if(!isfundamental(-d),next);
      my(h=qfbclassno(-d),v=valuation(h,3),w=2*copies[1+d-a]);
      my(T=1+w,r=valuation(T,3));
      if(T!=3^r || r>v || (v==0)!=(r==0),error("inconsistent at ",-d));
      if(d<=verifyThrough,
        my(A=quadclassunit(-d)[2]);
        if(prod(i=1,#A,A[i])!=h || prod(i=1,#A,gcd(3,A[i]))!=T,
          error("quadratic class group disagrees at ",-d));
        verified++
      );
      mapput(counts,v,entry(counts,v)+1);
      mapput(marks,v,entry(marks,v)+w);
      largest=max(largest,v);N++;M+=w
    );
    if(b==verifyThrough || b==X,report_tails(b,N,M,counts,marks,largest))
  );
  print("PASS independent quadratic groups=",verified," total checked fields=",N)
};

default(parisizemax,512000000);
iferr(valuation_cubics(1000000,100000),err,print(err);quit(1));
quit
