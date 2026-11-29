\\ Compare class groups and cubic fields at both root numbers, using the original negative cutoff.

twist_cubic_counts(X,complexPlaces) = {
  my(M=Map(),n);
  foreach(nflist("S3",[1,X],complexPlaces),f,
    my(D=nfdisc(f));
    if(!isfundamental(D),next);
    n=0;mapisdefined(M,D,&n);mapput(M,D,n+1)
  );
  return(M)
}

census_twists(X) = {
  my(negative=twist_cubic_counts(X,1),positive=twist_cubic_counts(3*X,0));
  my(N=[0,0],M=[0,0],P=[0,0],rootSum=[0,0],squareSum=[0,0],pairSum=[0,0],zero=[0,0]);
  for(j=1,X,
    my(D=-j);
    if(!isfundamental(D) || D==-3,next);
    my(F=if(D%3,-3*D,-D/3),Q=if(D%3,D,F),d=if(Q%4,Q,Q/4));
    my(c=if(abs(d)%3==1,1,2));
    if((c==1)!=(D%3==2 || D%9==6),error("wrong sign class"));
    my(m=0,n=0);
    mapisdefined(negative,D,&m);mapisdefined(positive,F,&n);
    my(A=quadclassunit(D)[2],B=quadclassunit(F)[2]);
    my(T=prod(i=1,#A,gcd(A[i],3)),U=prod(i=1,#B,gcd(B[i],3)));
    if(T!=1+2*m || U!=1+2*n,error("cubic counts disagree with quadratic groups"));
    my(h=if(c==1,T,U),k=if(c==1,m,n));
    N[c]++;M[c]+=m;P[c]+=n;rootSum[c]+=h;squareSum[c]+=h^2;
    pairSum[c]+=binomial(k,2);zero[c]+=(h==1);
    if(j<=1000 && ellrootno(ellinit([0,16*d^3]))!=if(c==1,1,-1),error("wrong elliptic root number"))
  );
  for(c=1,2,
    my(K=if(c==1,M[c],P[c]));
    if(rootSum[c]!=N[c]+2*K || squareSum[c]!=N[c]+8*K+8*pairSum[c],error("moment sum mismatch"));
    print("bound=",X," root=",if(c==1,1,-1)," fields=",N[c]," neg cubics=",M[c],
      " mirror cubics=",P[c]," sum H=",rootSum[c]," sum H^2=",squareSum[c],
      " pairs=",pairSum[c]," H=1 fields=",zero[c])
  );
  print("all twist census checks passed")
}

default(parisizemax,512000000);
census_twists(100000);
quit
