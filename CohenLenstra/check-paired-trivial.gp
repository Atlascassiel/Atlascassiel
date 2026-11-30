\\ Count Hasse's cubic companions independently of the quadratic-form class groups.
cubic_counts(X,complex_places=1) = {
  my(counts=Map(),fields=nflist("S3",[1,X],complex_places));
  foreach(fields,f,my(D=nfdisc(f),m=0); if(isfundamental(D),mapisdefined(counts,D,&m);mapput(counts,D,m+1)));
  return(counts)
};

companions(D,table) = {
  my(m=0);mapisdefined(table,D,&m);
  my(h=qfbclassno(D),data=quadclassunit(D));
  if((D<0 && data.no!=h) || valuation(data.no,3)!=valuation(h,3) || 2*m+1!=prod(i=1,#data.cyc,gcd(3,data.cyc[i])),error("Hasse count ",D));
  return(m)
};

paired(q,X,table) = {
  my(N=0,M=0,Mt=0,both=0,bad=0,repeats=0);
  for(t=1,X,
    my(D=-t);if(!isfundamental(D) || gcd(t,q)>1,next);
    if(!isfundamental(q*D),error("twist discriminant ",D));
    my(a=companions(D,table),b=companions(q*D,table));
    N++;M+=a;Mt+=b;both+=(a==0 && b==0);bad+=(a>0 && b>0);repeats+=max(0,a-1)+max(0,b-1)
  );
  if(both-bad!=N-M-Mt+repeats,error("pair identity ",q));
  my(unram=1,ram=1);
  foreach(factor(q)[,1],p,
    my(t=p^(-1/3),U=(1+t)*(1+t^2),R=t^3*(1+t)^2);
    unram*=U/(U+R);ram*=R/(U+R)
  );
  print("q=",q," through ",X,": [pairs,both trivial,both nontrivial,cubic counts,repeats] ",
        [N,both,bad,[M,Mt],repeats],", relative secondary factor ",unram+q^(5/6)*ram)
};

mixed_twists(ts,X,neg,pos) = {
  my(N=0,all_zero=0,totals=vector(#ts),product=abs(prod(i=1,#ts,ts[i])));
  forstep(d=7,X,8,
    if(!issquarefree(d) || gcd(d,product)>1,next);
    my(good=1);N++;
    for(i=1,#ts,
      my(D=coredisc(ts[i]*d),m=if(D<0,companions(D,neg),companions(D,pos)));
      good*=m==0;totals[i]+=m
    );all_zero+=good
  );
  if(all_zero<N-vecsum(totals),error("twist union bound ",ts));
  print("squarefree twists ",ts," through ",X,": [parameters,all trivial,cubic counts] ",[N,all_zero,totals])
};

radicand_means(X,sign,table) = {
  my(values=vector(X),Nfree=0,Nall=0);
  for(n=1,X,
    my(D=coredisc(sign*n),m=if(D==1,0,companions(D,table)));
    values[n]=m;Nall+=m;
    if(issquarefree(n),Nfree+=m*sqrtint(X\n))
  );
  my(from_fields=0,kv=Mat(table));
  for(i=1,matsize(kv)[1],
    my(D=kv[i,1],d=abs(if(D%2,D,D/4)));
    if(d<=X,from_fields+=kv[i,2]*sqrtint(X\d))
  );
  if(Nall!=Nfree || Nall!=from_fields,error("square-summed count ",sign));
  print("radicands ",sign," through ",X,": ",Nall," cubic companions");
  return(values)
};

shifted(signs,hs,X,neg,pos,ranks=vector(#hs,i,1)) = {
  my(good=0,eligible=0,totals=vector(#hs),thresholds=apply(k->(3^k-1)/2,ranks));
  my(real_products=Map(),pair=(#hs==2 && signs==[-1,-1] && ranks==[1,1]));
  for(n=1,X,
    my(ok=1,proper=1);
    for(i=1,#hs,
      my(m=if(signs[i]<0,neg[n+hs[i]],pos[n+hs[i]]));
      totals[i]+=m;ok*=m<thresholds[i];if(signs[i]>0 && issquare(n+hs[i]),proper=0)
    );
    good+=ok*proper;eligible+=proper;
    if(ok && pair,
      my(k=core((n+hs[1])*(n+hs[2])),u=2*n+hs[1]+hs[2],v=2*sqrtint((n+hs[1])*(n+hs[2])/k));
      if(u^2-k*v^2!=(hs[1]-hs[2])^2,error("norm identity ",n));
      if(k>1,mapput(real_products,k,1))
    )
  );
  if(good<eligible-sum(i=1,#hs,totals[i]/thresholds[i]),error("shifted union bound ",[signs,hs,ranks]));
  print("additive shifts ",[signs,hs,ranks]," through ",X,": [eligible,all below rank bounds,cubic counts] ",[eligible,good,totals]);
  if(pair,print("distinct real product fields among these: ",#real_products))
};

three_part(P) = {
  my(A=bnfinit(P,1));
  if(!bnfcertify(A),error("class-group certificate ",P));
  return(select(n->n>1,apply(n->3^valuation(n,3),A.cyc)))
};

composita(q,D) = {
  if(!isfundamental(D) || !isfundamental(q*D) || qfbclassno(D)%3==0 || qfbclassno(q*D)%3==0,
    error("bad center ",[q,D]));
  my(real1=coredisc(-3*D),real2=coredisc(-3*q*D));
  if(#three_part(quadpoly(real1)) || #three_part(quadpoly(real2)),error("real mirror"));
  my(B=polredabs(polcompositum('x^2-q,'x^2+3)[1]),L=polredabs(polcompositum(B,quadpoly(D))[1]));
  if(poldegree(B)!=4 || poldegree(L)!=8,error("degree"));
  my(Bpart=three_part(B),Lpart=three_part(L));
  if(Bpart!=Lpart,error("odd class decomposition ",[q,D]));
  print("degree-eight example ",[q,D,real1,real2,Bpart,Lpart,nfdisc(L)])
};

run() = {
  my(X=10000,qs=[5,13,17,29,37,21,33],table=cubic_counts(X*vecmax(qs)),real_table=cubic_counts(4*(X+12),0));
  foreach(qs,q,paired(q,X,table));
  foreach([[-1,-5],[-1,-2],[-1,3,5,7],[1,2,3,5,7,11]],ts,mixed_twists(ts,800,table,real_table));
  my(negative=radicand_means(X+12,-1,table),positive=radicand_means(X+12,1,real_table));
  shifted([-1,-1],[0,1],X,negative,positive);
  shifted([-1,-1],[0,12],X,negative,positive);
  shifted([-1,1,1,1],[0,1,2,3],X,negative,positive);
  shifted([1,1,1,1,1,1],[0,1,2,3,4,5],X,negative,positive);
  shifted(vector(8,i,-1),vector(8,i,i-1),X,negative,positive,vector(8,i,2));
  for(i=1,2,
    my(q=[5,29][i],D=0);
    for(t=7,150,
      if(t%q && t%3 && isfundamental(-t) && qfbclassno(-t)%3 && qfbclassno(-q*t)%3,D=-t;break)
    );
    if(!D,error("no center"));composita(q,D)
  );
  print("All simultaneous trivial-group checks passed.")
};

default(parisizemax,512000000);
iferr(run(),e,print("FAIL ",e);quit(1));
quit
