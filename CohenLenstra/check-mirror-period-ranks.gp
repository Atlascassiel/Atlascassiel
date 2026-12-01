\\ Independent cubic-field counts, real order ranks, and the two local tests.
rank3(cyc) = #select(e->e%3==0,Vec(cyc));

cubic_counts(limit) = {
  my(counts=Map());
  foreach(nflist("S3",[1,limit],1),F,my(D=nfdisc(F),n=0);
    if(isfundamental(D),mapisdefined(counts,D,&n);mapput(counts,D,n+1)));
  counts
};

omega_digit(K,u) = {
  my(v=lift(nfbasistoalg(K,u)),c=polcoef(v,1));
  if(denominator(c)!=1,error("non-integral coordinate ",c));
  c%3
};

unit_and_class(K,j) = {
  my(e=K.cyc[j],I=K.gen[j],u=omega_digit(K,K.fu[1]));
  if(u,return([u,-1]));
  if(idealnorm(K,I)%3==0,I=idealmul(K,I,idealcoprime(K,I,3)));
  if(idealnorm(K,I)%3==0,error("ideal is not prime to 3"));
  my(P=idealpow(K,I,e),principal=bnfisprincipal(K,P,3));
  if(principal[1]!=0 || idealhnf(K,principal[2])!=P,error("principal power check"));
  [0,omega_digit(K,principal[2])]
};

check_mirrors(small,limit) = {
  my(counts=cubic_counts(limit),all=0,slice=vector(3),ambig=vector(3),ex=Map(),seen=Map(),pair=[]);
  my(bins=matrix(2,6),weighted=vector(6));
  for(n=5,limit,my(D=-n);
    if(!isfundamental(D),next);
    my(bucket=1+sqrtint(27*n)%6,multiplicity=0);mapisdefined(counts,D,&multiplicity);
    bins[1,bucket]++;bins[2,bucket]+=1+2*multiplicity);
  foreach(Vec(counts),D,weighted[1+sqrtint(-27*D)%6]+=mapget(counts,D));
  if(bins[2,]!=bins[1,]+2*weighted,error("cubic phase histogram"));
  print("sqrt(27|D|) integer part modulo 6, fields and three-torsion weights ",bins);
  for(n=5,limit,my(D=-n);
    if(!isfundamental(D),next);
    my(split3=kronecker(D,3)==1);
    if(n>small && !split3,next);
    my(h=qfbclassno(D),selected=split3 && valuation(h,3)==2);
    if(n>small && !selected,next);
    my(cubics=0);mapisdefined(counts,D,&cubics);
    my(T=1+2*cubics,r=valuation(T,3),order=quadclassunit(-27*D));
    if(3^r!=T || rank3(order[2])!=r,error("real order rank / independent cubics ",D));
    if(n<=small,all++);
    if(!selected,next);
    my(d=-3*D,K=bnfinit(quadpoly(d),1),m=rank3(K.cyc));
    if(!bnfcertify(K),error("real-field certificate ",d));
    slice[m+1]++;
    if(m==0,if(r!=1,error("zero mirror rank ",D));next);
    if(m==2,if(r!=2,error("rank-two mirror ",D));next);
    if(m!=1,error("unexpected mirror rank ",D));
    my(j=select(i->K.cyc[i]%3==0,[1..#K.cyc])[1],digits=unit_and_class(K,j));
    my(category=if(digits[1],1,if(digits[2],2,3)));
    if(r!=1+(category==3),error("local tests fail ",[D,digits,r]));
    ambig[category]++;
    my(row=[D,h,K.no,Vec(K.cyc),digits,Vec(order[2]),cubics]);
    if(!mapisdefined(ex,category),mapput(ex,category,row));
    if(category>1,
      my(key=[h,Vec(K.cyc)],prev);
      if(!#pair && mapisdefined(seen,key,&prev) && prev[7]!=cubics,pair=[prev,row]);
      if(!mapisdefined(seen,key),mapput(seen,key,row)));
    if(D==-1967 || D==-3896,print("earlier split pair ",row)));
  print("All small discriminants checked using independent cubics ",all);
  print("Split order-nine counts by real mirror rank ",slice);
  print("Rank-one mirror counts by unit obstruction, class obstruction, both scalar ",ambig);
  print("Examples by local test ",Mat(ex));
  print("Same imaginary h and real class group and scalar unit, opposite base groups ",pair);
  if(limit==200000 && (slice!=[1438,693,5] || ambig[1]+ambig[2]!=589 || ambig[3]!=104 || !#pair),error("ambiguous census"));
  print("PASS mirror order ranks, certified real quadratic fields and local tests")
};

iferr(check_mirrors(12000,200000),err,print("FAIL ",err);quit(1));
