\\ Unweighted jumps, checked field by field with two independent cubic counts.
fund_cubic_counts(B,sig) = {
  my(out=Map());
  foreach(nflist("S3",[1,B],sig),f,
    my(D=nfdisc(f),v=0);
    if(isfundamental(D),mapisdefined(out,D,&v);mapput(out,D,v+1))
  );
  return(out)
};

check_jump_cells(X) = {
  my(neg=fund_cubic_counts(X,1),pos=fund_cubic_counts(3*X,0),cells=Map());
  my(part=matrix(2,6),all=vector(6),fine=Map(),first=Map());
  for(d=3,X,
    if(!isfundamental(-d),next);
    my(Ds=if(d%3,3*d,d/3),m=0,n=0);
    mapisdefined(neg,-d,&m);mapisdefined(pos,Ds,&n);
    my(A=quadclassunit(-d)[2],B=if(Ds==1,[],quadclassunit(Ds)[2]));
    my(T=prod(i=1,#A,gcd(3,A[i])),U=prod(i=1,#B,gcd(3,B[i])));
    if(1+2*m!=T || 1+2*n!=U,error("cubic count disagrees at ",-d));
    my(j=(T==3*U));
    if(!j && T!=U,error("mirror rank mismatch at ",-d));
    my(vec=[1,j,m,n,if(j,0,n),j && T==3]);
    my(key=[d>X/2,d%3!=0,kronecker(-d,5),kronecker(-d,7)],v=vector(6));
    mapisdefined(cells,key,&v);mapput(cells,key,v+vec);
    my(k=[d>X/2,kronecker(-d,2),kronecker(-d,3),kronecker(-d,5),kronecker(-d,7)]);
    my(f=vector(5),ids=[0,0]);mapisdefined(fine,k,&f);
    mapput(fine,k,f+[T==1,j,m,n,1]);
    mapisdefined(first,k,&ids);
    if(T==1 && ids[1]==0,ids[1]=-d);
    if(j && ids[2]==0,ids[2]=-d);
    mapput(first,k,ids);
    all+=vec;
    for(i=1,6,part[1+(d%3!=0),i]+=vec[i])
  );
  my(L=Vec(cells),positive=0);
  foreach(L,k,
    my(v=mapget(cells,k),lower=v[3]-3*v[4]);
    if(v[2]!=lower+2*v[5] || v[2]<lower,error("unweighted cell identity ",k));
    if(lower>0,positive++)
  );
  print("X=",X," fields=",all[1]," jumps=",all[2]," neg=",all[3]," real mirror=",all[4],
    " lower=",all[3]-3*all[4]," equal-rank mirror cubics=",all[5]," rank-one jumps=",all[6]);
  for(i=1,2,print("  3 divides D=",i==1," fields=",part[i,1]," jumps=",part[i,2],
    " lower=",part[i,3]-3*part[i,4]));
  print("PASS ",#L," exact cells; ",positive," positive finite lower bounds");
  my(pairs=[0,0],forced=[0,0],both=0,witness=0);
  foreach(Vec(fine),k,
    my(f=mapget(fine,k),ids=mapget(first,k),nPairs=min(f[1],f[2]));
    my(lower=min(f[5]-f[3],f[3]-3*f[4]));
    if(nPairs<lower,error("local lower bound exceeds available pairs ",k));
    pairs[1+k[1]]+=nPairs;forced[1+k[1]]+=max(0,lower);
    if(nPairs,
      both++;
      if(!ids[1] || !ids[2] || ids[1]==ids[2],error("missing opposite pair ",k));
      if(k==[1,1,1,1,1],witness=ids)
    )
  );
  print("local primes=[2,3,5,7] cells=",#fine," cells containing opposite pairs=",both,
    " disjoint pairs by half=",pairs," certified by cubic lower bounds=",forced,
    " upper-half all-split witness=",witness)
};

default(parisizemax,512000000);
iferr(check_jump_cells(100000),err,print(err);quit(1));
quit
