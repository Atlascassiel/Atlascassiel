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
  my(part=matrix(2,6),all=vector(6));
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
  print("PASS ",#L," exact cells; ",positive," positive finite lower bounds")
};

default(parisizemax,512000000);
iferr(check_jump_cells(100000),err,print(err);quit(1));
quit
