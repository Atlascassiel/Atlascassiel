\\ Reconstruct the three order-27 Sylow counts using only quadratic class
\\ numbers and cubic fields with the same fundamental discriminant.

check_fiber(D,want) = {
  my(K=bnfinit(quadpoly(D),1),fs=nflist("S3",[abs(D),abs(D)],1));
  if(!bnfcertify(K) || K.disc!=D || K.no!=qfbclassno(D) ||
     Vec(K.cyc)!=want || #fs!=13,error("rank-three witness at ",D));
  for(i=1,#fs,
    if(nfdisc(fs[i])!=D,error("cubic discriminant"));
    for(j=1,i-1,if(nfisisom(fs[i],fs[j])!=0,error("duplicate cubic")))
  );
  print("D=",D," class group=",want," v3=",valuation(K.no,3),
        " cubics=",#fs," distinct pairs=",binomial(#fs,2))
};

cubic_pair_census(X) = {
  if(X>10^7,error("this reproducible census covers bounds through ten million"));
  my(N=0,all=0,marks=0,pairs=0,byType=[0,0,0],elementary=List());
  forstep(a=1,X,25000,
    my(b=min(X,a+24999),copies=vector(b-a+1));
    foreach(nflist("S3",[a,b],1),f,
      my(D=nfdisc(f));
      if(D>=0 || -D<a || -D>b,error("cubic outside interval"));
      if(isfundamental(D),copies[1-D-a]++)
    );
    for(d=a,b,
      if(!isfundamental(-d),next);
      all++;
      if(valuation(qfbclassno(-d),3)!=3,next);
      my(m=copies[d-a+1],i=if(m==1,1,if(m==4,2,if(m==13,3,0))));
      if(!i,error("impossible order-27 fiber size ",m," at ",-d));
      byType[i]++;N++;marks+=m;pairs+=binomial(m,2);
      if(i==3,listput(elementary,-d))
    );
    if(b==10^5 || b==10^6 || b==5*10^6 || b==X,
      my(z=(2*pairs-4*marks+4*N)/108,y=(marks-N-12*z)/3);
      if([N-y-z,y,z]!=byType,error("integer interpolation at ",b));
      if(b==10^5 && [N,marks,pairs]!=[828,972,288],error("quadratic sample"));
      print("X=",b," quadratic fields=",all," order-27 fields=",N,
            " cubic fields=",marks," cubic pairs=",pairs," recovered=",byType)
    )
  );
  if(X==10^7 && Vec(elementary)!=[-4447704,-4472360,-4818916,-4897363,-5067967,-5769988,-7060148,-8180671,-8721735,-8819519,-8992363,-9379703,-9487991,-9778603],
    error("disagreement with Mayer Table 1: ",elementary));
  print("Elementary discriminants=",Vec(elementary));
  print("PASS cubic pair reconstruction")
};

default(parisizemax,512000000);
iferr(check_fiber(-3321607,[63,3,3]);check_fiber(-4447704,[24,6,6]);cubic_pair_census(10^7),err,print(err);quit(1));
quit
