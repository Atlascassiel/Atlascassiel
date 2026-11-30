\\ Recover the competing 3-Sylow types from cubic field discriminants
\\ and ordinary quadratic class numbers, independently of quadclassunit.
\\ The two invariants determine every group of order at most 27.

compare_small_types(X,N,counts,expected) = {
  my(automorphisms=[1,2,6,48,18,108,26*24*18]);
  my(names=["1","C3","C9","C3xC3","C27","C9xC3","C3xC3xC3"]);
  my(top=prod(j=1,20,1-3^(-j)),bottom=top*(1-3^-20/2));
  my(lo=vector(7,i,bottom/automorphisms[i]-counts[i]/N));
  my(hi=vector(7,i,top/automorphisms[i]-counts[i]/N));
  my(w=vecsort(lo,,1)[7]);
  if(lo[w]<=3^-4,error("larger orders could compete at ",X));
  for(i=1,7,if(i!=w && hi[i]>=lo[w],error("intervals overlap at ",X)));
  if([N,w,counts[w]]!=expected,error("published census disagrees at ",X));
  print("X=",X," fields=",N," counts=",counts," largest shortfall=",names[w],
    " observed=",counts[w]," lower bound=",lo[w]*1.);
}

cubic_gap_census() = {
  my(cut=[1000,10000,100000,400000,1000000,4000000]);
  my(expected=[[305,3,11],[3043,2,761],[30392,2,7747],[121592,2,31664],
    [303968,2,80115],[1215854,2,323907]]);
  my(nfields=0,counts=vector(7),k=1,block=25000);
  forstep(a=1,cut[#cut],block,
    my(b=min(a+block-1,cut[#cut]),copies=vector(b-a+1));
    my(cubics=nflist("S3",[a,b],1));
    for(i=1,#cubics,
      my(D=nfdisc(cubics[i]));
      if(D>=0 || -D<a || -D>b,error("cubic signature or range"));
      if(isfundamental(D),copies[1-D-a]++)
    );
    for(t=a,b,
      if(isfundamental(-t),
        my(T=1+2*copies[1+t-a],rank=valuation(T,3),v=valuation(qfbclassno(-t),3));
        if(T!=3^rank || rank>v || (rank==0)!=(v==0),error("inconsistent invariants at ",-t));
        nfields++;
        if(v<=3,
          my(i=if(v==0,1,if(v==1,2,if(v==2,2+rank,4+rank))));
          counts[i]++
        )
      );
      if(t==cut[k],compare_small_types(t,nfields,counts,expected[k]);k++)
    )
  );
  print("all independent cubic point-discrepancy checks passed")
}

default(nbthreads,2);
default(threadsizemax,256000000);
default(threadsize,64000000);
default(parisizemax,512000000);
cubic_gap_census();
quit
