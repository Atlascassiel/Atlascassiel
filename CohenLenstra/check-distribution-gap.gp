\\ Finite certificates for discrepancies of individual 3-Sylow probabilities.
\\ All weights, tail bounds and comparisons are rational intervals.

gap_eta(k) = prod(i=1,k,1-1/3^i);
gap_torsion(row,j) = 3^sum(i=1,#row,min(row[i],j));
gap_aut(row) = prod(i=1,#row,gap_torsion(row,row[i])-3^(i-1)*gap_torsion(row,row[i]-1));

check_fixed_weights() = {
  for(n=0,14,
    my(total=0,weighted=0);
    forpart(v=n,
      my(row=Vecrev(Vec(v)),w=1/gap_aut(row));
      total+=w;weighted+=3^#row*w
    );
    my(a=1/(3^n*gap_eta(n)),b=if(n,1/(3^(n-1)*gap_eta(n-1)),0));
    if([total,weighted]!=[a,a+b],error("fixed-order Hall identity ",n))
  )
}

finite_gap(X,N,total,counts) = {
  my(delta=2-total/N,upper=gap_eta(20),lower=upper*(1-3^-20/2));
  my(best=-1,runner=-1,witness=[],next_upper=-1,aut,nfield);
  for(n=0,10,forpart(v=n,
    my(row=Vecrev(Vec(v)),a=gap_aut(row),count=0);
    mapisdefined(counts,row,&count);
    my(lo=lower/a-count/N,hi=upper/a-count/N);
    if(lo>best,
      runner=max(runner,next_upper);best=lo;witness=row;aut=a;nfield=count;next_upper=hi,
      runner=max(runner,hi))
  ));
  if(best<=max(runner,3^-11),error("global maximizing type not separated"));
  my(certificate=0,bR=0,bM=0);
  for(R=1,5,for(M=1,10,
    my(s=0,rank_tail=3^(-R*(R+1))/(lower*(1-3^(-2*(R+1)))),order_tail=2*3^(-M));
    for(n=0,M,forpart(v=n,if(#v<=R,s+=3^#v)));
    my(bound=(delta-rank_tail-order_tail)/s);
    if(bound>certificate,certificate=bound;bR=R;bM=M)
  ));
  if(certificate<=0 || certificate>best,error("finite discrepancy bound ",X));
  print("X=",X," fields=",N," sum of 3-torsion=",total," mean deficit=",delta);
  print("  largest point deficit group exponents=",witness," observed count=",nfield," aut=",aut,
    " rigorous interval decimal ≈ ",best*1.," to ",next_upper*1.);
  print("  certified bound from the mean alone ≈ ",certificate*1.," from R=",bR," M=",bM);
}

gap_census(cutoffs) = {
  my(counts=Map(),i=1,N=0,T=0);
  for(t=1,cutoffs[#cutoffs],
    if(isfundamental(-t),
      my(cls=quadclassunit(-t)[2],row=select(j->j>0,apply(n->valuation(n,3),cls)),c=0);
      if(row!=Vecrev(vecsort(row)),error("invariant factors not decreasing"));
      mapisdefined(counts,row,&c);mapput(counts,row,c+1);N++;T+=3^#row
    );
    if(t==cutoffs[i],finite_gap(t,N,T,counts);i++)
  );
  print("all exact distribution-gap checks passed")
}

default(parisizemax,512000000);
check_fixed_weights();
gap_census([1000,10000,100000]);
quit
