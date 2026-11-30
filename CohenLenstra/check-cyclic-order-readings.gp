\\ Check the exact cyclic 3-Sylow test using the independent cubic-field list.

cyclic_census(bound) = {
  my(cubics=nflist("S3",[1,bound],1),multiplicity=vector(bound),fields=0);
  for(i=1,#cubics,
    my(D=nfdisc(cubics[i]));if(isfundamental(D),multiplicity[-D]++)
  );
  my(counts=Map(),noncyclic=0,largest=0);
  for(t=3,bound,
    my(D=-t);if(!isfundamental(D),next);
    fields++;
    my(h=qfbclassno(D),n=valuation(h,3),b=multiplicity[t]);
    my(cyc=quadclassunit(D).cyc,factors=select(x->x%3==0,cyc));
    if(h!=vecprod(cyc) || 1+2*b!=3^#factors,error("independent counts disagree at ",D));
    my(passes=if(n==0,b==0,b==1));
    if(passes!=(#factors<=1),error("wrong cyclic 3-Sylow classification at ",D));
    if(passes,
      if(#factors==1 && valuation(factors[1],3)!=n,error("wrong cyclic group order"));
      my(previous=0);mapisdefined(counts,n,&previous);mapput(counts,n,previous+1);
      largest=max(largest,n),
      noncyclic++
    )
  );
  print("fields=",fields," cyclic counts for orders 3^0 through 3^",largest,"=",
    vector(largest+1,i,if(mapisdefined(counts,i-1),mapget(counts,i-1),0)),
    " noncyclic=",noncyclic);
  print("all cubic multiplicities, quadratic class numbers and cyclic group types agreed")
}

default(parisizemax,512000000);
cyclic_census(100000);
quit
