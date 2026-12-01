\\ Verify ordinary extension counts by constructing the unramified fields.
\\ Also count cubic fields in short intervals without grouping by discriminant.

ray_counts(D,p) = {
  my(K=bnfinit(quadpoly(D,y),1));
  if(!bnfcertify(K) || K.no!=qfbclassno(D),error("quadratic base ",D));
  my(B=bnrinit(K,1), shape=select(e->e>0,apply(c->valuation(c,p),Vec(K.cyc))));
  print("BASE|",D,"|",p,"|",shape);
  my(checked=0);
  for(j=1,2,
    my(n=p^j); if(n>9,next);
    my(J=subgrouplist(B,[n],1), cyclic=0, elementary=0);
    for(i=1,#J,
      my(H=J[i], cyc=select(c->c>1,Vec(matsnf(H))), P=bnrclassfield(B,H,2));
      if(poldegree(P)!=2*n || abs(nfdisc(P))!=abs(D)^n,error("ramification ",[D,p,n,i]));
      if(cyc==[n],cyclic++,if(j==2 && cyc==[p,p],elementary++,error("unexpected quotient ",cyc)));
      checked++
    );
    print("RAY|",D,"|",p,"|",n,"|",[j],"|",cyclic);
    if(j==2,print("RAY|",D,"|",p,"|",n,"|",[1,1],"|",elementary))
  );
  checked
}

rank_window(center) = {
  my(k=(center+3)\8,lo=max(1,8*k-3),hi=8*k+4);
  my(cubics=nflist("S3",[lo,hi],1),m=0,ranks=List());
  for(i=1,#cubics,
    my(D=nfdisc(cubics[i]));
    if(isfundamental(D),if(-D<lo || -D>hi,error("cubic outside interval"));m++)
  );
  for(d=lo,hi,
    if(isfundamental(-d),
      my(K=bnfinit(quadpoly(-d,y),1));
      if(!bnfcertify(K),error("rank group ",-d));
      listput(ranks,#select(c->c%3==0,Vec(K.cyc)))
    )
  );
  print("WINDOW|",lo,"|",hi,"|",m,"|",Vec(ranks));
}

default(nbthreads,2);
default(parisizemax,"768M");
work() = {
  my(n=0, bases=[-3,-23,-31,-199,-3896,-4027,-3299]);
  for(i=1,#bases,n+=ray_counts(bases[i],3));
  n+=ray_counts(-47,5); n+=ray_counts(-71,7);
  my(centers=[1235,3896,3321607,3640387]);
  for(i=1,#centers,rank_window(centers[i]));
  print("COMPLETE|",#bases+2,"|",n,"|",#centers)
}
work();
quit
