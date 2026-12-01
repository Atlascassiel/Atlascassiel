\\ Compare the Frobenius signs of cubic fields with their quadratic resolvents.
\\ Print independent lists for the unmodified class groups and the cubic fields.

emit_patterns(X) = {
  my(cubics=nflist("S3",[1,X],1), qs=primes([X+1,2*X]), N=0);
  for(n=3,X,if(isfundamental(-n),N++));
  my(k=logint(N,2), marks=0, certs=0, fallback=0);
  qs=qs[1..k];
  print("PRIMES|",X,"|",qs);
  for(i=1,#cubics,
    my(f=cubics[i], D=nfdisc(f), pd=poldisc(f), nf=0, word=0);
    if(!isfundamental(D),next);
    for(j=1,k,
      my(q=qs[j], factors);
      if(pd%q,
        factors=matsize(factormod(f,q,1))[1],
        if(nf==0,nf=nfinit(f));
        factors=#idealprimedec(nf,q);fallback++
      );
      if(factors%2,word+=2^(j-1))
    );
    print("CUBIC|",D,"|",word);marks++
  );
  for(n=3,X,
    my(D=-n); if(!isfundamental(D),next);
    my(h=qfbclassno(D),e=[]);
    if(h%3==0,
      my(K=bnfinit(quadpoly(D),1));
      if(!bnfcertify(K) || K.no!=h,error("quadratic class group at ",D));
      e=select(a->a>0,apply(a->valuation(a,3),Vec(K.cyc)));certs++
    );
    print("FIELD|",D,"|",h,"|",e)
  );
  print("COMPLETE|",X,"|",N,"|",marks,"|",certs,"|",fallback)
}

default(nbthreads,2);
default(parisizemax,"768M");
emit_patterns(40000);
quit
