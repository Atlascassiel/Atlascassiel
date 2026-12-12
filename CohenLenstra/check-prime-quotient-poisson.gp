\\ One class label per rational prime. Keep the full 3-primary coordinates.
\\ A negative label means nonsplit (including ramification).
emit(X,Y) = {
  my(qs=primes([Y+1,2*Y]),N=0,cert=0);
  print("PRIMES|",X,"|",Y,"|",qs);
  for(d=3,X,
    my(D=-d); if(!isfundamental(D),next);
    N++;
    my(h=qfbclassno(D)); if(h%3,next);
    my(K=bnfinit(quadpoly(D),1));
    if(K.no!=h || !bnfcertify(K),error("class group certificate at ",D));
    if(#select(t->t%3==0,Vec(K.cyc))<2 && d>300 && d!=14260,next);
    cert++;
    my(mods=apply(t->3^valuation(t,3),Vec(K.cyc)), labels=List());
    for(i=1,#qs,
      my(q=qs[i],label=-1);
      if(kronecker(D,q)==1,
        my(v=bnfisprincipal(K,idealprimedec(K,q)[1],0), place=1);
        label=0;
        for(j=1,#mods,
          label+=place*(v[j]%mods[j]);place*=mods[j]
        )
      );
      listput(labels,label)
    );
    print("FIELD|",D,"|",h,"|",select(t->t>1,mods),"|",Vec(labels))
  );
  print("END|",N,"|",cert,"|",#qs)
}
default(nbthreads,1);
default(parisizemax,"512M");
emit(40000,2048);
quit
