\\ Classes modulo 9A suffice to distinguish 1, C3 and groups of order at least 9.
\\ Emit one row for each negative fundamental discriminant.
prime_rows(X,Y) = {
  my(qs=primes([Y+1,2*Y]),N=0,certs=0);
  for(m=3,X,
    my(D=-m);if(!isfundamental(D),next);
    my(h=qfbclassno(D),K=0,cyc=[],mods=[],labels=List());
    if(h%3==0,
      K=bnfinit(quadpoly(D),1);
      if(!bnfcertify(K) || K.no!=h,error("class group certification at ",D));
      cyc=K.cyc;mods=select(t->t>1,apply(t->gcd(t,9),Vec(cyc)));certs++
    );
    for(i=1,#qs,
      my(q=qs[i]);if(kronecker(D,q)!=1,next);
      my(place=1,label=0);
      if(#mods,
        my(v=bnfisprincipal(K,idealprimedec(K,q)[1],0));
        for(j=1,#cyc,
          my(modulus=gcd(cyc[j],9));
          label+=place*(v[j]%modulus);place*=modulus
        )
      );
      listput(labels,label)
    );
    print("FIELD|",D,"|",mods,"|",Vec(labels));N++
  );
  print("COMPLETE|",X,"|",Y,"|",N,"|",certs,"|",#qs)
}

default(nbthreads,2);
default(parisizemax,"768M");
prime_rows(10000,100);
quit
