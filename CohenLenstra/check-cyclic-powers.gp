\\ Check the sizes of p^j-torsion and the counts of cyclic quotients in
\\ every imaginary quadratic class group in the range. Compare reduced
\\ forms against the invariant factors returned by quadclassunit.

cyclic_power_sample(bound,levels) = {
  my(primes=[3,5,7], count=0, fund=vector(bound,t,isfundamental(-t)));
  my(observed=vector(bound,t,if(fund[t],matrix(#primes,levels))));
  for(a=1,sqrtint(bound\3), for(b=1-a,a,
    for(c=a+(b<0),(bound+b^2)\(4*a),
      my(t=4*a*c-b^2);
      if(!fund[t],next);
      my(zero=Qfb(1,t%4!=0,(t+(t%4!=0))\4), form=Qfb(a,b,c));
      for(i=1,#primes,
        my(power=form);
        for(j=1,levels,
          power=qfbpow(power,primes[i]);
          if(power==zero, for(k=j,levels, observed[t][i,k]++); break)
        )
      )
    )
  ));
  my(torsion=matrix(#primes,levels), onto=matrix(#primes,levels));
  my(cyclic=matrix(#primes,levels), occupied=matrix(#primes,levels));
  for(t=1,bound,
    if(!fund[t],next);
    count++;
    my(inv=quadclassunit(-t)[2]);
    for(i=1,#primes,
      my(p=primes[i],previous=1);
      for(j=1,levels,
        my(T=prod(k=1,#inv,gcd(p^j,inv[k])), maps=T-previous);
        if(T!=observed[t][i,j] || maps%eulerphi(p^j)!=0,
          error("cyclic quotient count disagrees at ",[-t,p,j]));
        torsion[i,j]+=T; onto[i,j]+=maps;
        cyclic[i,j]+=maps/eulerphi(p^j); occupied[i,j]+=(maps>0);
        previous=T
      )
    )
  );
  print("cutoff=",bound," fields=",count," levels=",levels);
  for(i=1,#primes,
    if(vector(levels,j,torsion[i,j])!=vector(levels,j,count+sum(k=1,j,onto[i,k])),
      error("telescoping check failed"));
    print("p=",primes[i]," torsion=",Vec(torsion[i,])," onto=",Vec(onto[i,]),
      " cyclic_extensions=",Vec(cyclic[i,])," fields_with_quotient=",Vec(occupied[i,]))
  )
}

nonic_example(D) = {
  my(K=bnfinit(quadpoly(D,y)));
  if(bnfcertify(K)!=1 || K.no!=9,error("uncertified quadratic class group"));
  my(P=bnrclassfield(K,,2), nine=nfsubfields(nfinit(P),9,1));
  my(types=Set(vector(#nine,j,polredabs(nine[j]))));
  if(#types!=1 || #nine!=9,error("unexpected nonic decomposition"));
  my(B=types[1], cubics=nfsubfields(B,3,1));
  my(ct=Set(vector(#cubics,j,polredabs(cubics[j]))));
  if(nfdisc(B)!=D^4 || nfdisc(P)!=D^9 || #ct!=if(K.cyc==[9],1,4),
    error("nonic discriminant or cubic subfield count disagrees"));
  print("D=",D," invariants=",K.cyc," nonic_disc=",nfdisc(B)," nonic=",B," cubic_types=",#ct)
}

default(parisizemax,256000000);
cyclic_power_sample(10000,4);
nonic_example(-199);
nonic_example(-4027);
quit
