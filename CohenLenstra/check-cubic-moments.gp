\\ Run with PARI/GP: gp -qf check-cubic-moments.gp
\\ Hasse's relation is T=2*b+1, where b counts cubic fields at a negative
\\ fundamental discriminant and T is the size of the quadratic 3-torsion.
\\ Enumerate the cubic fields in blocks to bound the memory requirement.

cubic_moments(bound, step) = {
  my(fields=0, trivial=0, total_cubics=0, repeats=0, pairs=0);
  my(m1=0, m2=0, m3=0, rank3=0);
  print("cutoff fields trivial cubics repeats unordered_pairs sum_F1 sum_F2 sum_F3 rank>=3");
  forstep(lo=1, bound, step,
    my(hi=min(lo+step-1, bound), count=vector(hi-lo+1));
    my(cubics=nflist("S3", [lo,hi], 1));
    for(i=1, #cubics,
      my(D=nfdisc(cubics[i]));
      if(D >= 0 || -D < lo || -D > hi, error("unexpected cubic discriminant"));
      if(isfundamental(D), count[1-D-lo]++)
    );
    for(t=lo, hi,
      if(!isfundamental(-t), next);
      my(b=count[1+t-lo], T=2*b+1);
      if(T != 3^valuation(T,3), error("Hasse multiplicity fails at ", -t));
      fields++;
      trivial += (b == 0);
      total_cubics += b;
      repeats += max(0,b-1);
      pairs += binomial(b,2);
      m1 += T-1;
      m2 += (T-1)*(T-3);
      m3 += (T-1)*(T-3)*(T-9);
      if(T >= 27,
        rank3++;
        my(K=bnfinit(quadpoly(-t)));
        if(K.disc != -t || bnfcertify(K) != 1 ||
           prod(j=1, #K.cyc, gcd(3,K.cyc[j])) != T,
          error("quadratic class group cross-check fails at ", -t));
        print("certified D=", -t, " invariant_factors=", K.cyc, " T=", T, " cubics=", b)
      )
    );
    if(total_cubics != fields-trivial+repeats || m1 != 2*total_cubics || m2 != 8*pairs,
      error("cubic count identities fail"));
    if(hi == 100000 && [fields,trivial,total_cubics,repeats,m2] !=
       [30392,18892,12142,642,10272], error("quadratic-form enumeration disagrees"));
    my(s1=fields-m1/2, s2=s1+m2/16, s3=s2-m3/416);
    if(s1 > trivial || s3 > trivial || trivial > s2, error("finite sieve bound fails"));
    if(hi == 100000 || hi%1000000 == 0 || hi == bound,
      print(hi," ",fields," ",trivial," ",total_cubics," ",repeats," ",pairs,
        " ",m1," ",m2," ",m3," ",rank3));
    if(hi == bound, print("degree_two_overshoot=",s2-trivial," degree_three_deficit=",trivial-s3))
  )
}

cubic_quotient_example() = {
  my(D=-4027, K=bnfinit(quadpoly(D,'y),1));
  if(bnfcertify(K) != 1 || K.cyc != [3,3], error("base class group disagrees"));
  my(P=bnrclassfield(K,,2), L=nfinit(P), cubics=nfsubfields(L,3,1));
  my(types=Set(vector(#cubics,i,polredabs(cubics[i]))));
  my(list=nflist("S3",abs(D),1), expected=Set(vector(#list,i,polredabs(list[i]))));
  if(poldegree(P) != 18 || L.disc != D^9 || #cubics != 12 ||
     #types != 4 || types != expected, error("unramified extension or cubic fields disagree"));
  for(i=1, #types, if(nfdisc(types[i]) != D, error("wrong cubic discriminant")));
  print("D=",D," Hilbert_class_field_degree=",poldegree(P),
    " cubic_subfields=",#cubics," cubic_isomorphism_types=",#types);
  print("defining_polynomials=",types)
}

default(nbthreads, 2);
default(threadsizemax, 256000000);
default(threadsize, 64000000);
default(parisizemax, 512000000);
cubic_moments(4000000,100000);
cubic_quotient_example();
quit
