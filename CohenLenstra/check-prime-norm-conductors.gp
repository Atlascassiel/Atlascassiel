\\ Count each pair (rational prime q, quadratic field K) once. The prime
\\ ideals over q are conjugate and have the same order in the class group.
trace_total(q,k) = {
  my(H=sqrtint(4*q^k));
  return(H-H\q)
};

trace_field_set(q,k) = {
  my(M=q^k,fields=Map());
  for(h=1,sqrtint(4*M),if(h%q,mapput(fields,-quaddisc(h^2-4*M),1)));
  return(fields)
};

prime_norm_range(lo,hi,k,p,verify_ideals,{count_distinct=0},{local_primes=[]}) = {
  if(!isprime(p) || k<3 || k%2==0 || p^valuation(k,p)!=k,error("expected an odd prime power"));
  my(count=0, indices=vector(8), upper=0, qcount=0, tests=0, discriminant_sum=0.);
  my(discs=List(),maximal=List());
  my(local_types=matrix(#local_primes,3),unit_index=matrix(#local_primes,3));
  forprime(q=lo,hi,
    my(M=q^k,small=trace_field_set(q,k/p),seen=Map(),hits=0);
    for(h=1,sqrtint(4*M),
      if(h%q==0,next);
      my(delta=4*M-h^2,D=-quaddisc(-delta));
      if(mapisdefined(small,D),next);
      my(v=sqrtint(delta/D));
      if(D*v^2!=delta || gcd(q,v)!=1,error("invalid conductor"));
      if(verify_ideals,
        if(mapisdefined(seen,D),error("one field appeared at two traces"));
        mapput(seen,D,1);
        if(kronecker(-D,q)!=1,error("mark is not split"));
        my(Q=qfbprimeform(-D,q), I=Qfb(1,D%2,(D+D%2)/4));
        if(qfbpow(Q,k)!=I || qfbpow(Q,k/p)==I,error("incorrect order"));
        tests++
      );
      hits++; if(v<=#indices,indices[v]++); if(D>2*M,upper++);
      if(count_distinct,listput(discs,D);if(v==1,listput(maximal,D)));
      for(j=1,#local_primes,
        my(l=local_primes[j], col=2+kronecker(-D,l));
        local_types[j,col]++; if(v%l,unit_index[j,col]++)
      );
      discriminant_sum+=D/(4.*M)
    );
    if(hits!=trace_total(q,k)-trace_total(q,k/p),error("floor count ",[q,k,hits]));
    qcount++; count+=hits
  );
  print("q in [",lo,",",hi,"], k=",k,", primes=",qcount,", distinct marked pairs=",count,
        ", f=1,...,8: ",indices,", D>2*q^k: ",upper,
        ", mean D/(4*q^k): ",precision(discriminant_sum/count,8),", ideal orders verified=",tests);
  if(count_distinct,
    my(n=#Set(Vec(discs)),n1=#Set(Vec(maximal)));
    print("distinct fields across q = ",n,", excess marks = ",count-n,
          ", distinct fields at f=1 = ",n1,", excess f=1 marks = ",indices[1]-n1)
  );
  for(j=1,#local_primes,
    print("ell=",local_primes[j],", inert/ramified/split all = ",Vec(local_types[j,]),
          ", ell not dividing conductor = ",Vec(unit_index[j,]))
  )
};
