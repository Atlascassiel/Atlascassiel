\\ Read check-prime-norm-conductors.gp before this file.
\\ Compare traces with all quadratic fields D <= X when direct is set.
prime_field_cutoff(Y,X,k,p,direct) = {
  my(qs=primes([Y+1,2*Y]), marked=0, fields=Map(), byq=vector(#qs,i,Map()));
  for(i=1,#qs,
    my(q=qs[i],M=q^k,smaller=trace_field_set(q,k/p));
    for(h=1,sqrtint(4*M),
      if(h%q==0,next);
      my(D=-quaddisc(h^2-4*M));
      if(D>X || mapisdefined(smaller,D),next);
      if(direct && mapisdefined(byq[i],D),error("duplicate trace"));
      if(direct,mapput(byq[i],D,1)); mapput(fields,D,1); marked++
    )
  );
  my(checks=0);
  if(direct,
    for(D=3,X,if(isfundamental(-D),
      my(unit=Qfb(1,D%2,(D+D%2)/4));
      for(i=1,#qs,
        my(q=qs[i],hit=0);
        if(kronecker(-D,q)==1,
          my(P=qfbprimeform(-D,q));
          hit=(qfbpow(P,k)==unit && qfbpow(P,k/p)!=unit)
        );
        if(hit!=mapisdefined(byq[i],D),error("wrong cutoff pair ",[D,q]));
        checks++
      )
    ))
  );
  my(n=#fields, benchmark=3/Pi*(#qs)*sqrt(X));
  print("Y=",Y,", X=",X,", k=",k,", primes=",#qs,", pairs=",marked,", fields=",n,
        ", excess=",marked-n,", observed / ((3/pi)*#primes*sqrt(X))=",n/benchmark,
        ", independent pair tests=",checks)
};

\\ Directly enumerate all trace residues, without using the local root formulas.
\\ For each m, verify period 8m in the prime residue and exact mean 1/m^2.
local_density_periods(limit) = {
  my(checked=0, ks=[3,5,9,27]);
  for(m=1,limit,
    my(mod=4*m^2, period=8*m, full=lcm(mod,period), roots=vector(mod));
    for(h=0,mod-1,roots[(h^2%mod)+1]++);
    for(t=1,#ks,
      my(k=ks[t], counts=vector(period,c,-1), total=0);
      for(a=1,full,if(gcd(a,period)==1,
        my(z=lift(4*Mod(a,mod)^k), s=roots[z+1]+roots[(z+m^2)%mod+1], j=a%period+1);
        if(counts[j]<0,counts[j]=s;total+=s,if(counts[j]!=s,error("period ",[m,k,a])));
        checked++
      ));
      if(total*m^2!=eulerphi(period)*mod,error("wrong average ",[m,k]))
    )
  );
  print("moduli through ",limit,", exponents ",ks,", prime residue cases checked = ",checked)
};
