\\ Count the first mixed target in two ways for each fundamental D.
\\ Invariant-factor torsion counts give a formula for marked maps.
\\ Independent subgroup enumeration gives the number of quotient kernels.

mixed_sample(bound) = {
  my(primes=[3,5,7], count=0, moments=matrix(3,4), kernels=matrix(3,3));
  my(first=vector(3), flags=vector(3), aut, quot, inv, pg, parts);
  for(t=1,bound,
    if(!isfundamental(-t),next);
    count++;
    inv=quadclassunit(-t)[2];
    for(i=1,#primes,
      my(p=primes[i], T=prod(j=1,#inv,gcd(inv[j],p)));
      my(U=prod(j=1,#inv,gcd(inv[j],p^2)), pairmaps=(U-T)*(T-p));
      moments[i,1]+=T; moments[i,2]+=U; moments[i,3]+=T^2; moments[i,4]+=T*U;
      pg=select(n->n>1,vector(#inv,j,p^valuation(inv[j],p)));
      aut=p^3*(p-1)^2;
      quot=0;
      if(prod(j=1,#pg,pg[j])%(p^3)==0,
        my(H=subgrouplist(pg,[p^3],1));
        for(j=1,#H,
          parts=select(n->n>1,matsnf(H[j]));
          if(parts==[p^2,p],quot++)
        )
      );
      if(pairmaps!=quot*aut,error("mixed quotient disagreement at ",[-t,p,pg,pairmaps,quot]));
      my(cyclic=(U-T)/eulerphi(p^2), lines=(T-1)/(p-1));
      my(pairs=cyclic*(lines-1));
      if(pairs!=p^2*quot,error("quotient flag count disagreement at ",[-t,p]));
      kernels[i,1]+=cyclic; kernels[i,2]+=quot; kernels[i,3]+=(quot>0); flags[i]+=pairs;
      if(quot && !first[i],
        my(K=bnfinit(quadpoly(-t)));
        if(bnfcertify(K)!=1 || K.cyc!=inv,error("first mixed example uncertified"));
        first[i]=-t; print("first p=",p," D=",-t," invariants=",inv," T=",T," U=",U,
          " cyclic=",cyclic," prime_quotients=",lines," mixed_quotients=",quot," pairs=",pairs)
      )
    )
  );
  print("cutoff=",bound," quadratic_fields=",count);
  for(i=1,#primes,
    my(p=primes[i], targets=[[p],[p^2],[p,p],[p^2,p]]);
    my(constants=vector(#targets,j,#subgrouplist(targets[j],,1)));
    if(constants!=[2,3,p+3,2*p+4],error("subgroup count for model targets disagrees"));
    print("p=",p," sum_T_U_T2_TU=",Vec(moments[i,])," predicted_means=",constants,
      " cyclic_kernels=",kernels[i,1]," mixed_kernels=",kernels[i,2],
      " fields_with_mixed=",kernels[i,3]," independent_pairs=",flags[i])
  )
}

mixed_fields_example() = {
  my(D=-3299,K=bnfinit(quadpoly(D,y)));
  if(bnfcertify(K)!=1 || K.cyc!=[9,3],error("class group at -3299 not certified"));
  my(H=subgrouplist(K.cyc,[9],1), nonics=List(), lifted=List());
  my(cubicList=nflist("S3",abs(D),1), cubics=Set(vector(#cubicList,i,polredabs(cubicList[i]))));
  if(#cubics!=4,error("cubic fields at -3299 disagree"));
  for(i=1,#H,
    if(matsnf(H[i])!=[9,1],next);
    my(P=bnrclassfield(K,H[i],2), v=nfsubfields(nfinit(P),9,1));
    my(types=Set(vector(#v,j,polredabs(v[j]))));
    if(#v!=9 || #types!=1 || nfdisc(P)!=D^9 || nfdisc(types[1])!=D^4,
      error("unexpected dihedral field above -3299"));
    my(c=nfsubfields(types[1],3,1));
    if(#c!=1,error("nonic field does not have one cubic subfield"));
    my(sub=polredabs(c[1]));
    if(!setsearch(cubics,sub),error("cubic subfield missing from independent list"));
    listput(nonics,types[1]); listput(lifted,sub)
  );
  if(#Set(Vec(nonics))!=3 || #Set(Vec(lifted))!=1,error("lift incidence disagrees"));
  print("D=",D," all_four_cubics=",cubics," shared_cubic=",lifted[1]," nonics=",Set(Vec(nonics)))
}

default(parisizemax,256000000);
mixed_sample(100000);
mixed_fields_example();
quit
