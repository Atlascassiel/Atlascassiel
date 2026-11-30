\\ Identify nonic fields built as unramified cyclic extensions of complex cubics.
\\ PARI/GP with the optional galdata package for polgalois in degree nine.

check_nonic_fiber(D,cubics,details) = {
  my(total=0,splittypes=Map(),shown=0);
  for(i=1,#cubics,
    my(f=subst(cubics[i],x,y),C=bnfinit(f,1));
    if(C.disc!=D || !bnfcertify(C),error("uncertified cubic base"));
    my(B=bnrinit(C,1),J=subgrouplist(B,[3]),u=prod(k=1,#C.cyc,gcd(3,C.cyc[k])));
    if(2*#J!=u-1,error("wrong number of class fields"));
    for(j=1,#J,
      my(P=bnrclassfield(B,J[j],2),E=nfinit(P),group=polgalois(P),sub=nfsubfields(E,3,1));
      if(E.disc!=D^3 || E.sign!=[3,3] || #nfgaloisconj(E)!=3,
        error("wrong discriminant, signature, or automorphism count"));
      if(group[1]!=54 || group[3]!=12,error("not 9T12"));
      if(#sub!=1 || !nfisisom(sub[1],subst(f,y,x)),error("cubic subfield mismatch"));
      total++;
      if(details,
        \\ A disagreement certifies that two normal closures are different.
        \\ An agreement alone does not certify that the closures are the same.
        my(mask=0,idx=0,disc=poldisc(P));
        forprime(q=2,5000,
          if(D%q,
            my(s=if(disc%q,polrootsmod(P,q),[]));
            my(split=if(disc%q,#s==9,#idealprimedec(E,q)==9));
            if(split,mask=bitor(mask,1<<idx)));
          idx++);
        mapput(splittypes,mask,if(mapisdefined(splittypes,mask),mapget(splittypes,mask),0)+1);
        if(!shown,print("D=",D," cubic=",f," reduced nonic=",polredabs(P),
          " nonic discriminant=",E.disc," Galois group=",group);shown=1)
      )
    )
  );
  my(T=2*#cubics+1);
  if(12*total!=(T-1)*(T-3),error("second elementary moment disagrees"));
  if(details,print("D=",D," cubic fields=",#cubics," nonics=",total,
    " distinct splitting fingerprints=",#Vec(splittypes)," counts=",if(total,Mat(splittypes)[,2],[])));
  total
}

nonic_census(bound) = {
  my(lists=vector(bound,i,List()),all=nflist("S3",[1,bound],1));
  for(i=1,#all,my(f=all[i],D=nfdisc(f));if(isfundamental(D),listput(lists[-D],f)));
  my(n=0,e=0,second=0,nonempty=0);
  for(t=1,bound,
    if(!isfundamental(-t),next);
    n++;
    my(m=#lists[t]);second+=(2*m)*(2*m-2);
    if(m>1,
      e+=check_nonic_fiber(-t,Vec(lists[t]),t==4027);nonempty++
    )
  );
  if(12*e!=second,error("all-field sum disagrees"));
  print("quadratic discriminants=",n," discriminants with nonics=",nonempty,
    " certified nonics=",e," quadratic elementary second sum=",second);
  print("all degree-nine census checks passed")
}

run_checks() = {
  nonic_census(10000);
  my(cubics=nflist("S3",3321607,1));
  if(#cubics!=13 || check_nonic_fiber(-3321607,cubics,1)!=52,error("high-rank fiber"));
  print("all degree-nine field checks passed")
}

default(parisizemax,750000000);
run_checks();
quit
