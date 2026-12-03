\\ PARI/GP with galdata. Run with gp -fq check-fixed-prime-torus.gp.
torus_delta(a,b) = (a^2+3*b^2)^2-8*a*(a^2-9*b^2)+18*(a^2+3*b^2)-27;
base_cubic(a) = 9*x^3+(a-3)*x^2+27*x+3*(a+1);
lift_nonic(a) = {
  my(u=x*(x^2-9), v=3*(x^2-1));
  9*u^3+(a-3)*u^2*v+27*u*v^2+3*(a+1)*v^3
}

degrees_at(f,q) = {
  if(pollead(f)%q==0,return([]));
  my(F=factormod(f,q));
  if(vecmax(Vec(F[,2]))!=1,return([]));
  vecsort(Vec(apply(poldegree,F[,1])))
}

small_prime_witnesses() = {
  my(count=0,worst=[0,-1]);
  forprime(q=5,2500,
    my(witness=-1);
    for(a=0,q-1,
      if((q==5 && a==1) || (q==7 && a==2),next);
      if(degrees_at(lift_nonic(a),q)==[3,6],witness=a;break)
    );
    if(witness<0,error("missing local specialization at ",q));
    count++;if(witness>worst[2],worst=[q,witness])
  );
  if(count!=365 || worst!=[431,15],error("local witness totals changed"));
  print("primes 5..2500=",count," largest least residue (prime,residue)=",worst)
}

check_example(a,expectedD,full_fiber) = {
  my(g=base_cubic(a), f=lift_nonic(a), d=-3*torus_delta(a,9));
  my(D=quaddisc(numerator(d)*denominator(d)));
  g=g/content(g); f=f/content(f);
  my(F=nfinit(f),G=polgalois(f));
  if(D!=expectedD || nfdisc(g)!=D || F.disc!=D^3 || G[1]!=54 || G[3]!=12,
    error("wrong field discriminants or permutation group at ",a));
  if(kronecker(D,5)!=-1 || degrees_at(f,5)!=[3,6],error("wrong splitting at 5"));
  print("a=",a," D=",D," nonic discriminant=",F.disc," group=9T",G[3]," type at 5=[3,6]");
  if(!full_fiber,
    my(w=apply(t->[t.e,t.f],idealprimedec(F,11)));
    if(vecsort(w)!=[[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]],error("denominator prime ramified"));
    print("denominator prime 11: (e,f)=",w);return()
  );
  if(degrees_at(g,17)!=[3] || degrees_at(g,53)!=[1,1,1] ||
     degrees_at(f,53)!=[1,1,1,3,3],error("full-group certificates failed"));
  my(K=bnfinit(quadpoly(D),1),cubics=nflist("S3",abs(D),1));
  if(!bnfcertify(K) || K.cyc!=[390,6] || #cubics!=4,error("wrong quadratic fiber"));
  print("quadratic class group=",K.cyc," cubic fields=",#cubics);
  my(matches=0, prescribed=[5,23,31,37,43,59,61,71,97], marks=0);
  for(j=1,#cubics,
    my(C=bnfinit(subst(cubics[j],x,y),1));
    if(!bnfcertify(C) || C.disc!=D || C.cyc!=[3],error("uncertified cubic class group"));
    my(p=select(t->t.f==1,idealprimedec(C,5)));
    if(#p!=1,error("expected one prime ideal of norm 5"));
    my(logs=Vec(bnfisprincipal(C,p[1],0)));
    if(#logs!=1 || logs[1]%3==0,error("the ideal class was a cube"));
    my(ray=bnrinit(C,1),sub=subgrouplist(ray,[3]));
    if(#sub!=1,error("expected one cyclic cubic class field"));
    my(h=bnrclassfield(ray,sub[1],2),L=nfinit(h));
    if(L.disc!=D^3 || vecsort(Vec(apply(t->t.f,idealprimedec(L,5))))!=[3,6],
      error("an independently constructed class field failed"));
    for(i=1,#prescribed,
      my(q=prescribed[i],lin=select(t->t.f==1,idealprimedec(C,q)));
      if(kronecker(D,q)!=-1 || #lin!=1 || bnfisprincipal(C,lin[1],0)[1]%3==0 ||
         vecsort(Vec(apply(t->t.f,idealprimedec(L,q))))!=[3,6],
        error("one of the simultaneous local tests failed at ",q));
      marks++
    );
    if(nfisisom(h,f),matches++);
    print("cubic=",cubics[j]," class group=",C.cyc," norm-5 class coordinates=",logs)
  );
  if(matches!=1,error("the constructed nonic must occur in exactly one cubic class field"));
  print("four independently constructed nonics have type [3,6]; one is isomorphic to the torus nonic");
  if(marks!=36,error("incomplete simultaneous test"));
  print("certified ",marks," norm-prime noncube classes and nonic splittings across ",prescribed)
}

run_all() = {
  my(delta=torus_delta(x,9));
  if(delta!=x^4-8*x^3+504*x^2+5832*x+63396 || degrees_at(delta,11)!=[4],
    error("quartic irreducibility certificate failed"));
  print("quartic irreducible modulo 11: ",delta);
  small_prime_witnesses();
  check_example(55,-29185143,1);
  check_example(35/1331,-598338608880061383,0)
}

iferr(run_all(),E,print("FAILED: ",E);quit(1));
quit(0);
