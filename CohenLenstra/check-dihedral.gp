\\ Cross-check prime-order surjections by quadratic forms and by fields
\\ of dihedral Galois closure of degree p. Enumerate each method separately.

dihedral_check(p,bound) = {
  my(e=(p-1)/2, fund=vector(bound,t,isfundamental(-t)));
  my(torsion=vector(bound), dihedral=vector(bound));
  for(a=1,sqrtint(bound\3), for(b=1-a,a,
    for(c=a+(b<0),(bound+b^2)\(4*a),
      my(t=4*a*c-b^2);
      if(!fund[t],next);
      my(id=Qfb(1,t%4!=0,(t+(t%4!=0))\4));
      if(qfbpow(Qfb(a,b,c),p)==id,torsion[t]++)
    )
  ));
  my(fields=nflist(Str("D",p),[1,bound^e],e), t);
  for(i=1,#fields,
    my(delta=nfdisc(fields[i]));
    if(sign(delta)!=(-1)^e || !ispower(abs(delta),e,&t) || t>bound,
      error("unexpected dihedral discriminant ",delta));
    if(fund[t],dihedral[t]++)
  );
  my(N=0, trivial=0, maps=0, unramified=0, maxrank=0);
  for(t=1,bound,
    if(!fund[t],next);
    if(torsion[t]<1 || torsion[t]!=p^valuation(torsion[t],p) ||
       (p-1)*dihedral[t]!=torsion[t]-1,
      error("quotient count disagrees for p=",p," D=",-t));
    N++; trivial+=(torsion[t]==1); maps+=torsion[t]-1;
    unramified+=dihedral[t]; maxrank=max(maxrank,valuation(torsion[t],p))
  );
  print("p=",p," cutoff=",bound," quadratic=",N," trivial=",trivial,
    " maps=",maps," unramified_dihedral=",unramified,
    " all_dihedral_in_range=",#fields," max_rank=",maxrank)
}

five_rank_two() = {
  my(D=-11199,K=bnfinit(quadpoly(D)),v=nflist("D5",D^2,2));
  if(K.disc!=D || K.cyc!=[20,5] || bnfcertify(K)!=1 || #v!=6,
    error("rank-two quintic example fails"));
  for(i=1,#v, if(nfdisc(v[i])!=D^2,error("incorrect quintic discriminant")));
  if(#Set(vector(#v,i,polredabs(v[i])))!=6, error("repeated quintic isomorphism type"));
  print("D=",D," certified_class_group=",K.cyc," distinct_quintics=",#v,
    " common_discriminant=",D^2)
}

default(parisizemax, 512000000);
default(nbthreads, 2);
default(threadsizemax, 256000000);
default(threadsize, 64000000);
dihedral_check(5,10000);
dihedral_check(7,500);
five_rank_two();
quit
