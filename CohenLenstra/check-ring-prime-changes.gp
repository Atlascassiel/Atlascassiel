\\ Compare ring class groups after inverting a split prime using independent ideal presentations.

nontrivial_smith(relations) = {
  if(matsize(relations)[1]==0,return([]));
  return(Vec(select(x->x>1,matsnf(relations))))
}

\\ Quotient the ray group by rational residues to obtain the ring class group.
ring_relations(K,primes,M) = {
  my(f=prod(i=1,#primes,primes[i]),ray=bnrinit(K,f,1,M),relations=matdiagonal(ray.cyc));
  for(i=1,#primes,
    my(u=lift(chinese(vector(#primes,j,Mod(if(i==j,lift(znprimroot(primes[i])),1),primes[j])))));
    relations=matconcat([relations,bnrisprincipal(ray,u,0)])
  );
  return([ray,relations])
}

localized_type(K,ring,qs) = {
  my(relations=ring[2]);
  for(i=1,#qs,
    my(P=idealprimedec(K,qs[i])[1]);
    relations=matconcat([relations,bnrisprincipal(ring[1],P,0)])
  );
  return(nontrivial_smith(relations))
}

residue_log(K,alpha,places,roots,M,d) = {
  my(v=vector(2,i,fflog(nfmodpr(K,alpha,places[i])^d,roots[i],M)));
  return((v[1]-v[2])%M)
}

check_border(D,p,k,prime_bound,localize_bound) = {
  my(K=bnfinit(quadpoly(D),1),M=p^k,r=#K.cyc,alphas=vector(r),nrows=0,nchanges=0,sample=0);
  if(!bnfcertify(K),error("class group certificate ",D));
  for(i=1,r,
    my(J=idealpow(K,K.gen[i],K.cyc[i]),v=bnfisprincipal(K,J,3));
    if(v[1]!=0*v[1] || idealhnf(K,v[2])!=idealhnf(K,J),error("base relation"));
    alphas[i]=v[2]
  );
  forprime(ell=3,prime_bound,
    if((ell-1)%M || kronecker(D,ell)!=1 || prod(i=1,r,idealnorm(K,K.gen[i]))%ell==0,next);
    my(Ps=idealprimedec(K,ell),places=apply(P->nfmodprinit(K,P),Ps),g=lift(znprimroot(ell)),d=(ell-1)/M);
    my(roots=apply(P->nfmodpr(K,g,P)^d,places),row=vector(r,i,-residue_log(K,alphas[i],places,roots,M,d)));
    my(relations=matrix(r+1,r,i,j,if(i==r+1,row[j],if(i==j,K.cyc[i],0))));
    relations=matconcat([relations,M*matid(r+1)]);
    my(ring=ring_relations(K,[ell],M),hope=nontrivial_smith(relations));
    if(hope!=nontrivial_smith(ring[2]),error("ring invariant factors ",[D,ell,hope,nontrivial_smith(ring[2])]));
    nrows++;
    forprime(q=2,localize_bound,
      if(q==ell || kronecker(D,q)!=1,next);
      my(P=idealprimedec(K,q)[1],principal=bnfisprincipal(K,P,3));
      my(col=Col(concat(Vec(principal[1]),residue_log(K,principal[2],places,roots,M,d))));
      my(result=nontrivial_smith(matconcat([relations,col])),actual=localized_type(K,ring,[q]));
      if(result!=actual,error("localized invariant factors ",[D,ell,q,result,actual]));
      if(!sample && D==-4027 && M==9 && #actual!=2,
        print("D=-4027 ell=",ell," q=",q," ring mod 9=",hope," localized mod 9=",actual);sample=1);
      nchanges++
    )
  );
  print("D=",D," p=",p," k=",k," base=",K.cyc," conductor rows=",nrows," localizations=",nchanges);
  return([nrows,nchanges])
}

\\ Independently count the cubic fields of each conductor whose primes over the localizers split.
cubic_character_count(D,conductors,qs) = {
  my(f=prod(i=1,#conductors,conductors[i]),count=0);
  fordiv(f,c,
    my(discriminant=D*c^2,fields=nflist("S3",abs(discriminant),1));
    for(i=1,#fields,
      my(F=nfinit(fields[i]));
      if(F.disc!=discriminant,error("wrong cubic discriminant"));
      if(prod(j=1,#qs,#idealprimedec(F,qs[j])==3),count++)
    )
  );
  return(1+2*count)
}

fixed_prime_census(bound,conductors,qs,cubic_limit) = {
  my(fields=0,old=0,changed=0,up=0,down=0,independent=0);
  for(t=5,bound,
    my(D=-t);
    if(!isfundamental(D) || !prod(i=1,#conductors,kronecker(D,conductors[i])==1) ||
       !prod(i=1,#qs,kronecker(D,qs[i])==1),next);
    my(K=bnfinit(quadpoly(D),1),T=prod(i=1,#K.cyc,gcd(3,K.cyc[i])));
    if(!bnfcertify(K),error("uncertified field ",D));
    my(ring=ring_relations(K,conductors,3),cyc=localized_type(K,ring,qs),U=prod(i=1,#cyc,cyc[i]));
    if(t<=cubic_limit,
      my(other=cubic_character_count(D,conductors,qs));
      if(U!=other,error("independent cubic count ",[D,U,other]));
      independent++);
    fields++;old+=T;changed+=U;up+=(U>T);down+=(U<T)
  );
  print("bound=",bound," conductors=",conductors," inverted=",qs," fields=",fields,
    " torsion totals=", [old,changed]," up/down=", [up,down]," independent cubic checks=",independent)
}

all_checks() = {
  my(totals=[0,0]);
  for(i=1,6,totals+=check_border([-7,-23,-87,-419,-4027,-3299][i],3,2,2000,113));
  totals+=check_border(-1572,5,1,1000,113);
  totals+=check_border(-11199,5,2,2200,113);
  totals+=check_border(-11,5,2,2000,113);
  print("independent conductor rows and localized groups=",totals);
  fixed_prime_census(10000,[7],[5],1500);
  fixed_prime_census(10000,[19],[37],400);
  fixed_prime_census(1200,[7,13],[5,11],1000);
  fixed_prime_census(10000,[7],[],500);
  fixed_prime_census(10000,[],[5],500);
  print("All ring-class, localization and cubic checks passed")
}

default(parisizemax,768000000);
all_checks();
quit
