\\ Match first inert primes of cubic fields with successive independent quadratic ideal classes.

first_inert(f,D,ps) = {
  my(pd=poldisc(f),K=0);
  for(i=1,#ps,
    my(q=ps[i]);
    if(kronecker(D,q)!=1,next);
    if(pd%q,
      if(polisirreducible(Mod(1,q)*f),return(q)),
      if(!K,K=nfinit(f));if(idealprimedec(K,q)[1].f==3,return(q))
    )
  );
  error("no inert prime through the quadratic reduction bound")
};

pivot_primes(D,h,rank,ps) = {
  my(steps=List());
  if(rank==1,
    for(i=1,#ps,
      my(q=ps[i]);if(kronecker(D,q)!=1,next);
      my(f=qfbred(qfbprimeform(D,q)));
      if(qfbpow(f,h/3)!=qfbpow(f,0),return([q]))
    );
    error("no quadratic prime of full 3-primary order",D)
  );
  my(K=bnfinit(quadpoly(D),1));
  if(!bnfcertify(K) || K.no!=h,error("quadratic class group certificate",D));
  my(ix=select(j->K.cyc[j]%3==0,[1..#K.cyc]),M=matrix(#ix,0),r=0);
  if(#ix!=rank,error("rank disagreement",D));
  for(i=1,#ps,
    my(q=ps[i]);if(kronecker(D,q)!=1,next);
    my(coords=bnfisprincipal(K,idealprimedec(K,q)[1],0),v=vectorv(rank,j,Mod(coords[ix[j]],3)));
    my(nextmat=matconcat([M,v]));
    if(matrank(nextmat)>r,
      M=nextmat;r++;listput(steps,q);
      if(r==rank,return(Vec(steps)))
    )
  );
  error("small primes did not span the certified class group quotient",D)
};

class_numbers(limit) = {
  my(h=vector(limit));
  for(a=1,sqrtint(limit\3),for(b=1-a,a,
    my(first=4*a*(a+(b<0))-b^2);
    forstep(d=first,limit,4*a,h[d]++)
  ));
  return(h)
};

check_fiber(D,h,qs,ps) = {
  my(total=2*#qs+1,r=valuation(total,3));
  if(3^r!=total || !r,error("cubic fiber size",D));
  my(pivots=pivot_primes(D,h,r,ps));
  if(Set(qs)!=pivots,error("the distinct first inert primes differ",D));
  for(i=1,r,if(sum(j=1,#qs,qs[j]==pivots[i])!=3^(r-i),error("wrong pivot multiplicity",D)));
  return(pivots)
};

run_first_primes(X) = {
  my(h=class_numbers(X),classes=vector(X),B=sqrtint(X\3),ps=primes([2,B]),stats=matrix(B,6));
  my(total=0,fields=0,rank2=0,leastSum=0,squareSum=0,largest=[0,0]);
  forstep(lo=1,X,50000,
    my(forms=nflist("S3",[lo,min(X,lo+49999)],1));
    for(i=1,#forms,
      my(f=forms[i],D=nfdisc(f));
      if(!isfundamental(D),next);
      my(q=first_inert(f,D,ps));
      if(q>sqrtint((-D)\3),error("least-prime bound",D));
      if(!classes[-D],classes[-D]=List());
      listput(classes[-D],q);total++;leastSum+=q;squareSum+=q^2;
      stats[q,1]++;if(q>largest[1],largest=[q,D])
    )
  );
  for(d=3,X,if(isfundamental(-d),
    if(h[d]%3,if(classes[d],error("cubics at a 3-free class number"));next);
    if(!classes[d],error("missing cubic fiber",-d));
    my(qs=Vec(classes[d]),v=check_fiber(-d,h[d],qs,ps),r=#v);
    fields++;rank2+=(r>=2);stats[v[1],2]++;stats[v[r],3]++;
    if(valuation(h[d],3)==2,
      if(r==1,stats[v[1],4]++,if(r!=2,error("valuation slice rank"));
        stats[v[1],5]++;stats[v[2],6]++)
    )
  ));
  print("X,cubic fields,quadratic fields with 3-torsion,rank at least 2,sum first inert primes,sum squares,largest [q,D] ",
    [X,total,fields,rank2,leastSum,squareSum,largest]);
  for(i=1,#ps,my(q=ps[i]);if(vecsum(Vec(stats[q,])),
    print("q; cubic first, quadratic first pivot, last pivot, C9 first, elementary first, elementary second ",
      concat([q],Vec(stats[q,])))));
  if(vecsum(stats[,1])!=total || vecsum(stats[,2])!=fields || vecsum(stats[,3])!=fields ||
     vecsum(stats[,4])!=5295 || vecsum(stats[,5])!=350 || vecsum(stats[,6])!=350,
     error("inconsistent window totals"));
  my(d=3321607,fs=nflist("S3",d,1),large=primes([2,sqrtint(d\3)]));
  my(z=vector(#fs,j,first_inert(fs[j],-d,large)),H=bnfinit(quadpoly(-d),1));
  if(!bnfcertify(H),error("rank-three class number"));
  my(pivots=check_fiber(-d,H.no,z,large));
  if(#pivots!=3 || #fs!=13,error("rank-three fiber"));
  print("rank-three discriminant,cyclic factors,pivots,cubic multiplicities ",
    [-d,H.cyc,pivots,vector(3,i,sum(j=1,#z,z[j]==pivots[i]))]);
  print("PASS every cubic first inert prime, quadratic class-group pivot and projective multiplicity")
};

iferr(run_first_primes(200000),err,print("FAILED ",err);quit(1));
quit(0);
