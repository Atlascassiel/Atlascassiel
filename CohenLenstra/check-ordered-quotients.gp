\\ Compare counts of marked surjections with an independent enumeration of their kernels.

torsion_size(p,source,j) = prod(i=1,#source,gcd(source[i],p^j));

marked_maps(p,source,target) = {
  my(n=1);
  for(i=1,#target,
    my(j=valuation(target[i],p));
    n*=max(0,torsion_size(p,source,j)-p^(i-1)*torsion_size(p,source,j-1))
  );
  return(n)
}

partition_aut(p,target) = {
  if(!#target,return(1));
  my(rows=apply(x->valuation(x,p),target), d=rows[1]);
  my(r=vector(d+1,i,sum(j=1,#rows,rows[j]>=i)));
  return(p^sum(i=1,d,r[i]^2)*prod(i=1,d,prod(j=1,r[i]-r[i+1],1-1/p^j)))
}

check_all(p,w) = {
  my(types=List(),tested=0,subgroups=0);
  listput(types,[]);
  for(n=1,w,forpart(q=n,listput(types,vector(#q,i,p^q[#q+1-i]))));
  foreach(Vec(types),A,
    my(kernels=Map(),sub=if(#A,subgrouplist(A,,1),[matrix(0,0)]));
    subgroups+=#sub;
    foreach(sub,H,
      my(B=select(x->x>1,Vec(matsnf(H))),v=0);
      mapisdefined(kernels,B,&v);mapput(kernels,B,v+1)
    );
    foreach(Vec(types),B,
      my(n=0);mapisdefined(kernels,B,&n);
      if(marked_maps(p,A,B)!=n*partition_aut(p,B),error("kernel count mismatch: ",[p,A,B,n]));
      tested++
    )
  );
  print("p=",p," max_log_order=",w," group_pairs=",tested," enumerated_subgroups=",subgroups)
}

check_nine_field() = {
  my(D=-134059,B=bnfinit(x^2-D));
  if(!bnfcertify(B) || B.cyc!=[9,9],error("quadratic group certification failed"));
  my(F=nflist("S3",[-D,-D],1),Q=List(),avoid=-D,unit=Qfb(1,1,(1-D)/4));
  if(#F!=4,error("expected four cubic fields"));
  foreach(F,f,if(nfdisc(f)!=D,error("wrong cubic discriminant"));avoid*=abs(poldisc(f)));
  for(a=2,sqrtint((-D)\3),for(b=1-a,a,
    my(c=(b^2-D)/(4*a));
    if(denominator(c)!=1 || c<a || (a==c && b<0),next);
    if(qfbpow(Qfb(a,b,c),3)==unit,listput(Q,[a,b,c]))
  ));
  if(#Q!=8,error("expected eight classes of order three"));
  my(split=vector(#F));
  foreach(Vec(Q),v,
    my(q=0,k=0);
    while(!q,k++;for(u=-k,k,for(w=0,k,
      if(max(abs(u),w)!=k,next);
      my(z=v[1]*u^2+v[2]*u*w+v[3]*w^2);
      if(isprime(z)&&gcd(avoid,z)==1,q=z;break(2))
    )));
    if(kronecker(D,q)!=1,error("prime did not split in quadratic field"));
    for(i=1,#F,if(#polrootsmod(F[i],q)==3,split[i]++))
  );
  if(split!=[8,8,8,8] || marked_maps(3,B.cyc,[9,9])!=3888,error("9-rank test failed"));
  print("D=",D," certified_invariants=",B.cyc," cubic_trivial_evaluations=",split,
    " marked_maps_to_[9,9]=",marked_maps(3,B.cyc,[9,9]))
}

nine_square_census(bound) = {
  my(count=0,hits=0,maps=0,kernels=0,first=0,shapes=List());
  for(t=1,bound,
    my(D=-t);
    if(!isfundamental(D),next);count++;
    if(qfbclassno(D)%81,next);
    my(A=quadclassunit(D)[2],n=marked_maps(3,A,[9,9]),sub=subgrouplist(A,[81],1));
    my(k=sum(i=1,#sub,select(x->x>1,Vec(matsnf(sub[i])))==[9,9]));
    if(n!=3888*k,error("9 by 9 kernel census mismatch at ",D));
    if(k,
      hits++;if(!first,first=D);
      listput(shapes,[D,select(x->x>1,apply(c->3^valuation(c,3),A))])
    );
    maps+=n;kernels+=k
  );
  print("bound=",bound," fields=",count," fields_with_C9xC9=",hits," first_D=",first,
    " kernels=",kernels," marked_maps=",maps);
  print("discriminants_and_3_primary_factors=",Vec(shapes))
}

default(parisizemax,512000000);
check_all(2,6);
check_all(3,5);
check_all(5,4);
check_nine_field();
nine_square_census(400000);
print("all ordered quotient checks passed");
quit
