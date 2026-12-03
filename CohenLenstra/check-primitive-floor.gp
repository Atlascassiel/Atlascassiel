\\ Run with gp -q check-primitive-floor.gp.
\\ The first census certifies each field. The larger one enumerates local signs only.

check_floor_traces(bound)={
  my(count=0, rescued=0,firstfalse=0,negative=0);
  for(q=3,bound,
    my(D=-q);
    if(!isfundamental(D),next);
    my(model=bnfinit(quadpoly(D),1));
    if(bnfcertify(model)!=1,error("uncertified class group ",D));
    my(h=model.no,w=if(q==3,6,if(q==4,4,2)));
    my(chi=vector(q,a,kronecker(D,a)),moment=sum(a=1,q,a*chi[a]));
    if(w*moment != -2*q*h,error("signed first moment ",D));
    my(tgood=if(q==3,2,if(q%3,3,q/3)));
    my(tests=Set([1,2,3,4,5,6,7,9,10,15,tgood,q]));
    foreach(tests,t,
      my(T=-sum(a=1,q,(t*a\q)*chi[a]),k=t-kronecker(D,t));
      if(w*T!=2*k*h,error("floor identity ",[D,t]));
      if(t==tgood && valuation(T,3)!=valuation(h,3),error("adaptive valuation ",[D,t]));
      if(t==tgood && q%3==0 && q!=3 && T!=-sum(a=1,q,(a\3)*chi[a]),error("ramified fixed denominator ",D));
      if(t==2,foreach([5,7,11],p,if(valuation(T,p)!=valuation(h,p),error("dyadic test ",[D,p]))))
    );
    if(q!=3 && (3-kronecker(D,3))%3==0 && (2-kronecker(D,2))%3==0,
      rescued++;
      if(h%3 && !firstfalse,firstfalse=[D,h,tgood]));
    if(q==51,
      my(example=[2,3,5,17]);
      negative=(h==2 && vector(#example,i,-sum(a=1,q,(example[i]*a\q)*chi[a]))==[6,6,8,34]));
    count++
  );
  if(!negative || !firstfalse,error("missing negative control"));
  print("certified fields, failures of both 3 and 2 excluding -3, first false hit with adaptive multiplier: ",[count,rescued,firstfalse]);
};

check_local_menus(bound)={
  my(P=[3,2,5,7,11,13],counts=vector(#P),first=vector(#P),all=0);
  for(q=3,bound,
    if(!isfundamental(-q),next);
    all++;
    for(i=1,#P,
      my(ell=P[i]);
      if((ell-kronecker(-q,ell))%3,break);
      counts[i]++;
      if(q!=3 && !first[i],first[i]=-q)
    )
  );
  my(mass=1,expected=vector(#P));
  for(i=1,#P,my(ell=P[i]);mass*=if(ell==3,1/4,ell/(2*(ell+1)));expected[i]=mass);
  print("local census includes D=-3; fields, primes, cumulative failures, limiting densities, first other fields: ",[all,P,counts,expected,first])
};

check_first_thirds(bound)={
  my(count=0,ramified=0,ratios=Map());
  for(q=3,bound,
    my(D=-q);
    if(!isfundamental(D),next);
    my(model=bnfinit(quadpoly(D),1));
    if(bnfcertify(model)!=1,error("first-third class certificate ",D));
    my(h=model.no,Q=1);
    if(q!=3,
      my(A=if(q%3,D,q/3));
      if(!isfundamental(A) || A%3==0,error("discriminant after removing 3 ",D));
      Q=sum(n=1,abs(A)\3,kronecker(A,n));
      if(q%3,
        if(if(q==4,4,2)*Q!=(3-kronecker(D,3))*h,error("unramified first third ",D)),
        ramified++;
        if(2*Q!=h,error("ramified first third ",D))
      )
    );
    if(Q<=0 || (Q>>valuation(Q,2))!=(h>>valuation(h,2)),error("odd class number part ",D));
    my(r=Q/h);mapput(ratios,r,if(mapisdefined(ratios,r),mapget(ratios,r),0)+1);count++
  );
  print("single first-third sum: fields, nonexceptional ramified fields, sum/class number ratios: ",[count,ramified,Mat(ratios)])
};

check_floor_traces(4000);
check_local_menus(1000000);
check_first_thirds(20000);
