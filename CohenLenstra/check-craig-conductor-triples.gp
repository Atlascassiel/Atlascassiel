\\ Run with gp -qf check-craig-conductor-triples.gp.

craig_disc(x,y,z) = (x^3+y^3-z^3)^2-4*(x*y)^3;
fold_triple(Q) = [component(Q,1),abs(component(Q,2)),component(Q,3)];

certify_triple_example() = {
  my(d=11673419,h=0);
  for(a=1,sqrtint(d\3),forstep(b=1,a,2,
    if((b^2+d)%(4*a),next);
    my(c=(b^2+d)/(4*a));
    if(c>=a,h+=if(b==a || c==a,1,2))
  ));
  if(h!=1341 || valuation(h,3)!=2,error("complete reduced-form count"));
  print("worked field class number and 3-valuation ",[h,valuation(h,3)])
};

test_craig_triples(N,W) = {
  my(fields=Map(),slices=List(),ratios=List(),count=0,groups=0,repeats=0,first=[],clean=0);
  forstep(n=3,N,2,forstep(m=n+2,(6*n)\5,2,
    if(10*m<11*n || gcd(m,n)!=1,next);
    my(S=m^3+n^3,P=m^3-n^3,u=S^2/P^2,T=x^6-2*S*x^3+P^2);
    if(poldisc(T)!=6^6*P^4*(S^2-P^2)^3,error("binary sextic discriminant"));
    if(isprime(n) && (m+n)%3==0,
      if(!polisirreducible(T) || !setsearch([2,7],P%9) || issquare(m*n),error("rational symmetry hypotheses"));
      clean++
    );
    my(I=(2*P^2-S^2/5)^5/poldisc(T));
    if(I!=(10-u)^5/(5^5*6^6*(u-1)^3),error("absolute invariant"));
    listput(ratios,[m/n,I]);
    my(accepted=0);
    forstep(w=1,W,2,
      my(y=n*w,z=m*w);
      for(x0=(13*y+9)\10,(7*y)\5,
        if(x0%2==0,next);
        my(D=craig_disc(x0,y,z),a=[x0*y,x0*z,y*z],v=[x0^3+y^3-z^3,x0^3-y^3+z^3,-x0^3+y^3+z^3]);
        if(D>=0 || vecmin(a)<=1,error("real sector"));
        if(!issquarefree(D),next);
        if(!isfundamental(D) || D%8!=5 || D!=subst(T,x,x0/w)*w^6,error("discriminant or slice"));
        my(Q=vector(3,j,qfbred(Qfb(a[j],v[j],a[j]^2))));
        for(j=1,3,
          if(v[j]^2-4*a[j]^3!=D || component(Q[j],1)!=a[j],error("least norm or trace"));
          if(component(qfbpow(Q[j],3),1)!=1,error("ideal cube"))
        );
        if(component(qfbcomp(qfbcomp(Q[1],Q[2]),Q[3]),1)!=1,error("three-line relation"));
        my(labels=Set(vector(3,j,fold_triple(Q[j]))));
        if(#labels!=3 || #setunion(labels,[fold_triple(qfbcomp(Q[1],qfbpow(Q[2],-1)))])!=4,error("rank-two plane"));
        if(mapisdefined(fields,D),repeats++,mapput(fields,D,1));
        if(groups<18,
          my(group=quadclassunit(D)[2]);if(sum(j=1,#group,group[j]%3==0)<2,error("full class group rank"));
          groups++;if(!#first,first=[x0,y,z,D,a,v,group])
        );
        accepted++;count++
      )
    );
    listput(slices,accepted)
  ));
  my(sorted=vecsort(Vec(ratios),1));
  for(j=2,#sorted,if(sorted[j][2]<=sorted[j-1][2],error("nonseparating invariant")));
  if(!#sorted || !count || groups!=18,error("empty sample"));
  print("Craig slopes, parameters, distinct fields, repeated fields, group checks ",[#sorted,count,#Vec(fields),repeats,groups]);
  print("worked x,y,z,D,norms,traces,class group ",first);
  print("prime-denominator slices with certified irreducibility ",clean);
  certify_triple_example();
  print("PASS simultaneous conductor-one planes and discriminant invariants")
};
test_craig_triples(43,17);

test_quintic_triples(N,W) = {
  my(fields=Map(),ratios=List(),count=0,repeats=0,first=[]);
  forstep(n0=3,N,2,forstep(m0=n0+2,(11*n0)\10,2,
    my(n=n0^2,m=m0^2);
    if(10*m<11*n || 5*m>6*n || gcd(n,m)!=1,next);
    my(S=m^5+n^5,P=m^5-n^5,u=S^2/P^2,T=x^10-2*S*x^5+P^2);
    if(T!=(x^5-(m0^5+n0^5)^2)*(x^5-(m0^5-n0^5)^2),error("quintic factorization"));
    if(poldisc(T)!=10^10*P^8*(S^2-P^2)^5,error("degree-ten discriminant"));
    my(I=(2*P^2-4*S^2/binomial(10,5))^9/poldisc(T));
    if(I!=(4/binomial(10,5))^9*(126-u)^9/(10^10*(u-1)^5),error("degree-ten invariant"));
    listput(ratios,[m/n,I]);
    forstep(w=1,W,2,
      my(y=n*w,z=m*w);
      for(x0=(13*y+9)\10,(4*y)\3,
        if(x0%2==0,next);
        my(a=[x0*y,x0*z,y*z],v=[x0^5+y^5-z^5,x0^5-y^5+z^5,-x0^5+y^5+z^5]);
        my(D=v[1]^2-4*a[1]^5);
        if(D>=0,error("degree-ten real sector"));
        if(!issquarefree(D),next);
        if(!isfundamental(D) || D%8!=5,error("quintic fundamental discriminant"));
        my(Q=vector(3,j,qfbred(Qfb(a[j],v[j],a[j]^4))));
        for(j=1,3,
          if(v[j]^2-4*a[j]^5!=D || component(Q[j],1)!=a[j],error("quintic norm"));
          if(component(qfbpow(Q[j],5),1)!=1,error("fifth ideal power"))
        );
        if(component(qfbcomp(qfbcomp(Q[1],Q[2]),Q[3]),1)!=1,error("quintic relation"));
        my(grp=Set(vector(25,j,qfbcomp(qfbpow(Q[1],(j-1)\5),qfbpow(Q[2],(j-1)%5)))));
        if(#grp!=25,error("independent five-classes"));
        if(mapisdefined(fields,D),repeats++,mapput(fields,D,1));
        if(!#first,first=[x0,y,z,D,a,v]);
        count++
      )
    )
  ));
  my(sorted=vecsort(Vec(ratios),1));
  for(j=2,#sorted,if(sorted[j][2]<=sorted[j-1][2],error("quintic invariant ordering")));
  if(!count,error("no squarefree quintic samples"));
  print("quintic slopes, parameters, distinct fields, repeats ",[#sorted,count,#Vec(fields),repeats]);
  print("worked quintic x,y,z,D,norms,traces ",first);
  print("PASS actual order-five planes of size 25")
};
test_quintic_triples(41,3);
