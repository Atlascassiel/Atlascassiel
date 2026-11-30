\\ Read check-generator-conductor.gp first for coprime_representative.
\\ The search over real cubic trace-zero forms uses no quadratic group operations.

half_trace_square(K,z) = nfelttrace(K,nfeltmul(K,z,z))/2;

trace_lattice(K) = {
  my(B=matid(3), traces=vector(3,j,nfelttrace(K,B[,j])), Z=matkerint(Mat(traces)));
  if(Mat(traces)*Z!=matrix(1,2),error("trace kernel"));
  my(z1=Z[,1],z2=Z[,2],a=half_trace_square(K,z1),c=half_trace_square(K,z2));
  my(b=half_trace_square(K,z1+z2)-a-c,g=gcd([a,b,c]));
  return([Z,g,Qfb(a/g,b/g,c/g)])
};

\\ Return [n, norm(theta), conductor, index in the cubic ring].
trace_power_witness(K,D,L,norms,m) = {
  my(Z=L[1],g=L[2],Q=L[3]);
  for(i=1,#norms,
    my(n=norms[i], nm=n^m, goal=3*nm);
    if(goal%g,next);
    my(sol=qfbsolve(Q,goal/g,1));
    for(j=1,#sol,
      my(z=Z*Col(sol[j]), h=nfeltnorm(K,z));
      if(gcd(n,h)!=1,next);
      if(nfelttrace(K,z)!=0 || half_trace_square(K,z)!=goal,error("trace error"));
      my(v,delta=4*nm^3-h^2);
      if(delta<=0 || delta%D || !issquare(delta/D,&v),error("missing quadratic conductor"));
      my(idx);
      if(!issquare(27*delta/K.disc,&idx) || denominator(idx)!=1,error("cubic index"));
      \\ Independently extract the oriented ideal from this witness. This tests
      \\ a returned answer and plays no part in finding the witness.
      my(tau=D%2, x=(h-tau*v)/2);
      if(gcd(x,v)!=1 || gcd(v,n)!=1,error("nonprimitive generator"));
      my(h0=lift(Mod(x,n)/Mod(v,n)), mid=2*h0+tau);
      my(I=Qfb(n,mid,(mid^2+D)/(4*n)), unit=Qfb(1,tau,(D+tau)/4));
      if(qfbpow(I,m)==unit || qfbpow(I,3*m)!=unit,error("wrong class order"));
      return([n,h,v,idx])
    )
  );
  return([])
};

mirror_trace_census(bound,depth) = {
  my(fund=vector(bound,D,isfundamental(-D)), norms=vector(bound,D,List()));
  my(count=matrix(bound,depth), totals=vector(depth), first=vector(depth,i,[]));
  my(positive=nflist("S3",[1,27*bound],0), shelves=[0,0], verified=0);
  \\ Exactly one of each inverse pair of non-ambiguous reduced classes.
  for(a=2,sqrtint(bound\3),for(b=1,a-1,for(c=a+1,(bound+b^2)\(4*a),
    my(D=4*a*c-b^2);
    if(fund[D],
      my(n=coprime_representative(D,a,b,c)[1]);
      listput(norms[D],n)
    )
  )));
  for(D=1,bound,norms[D]=Set(Vec(norms[D])));
  for(i=1,#positive,
    my(pol=positive[i], d=nfdisc(pol), D=0, shelf=0);
    if(d%27==0 && d/27<=bound && fund[d/27],D=d/27;shelf=2,
      my(t=if(d%3,3*d,d/3));
      if(t<=bound && fund[t] && d==if(t%3,3*t,t/3),D=t;shelf=1)
    );
    if(D<=4,next);
    my(K=nfinit(pol),L=trace_lattice(K), previous=1);
    shelves[shelf]++;
    for(e=1,depth,
      my(m=3^(e-1),w=trace_power_witness(K,D,L,norms[D],m));
      if(#w,
        if(!previous,error("out-of-order lift"));
        count[D,e]++; totals[e]++;
        if(!#first[e],first[e]=[D,d,pol,Vec(L[3]),L[2],w])
      );
      previous=(#w>0)
    )
  );
  my(mixed=[]);
  for(D=5,bound,if(fund[D],
    my(K=bnfinit(quadpoly(-D)));
    if(!bnfcertify(K),error("uncertified class group ",D));
    verified++;
    for(e=1,depth,
      my(r=sum(j=1,#K.cyc,K.cyc[j]%3^e==0));
      if(2*count[D,e]+1!=3^r,error("wrong rank at ",[D,e,K.cyc,count[D,e]]))
    );
    if(depth>=2 && !#mixed && count[D,2]>0 && count[D,2]<count[D,1],
      mixed=[D,K.cyc,Vec(count[D,])]
    )
  ));
  print("D <= ",bound,", certified quadratic fields D>4 = ",verified,
        ", mirror cubics by discriminant = ",shelves,", hits by level = ",totals);
  print("first witnesses [D, cubic discriminant, polynomial, primitive trace form, content, [n,h,v,index]] = ",first);
  print("first field with some but not all lines lifting = ",mixed)
};

\\ At a good prime the trace equation at level nine has two possibilities.
\\ Count both, then compare with the actual class of the prime above q.
mirror_prime_census(bound,primebound) = {
  my(fund=vector(bound,D,isfundamental(-D)), qs=primes([5,primebound]));
  my(good=matrix(bound,#qs), scaled=matrix(bound,#qs), positive=nflist("S3",[1,27*bound],0));
  for(i=1,#positive,
    my(pol=positive[i], d=nfdisc(pol), candidate=if(d%3,3*d,d/3), D=0);
    if(d%27==0 && d/27<=bound && fund[d/27],D=d/27,
      if(candidate<=bound && fund[candidate] && d==if(candidate%3,3*candidate,candidate/3),D=candidate)
    );
    if(D<=4,next);
    my(K=nfinit(pol), L=trace_lattice(K));
    for(j=1,#qs,
      my(q=qs[j], goal=3*q^3);
      if(D%q==0 || goal%L[2],next);
      my(sol=qfbsolve(L[3],goal/L[2],3), flags=[0,0]);
      for(t=1,#sol,
        my(z=L[1]*Col(sol[t]), h=nfeltnorm(K,z));
        if(h%q,flags[1]=1,
          my(w=z/q);
          if(denominator(w)!=1 || half_trace_square(K,w)!=3*q || nfeltnorm(K,w)%q==0,
            error("failed to recover primitive base witness"));
          flags[2]=1
        )
      );
      good[D,j]+=flags[1]; scaled[D,j]+=flags[2]
    )
  );
  my(checked=0,G=0,S=0);
  for(D=5,bound,if(fund[D],
    for(j=1,#qs,
      my(q=qs[j],ord3=0,ord9=0);
      if(D%q==0,next);
      if(kronecker(-D,q)==1,
        my(Q=qfbred(qfbprimeform(-D,q)), unit=Qfb(1,D%2,(D+D%2)/4), cube=qfbpow(Q,3));
        ord3=(Q!=unit && cube==unit); ord9=(cube!=unit && qfbpow(cube,3)==unit)
      );
      if(good[D,j]!=ord9 || scaled[D,j]!=ord3,error("prime classification ",[D,q]));
      checked++; G+=ord9; S+=ord3
    )
  ));
  print("D <= ",bound,", 5 <= q <= ",primebound,", good pairs checked = ",checked,
        ", primitive level-nine hits = ",G,", scaled base hits = ",S)
};
