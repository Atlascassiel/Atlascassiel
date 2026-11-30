\\ Ring orders whose q-ideal becomes principal at the chosen power.
\\ The arguments describe (trace + index*sqrt(-D))/2 up to conjugation.
cfo_conductors(D,trace,index) = {
  my(indices=[index]);
  if(D==3,indices=[index,abs((trace-index)/2),abs((trace+index)/2)]);
  if(D==4,indices=[index,abs(trace/2)]);
  my(allowed=[]);
  foreach(indices,c,if(type(c)!="t_INT" || c<=0,error("invalid unit rotation"));
    allowed=setunion(allowed,divisors(c)));
  return(allowed)
};

cfo_class_number(D,f,h) = {
  if(f==1,return(h));
  my(result=h,factors=factor(f));
  for(i=1,matsize(factors)[1],my(l=factors[i,1],a=factors[i,2]);
    result*=l^(a-1)*(l-kronecker(-D,l))
  );
  return(result/if(D==3,3,if(D==4,2,1)))
};

cfo_power_trace(t,n,p) = {
  my(a=2,b=t);
  for(i=2,p,my(c=t*b-n*a);a=b;b=c);
  return(b)
};

\\ Only the traces for q^(k/p) and their fundamental class numbers are used.
\\ This calculation does not enumerate the quadratic fields at the top power.
cfo_certificate(q,p,e) = {
  if(!isprime(q) || !isprime(p) || p==2 || e<1,error("expected prime q, odd prime p and e>=1"));
  my(k=p^e,m=k/p,n=q^m,seen=Map(),correction=0,nOrders=0);
  for(t=1,sqrtint(4*n),if(t%q,
    my(D=-quaddisc(t^2-4*n));
    if(mapisdefined(seen,D),next);mapput(seen,D,1);
    my(c=sqrtint((4*n-t^2)/D),tp=cfo_power_trace(t,n,p));
    my(cp=sqrtint((4*n^p-tp^2)/D));
    if(D*c^2!=4*n-t^2 || D*cp^2!=4*n^p-tp^2,error("conductor check"));
    my(old=cfo_conductors(D,t,c),now=cfo_conductors(D,tp,cp));
    if(setminus(old,now)!=[],error("lost an admissible order"));
    my(h=qfbclassno(-D));foreach(setminus(now,old),f,
      my(w=cfo_class_number(D,f,h));
      if(w%k,error("ring order class number not divisible by marked order"));
      correction+=w;nOrders++
    )
  ));
  my(total=n^p-n,remaining=total-correction);
  if(remaining<0 || remaining%k,error("orbit mass error"));
  return([#seen,nOrders,correction,remaining,(remaining/k)%p])
};

\\ Independent calculation using top traces and reduced forms of the orders.
cfo_direct(q,p,e,{checkPolynomials=0}) = {
  my(k=p^e,m=k/p,n=q^k,lower=Map(),all=Map(),mass=0,excess=0,examples=List(),checks=0,eligible=0);
  for(t=1,sqrtint(4*q^m),if(t%q,mapput(lower,-quaddisc(t^2-4*q^m),1)));
  for(t=1,sqrtint(4*n),if(t%q,
    my(D=-quaddisc(t^2-4*n),c=sqrtint((4*n-t^2)/D));
    if(mapisdefined(all,D),next);mapput(all,D,1);
    my(h=qfbclassno(-D),cs=cfo_conductors(D,t,c),baseOrder=0,sub=0);
    if(!mapisdefined(lower,D),
      my(Q=qfbprimeform(-D,q),G=quadclassunit(-D));
      baseOrder=qfbpow(Q,k)==qfbpow(Q,0) && qfbpow(Q,m)!=qfbpow(Q,0);
      if(!baseOrder || G.no!=h,error("top maximal-order computation"));
      if(h%(p*k),eligible++;if(#examples<4,listput(examples,[D,Vec(G.cyc)])))
    );
    foreach(cs,f,
      my(disc=-D*f^2,Q=qfbprimeform(disc,q),unit=qfbpow(Q,0),hOrder=qfbclassno(disc));
      if(qfbpow(Q,k)!=unit || hOrder!=cfo_class_number(D,f,h),error("ring order test"));
      if(qfbpow(Q,m)==unit,next);
      sub+=hOrder;checks++;
      if(checkPolynomials && abs(disc)<=checkPolynomials,
        my(pol=polclass(disc),facs=factormod(pol,q));
        if(vecmin(Vec(facs[,2]))!=1 || vecmax(Vec(facs[,2]))!=1,error("nonseparable class polynomial"));
        foreach(Vec(facs[,1]),g,if(poldegree(g)!=k,error("class polynomial orbit")))
      )
    );
    if(baseOrder,mass+=sub,excess+=sub)
  ));
  my(result=cfo_certificate(q,p,e));
  if(mass+excess!=n-q^m || result[3]!=excess || result[4]!=mass || (result[5] && !eligible),error("global orbit identity"));
  print("[q,p,e,ring orders checked,weighted mass,lower-field correction,residue,exact cyclic fields] = ",[q,p,e,checks,mass,excess,result[5],eligible]);
  if(#examples,print("examples [absolute discriminant, full class group] = ",Vec(examples)))
};

\\ Count odd ordinary traces using each field with its full class number.
\\ For q = 2 mod 3 every such field must already have marked order 3^e.
cfo_odd_traces(q,e) = {
  if(!isprime(q) || q<5 || q%3!=2 || e<1,error("expected odd prime q = 2 mod 3"));
  my(k=3^e,n=q^k,seen=Map(),weight=0,cyclic=0,orders=0,example=[]);
  forstep(t=1,sqrtint(4*n),2,if(t%q,
    my(D=-quaddisc(t^2-4*n),f=sqrtint((4*n-t^2)/D));
    if(D%8!=3 || D%3==0 || D*f^2!=4*n-t^2 || mapisdefined(seen,D),error("odd trace discriminant"));
    mapput(seen,D,1);
    my(Q=qfbprimeform(-D,q),unit=qfbpow(Q,0),h=qfbclassno(-D),G=quadclassunit(-D));
    if(qfbpow(Q,k)!=unit || qfbpow(Q,k/3)==unit || h!=G.no,error("odd-trace marked order"));
    if(valuation(h,3)==e,
      if(sum(j=1,#G.cyc,G.cyc[j]%3==0)!=1,error("wrong Sylow shape"));
      cyclic++;if(#example==0,example=[D,t,Vec(G.cyc)])
    );
    foreach(divisors(f),a,my(hf=qfbclassno(-D*a^2));
      if(hf!=cfo_class_number(D,a,h),error("independent special order class number"));
      weight+=hf;orders++
    )
  ));
  if(3*weight!=n+1 || valuation(weight,3)!=e+valuation(q+1,3)-1,error("odd Frobenius mass"));
  if(q%9!=8 && !cyclic,error("exact Sylow certificate missed"));
  print("[q,e,odd traces,orders,mass,exact cyclic fields,example [D,trace,group]] = ",[q,e,#seen,orders,weight,cyclic,example])
};

\\ Find an individual witness without traversing the exponentially long trace interval.
cfo_find_cyclic(q,e,limit) = {
  my(k=3^e,n=q^k);
  forstep(D=11,limit,8,if(isfundamental(-D) && D%3 && kronecker(-D,q)==1,
    my(Q=qfbprimeform(-D,q),unit=qfbpow(Q,0));
    if(qfbpow(Q,k)!=unit || qfbpow(Q,k/3)==unit,next);
    my(h=qfbclassno(-D));if(valuation(h,3)!=e,next);
    my(sol=qfbsolve(unit,n));
    if(#sol==0,error("missing primitive norm solution"));
    my(v=abs(sol[2]),t=abs(2*sol[1]+sol[2]));
    if(t^2+D*v^2!=4*n || t%q==0,error("norm certificate"));
    if(t%2==0,next);
    my(G=quadclassunit(-D));
    if(h!=G.no || sum(j=1,#G.cyc,G.cyc[j]%3==0)!=1,error("cyclic group"));
    print("[q,e,D,class number,full class group,positive trace,conductor] = ",[q,e,D,h,Vec(G.cyc),t,v]);
    return(D)
  ));
  return(0)
};

\\ Count Frobenius types on the three nonzero 2-torsion points directly.
cfo_two_torsion(q,k) = {
  my(Q=q^k,F=ffgen(Q,'a),g=ffprimroot(F),j=F^0,n=vector(3),low=0);
  for(i=1,Q-1,
    if(j!=1728,
      my(t=j/(1728-j),fac=factor(x^3+3*t*x+2*t),nf=matsize(fac)[1]);
      n[nf]++;
      if(nf==1 && k%3==0 && j^(q^(k/3))==j,low++)
    );
    j*=g
  );
  my(sign=kronecker(-3,q)^k);
  if(n!=[(Q-sign)/3,(Q-2+sign)/2,(Q-6-sign)/6] || low,error("two-torsion distribution"));
  print("[q,k,3-cycle,transposition,identity,lower-degree 3-cycles when 3 divides k] = ",concat([q,k],concat(n,[low])))
};

\\ Count primitive reduced positive forms directly, including boundary conventions.
\\ This independent class number calculation uses no class group algorithm.
cfo_reduced_count(D) = {
  if(!isfundamental(-D),error("expected a positive absolute fundamental discriminant"));
  my(total=0);
  for(a=1,sqrtint(D\3),
    forstep(b=-a+((-a-D)%2),a,2,
      my(numer=b^2+D);
      if(numer%(4*a),next);
      my(c=numer/(4*a));
      if(a>c || ((a==abs(b) || a==c) && b<0),next);
      if(gcd(gcd(a,b),c)==1,total++)
    )
  );
  return(total)
};

\\ Choose q to be a nonsquare at every previous discriminant prime.
cfo_coprime_examples(e,howMany,primeLimit,discLimit) = {
  my(used=1,rows=List());
  forprime(q=5,primeLimit,
    if(q%9!=5,next);
    my(primes=factor(used)[,1]);
    if(sum(i=1,#primes,kronecker(q,primes[i])!=-1),next);
    my(D=cfo_find_cyclic(q,e,discLimit));
    if(!D,next);
    if(gcd(D,used)!=1 || valuation(cfo_reduced_count(D),3)!=e,error("coprime example failed"));
    used*=D;listput(rows,[q,D]);
    if(#rows==howMany,return(Vec(rows)))
  );
  error("search bounds exhausted")
};
