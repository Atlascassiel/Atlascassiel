\\ Run with gp -qf check-highest-torsion.gp. X is the positive radicand cutoff.
\\ A row [d,a,b] records the member with b>0 of one inverse pair of reduced forms.

has_order(Q,k,unit) = {
  if(qfbpow(Q,k)!=unit, return(0));
  my(primes=factor(k)[,1]);
  for(i=1,#primes, if(qfbpow(Q,k/primes[i])==unit, return(0)));
  return(1)
};

\\ Enumerate primitive reduced forms directly, then test their orders by composition.
direct_rows(X,k,B) = {
  my(rows=List());
  for(a=2,B, for(v=1,(a-1)\2,
    for(c=max(a+1,(X+v^2)\a+1),(2*X+v^2)\a,
      my(d=a*c-v^2);
      if(d%4!=2 || !issquarefree(d), next);
      if(has_order(Qfb(a,2*v,c),k,Qfb(1,0,d)), listput(rows,[d,a,2*v]))
    )
  ));
  return(Set(Vec(rows)))
};

\\ Independently generate all k-torsion from the invariant factors and generators.
group_rows(X,k,B,T) = {
  my(rows=List(), fields=0, isolated_higher_rank=[], double_example=[]);
  forstep(d=X+1+(2-X-1)%4,2*X,4,
    if(!issquarefree(d),next);
    fields++;
    my(info=quadclassunit(-4*d), orders=info[2], gens=info[3], unit=Qfb(1,0,d));
    my(elements=[unit], expected=0, exact=0, folded=List(), small=0, marked=0);
    for(i=1,#orders,
      my(n=gcd(orders[i],k), step=qfbpow(gens[i],orders[i]/n), old=elements);
      elements=vector(#old*n,j,qfbcomp(old[1+(j-1)%#old],qfbpow(step,(j-1)\#old)))
    );
    fordiv(k,j, expected+=moebius(k/j)*prod(i=1,#orders,gcd(j,orders[i])));
    for(i=1,#elements,
      my(Q=qfbred(elements[i]), coeff=Vec(Q));
      if(!has_order(Q,k,unit),next);
      exact++;
      if(coeff[2]>0,
        listput(folded,[coeff[1],coeff[2]]);
        if(coeff[1]<=B,small++;listput(rows,[d,coeff[1],coeff[2]]));
        if(d>coeff[1]^2*T^2,marked++)
      )
    );
    if(exact!=expected || 2*#folded!=exact,error("exact order or inversion at ",d));
    if(k==3 && exact>=8 && marked==1 && small==1 && !#isolated_higher_rank,
      isolated_higher_rank=[d,orders,vecsort(Vec(folded))]);
    if(k==3 && d==94022,double_example=[d,orders,vecsort(Vec(folded))])
  );
  my(result=Set(Vec(rows)));
  if(#result!=#rows,error("repeated group enumeration"));
  return([fields,result,isolated_higher_rank,double_example])
};

\\ Exact rational weight for the finite tests. The analytic theorem uses smooth weights.
height_weight(d,a,T) = {
  my(t=min(1,max(0,4*(d/(a*T)^2-1))));
  return(t^3*(10-15*t+6*t^2))
};

summarize(rows,T) = {
  my(i=1, marks=0, detected=0, pairs=0, total=0, best=0, example=[]);
  my(isolated=0, isolatedw=0, mixed=0);
  while(i<=#rows,
    my(d=rows[i][1], n=0, wide=0, sumw=0, high=0, norms=List());
    while(i<=#rows && rows[i][1]==d,
      my(a=rows[i][2], w=height_weight(d,a,T));
      wide++;
      if(w>0, n++; sumw+=w; high=max(high,w); listput(norms,a));
      i++
    );
    if(n==0,next);
    if(sumw<high || sumw-high>binomial(n,2), error("field collision inequality at ",d));
    if(high!=height_weight(d,norms[1],T),error("maximum is not at least norm"));
    marks+=n; detected++; pairs+=binomial(n,2); total+=sumw; best+=high;
    mixed+=n*(wide-1);
    if(wide==1,isolated++; isolatedw+=high);
    if(!#example && n>1, example=[d,Vec(norms)])
  );
  if(best-isolatedw>mixed || best<isolatedw,error("mixed-norm bound"));
  return([marks,detected,pairs,total,best,example,isolated,mixed])
};

census(X,k,T) = {
  my(B=max(sqrtint(floor(2*X/T^2)),sqrtnint(2^8*X^3,8)));
  my(direct=direct_rows(X,k,B), groups=group_rows(X,k,B,T));
  if(direct!=groups[2],error("two independent mark lists disagree at ",[X,k,T]));
  my(a=summarize(direct,T), b=summarize(direct,3*T/2));
  if(b[5]>a[5] || b[4]>a[4] || a[5]>a[4], error("nested weight inequality"));
  print("X=",X," k=",k," T=",T," fields=",groups[1]," marks=",a[1],
        " distinct=",a[2]," pairs=",a[3]," weighted_excess=",Strprintf("%.6f",a[4]-a[5]),
        " higher_distinct=",b[2]," higher_weight_ratio=",if(a[5],Strprintf("%.6f",b[5]/a[5]),"undefined"),
        " B=",B," isolated=",a[7]," mixed_pairs=",a[8]," repeated_example=",a[6]);
  if(k==3 && X==80000,
    if(!#groups[3] || !#groups[4],error("expected field examples are missing"));
    print("isolated_with_higher_rank [d,invariants,[a,b] forms] ",groups[3]);
    print("repeated_field [d,invariants,[a,b] forms] ",groups[4])
  )
};

check_all() = {
  census(5000,3,2);      census(20000,3,3);   census(80000,3,4);
  census(5000,5,3);      census(20000,5,5);   census(80000,5,9);
  census(20000,7,7);     census(20000,9,10)
};

iferr(check_all(),error_value,print("FAILED ",error_value);quit(1));
print("PASS direct forms, class-group generators, exact orders, collision weights and nested heights");
quit(0);
