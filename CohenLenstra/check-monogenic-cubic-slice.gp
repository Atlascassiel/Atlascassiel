\\ Run with gp -qf check-monogenic-cubic-slice.gp.

test_monogenic_slice(K) = {
  my(marks=0,checks=0,rank_two=0,multiple=0,ds=Map(),first=[],higher=[],cubic_cases=0);
  for(k=2,K,for(e=1,(k-1)\3,
    if(5*e<=k || gcd(3,k*e)!=1 || (k+e)%2==0,next);
    my(d=3*k^4-6*k^2*e^2-e^4);
    if(!issquarefree(k*d),next);
    if(!isfundamental(-d),error("fundamental field"));
    my(b0=3*k^2+e^2,v=[k-e,k,k+e],w=[b0-6*k*e,b0,b0+6*k*e]);
    my(forms=vector(3,i,Qfb(v[i],w[i],3*k*v[i]^2)));
    for(i=1,3,if(w[i]^2+d!=12*k*v[i]^3,error("original norm")));
    my(L=qfbcomp(forms[1],qfbpow(forms[2],-1)),R=qfbcomp(forms[3],qfbpow(forms[2],-1)));
    my(a=k*(k-e),b=k^2-2*k*e-e^2,c=k^2-e^2,J=2*a*(e-k)-e*b);
    if([component(L,1),abs(component(L,2)),component(L,3)]!=[a,b,c],error("least form ",[k,e,L]));
    if(a<=1 || b<=0 || b>=a || c<=a || gcd(a,d)!=1,error("reduction or common part"));
    if(component(qfbcomp(L,R),1)!=1 || component(qfbpow(L,3),1)!=1,error("inverse classes"));
    if(J!=-(2*k^3-3*k^2*e-e^3) || J^2+d*e^2!=4*a^3,error("cube generator"));
    if(k<=30,
      my(P=vector(3,i,x^3-9*k*v[i]*x-3*k*w[i]));
      for(i=1,3,if(nfdisc(P[i])!=3^5*k^2*d,error("cubic field discriminant")));
      for(i=1,3,for(j=i+1,3,if(nfisisom(P[i],P[j]),error("isomorphic old cubic fields"))));
      cubic_cases++
    );
    if(k<=75,
      my(cyc=quadclassunit(-d)[2],rank=sum(i=1,#cyc,cyc[i]%3==0));
      if(rank<1,error("missing 3-torsion"));
      if(rank>1,rank_two++;if(!#higher,higher=[k,e,d,cyc]));
      checks++
    );
    my(n=0);if(mapisdefined(ds,d,&n),multiple++;mapput(ds,d,n+1),mapput(ds,d,1));
    if(!#first,first=[k,e,d,a,b,c,e]);
    marks++
  ));
  if(!marks || !checks || !cubic_cases,error("empty test"));
  print("monogenic slice K,marks,distinct fields,repeated parameters,full group checks,rank>=2,cubic triples,first,higher rank ",
    [K,marks,#Vec(ds),multiple,checks,rank_two,cubic_cases,first,higher]);
  print("PASS monogenic triples and maximal-order inverse lines")
};
test_monogenic_slice(500);

neighboring_lines_example() = {
  my(d=1794803,marks=List());
  for(a=2,sqrtint(d\3),for(b=1,a-1,
    if((b*b+d)%(4*a),next);
    my(c=(b*b+d)/(4*a));
    if(c<=a || component(qfbpow(Qfb(a,b,c),3),1)!=1,next);
    my(reps=0);
    for(A=1,sqrtint((4*a^3)\d),
      my(x);
      if(!issquare(4*a^3-d*A^2,&x),next);
      forstep(direction=-1,1,2,
        my(B=(A*b+direction*x)/(2*a));
        if(denominator(B)!=1,next);
        my(C=(B^2-a)/A,E=(B*C-b)/A);
        if(denominator(C)!=1 || denominator(E)!=1 || C^2-B*E!=c,next);
        listput(marks,[a,b,c,A]);reps++
      )
    );
    if(reps!=1,error("nonunique cubic",[a,b,c,reps]))
  ));
  if(#marks!=4 || !setsearch(Set(Vec(marks)),[609,313,777,8]),error("expected four lines"));
  print("four actual lines d=1794803, rows a,b,c,conductor ",Vec(marks));
  print("PASS complete rank-two cubic fiber")
};
neighboring_lines_example();
