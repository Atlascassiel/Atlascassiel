\\ Run with gp -qf check-cubic-hessian.gp in this directory.
read("check-odd-power-profiles.gp");

hessian_rows(X) = {
  my(rows=List(),fields=List(),maxa=sqrtint((2*X)\3));
  for(a=2,maxa,
    for(A=1,sqrtint((4*a^3)\X),
      my(bound=sqrtint(a)+A\2+2);
      for(B=-bound,bound,
        if((B^2-a)%A,next);
        my(C=(B^2-a)/A);
        for(E=(B*C-a)\A-1,(B*C)\A+1,
          my(b=B*C-A*E,c=C^2-B*E,d=4*a*c-b^2);
          if(b<=0 || b>=a || c<=a || d<=X || d>2*X || !isfundamental(-d),next);
          my(J=2*a*B-A*b,r=gcd(a,d));
          if(J^2+d*A^2!=4*a^3 || gcd(A,B)!=r,error("Hessian covariants"));
          listput(rows,[d,a,b,A,abs(J),r]);
          listput(fields,d)
        )
      )
    )
  );
  if(#Set(Vec(rows))!=#rows,error("repeated coefficient representative"));
  return(Set(Vec(rows)))
};

verify_hessian(X) = {
  my(S=hessian_rows(X),classes=List(),byfield=Map(),central=Map(),allfields=0);
  my(rawsq=0,common=0,cusp=0,phase=vector(4),example=[],pairs=0,rank2=0,miss=0,removed=0);
  for(i=1,#S,
    my(d=S[i][1],a=S[i][2],A=S[i][4],J=S[i][5],r=S[i][6],old=0,z=J^2/(4*a^3));
    rawsq+=issquarefree(A);common+=(r>1);
    if(r>1 && !#example,example=S[i]);
    phase[1+min(3,floor(4*z))]++;
    if(mapisdefined(byfield,d,&old),mapput(byfield,d,old+1),mapput(byfield,d,1));
    \\ Deliberately use T=1 here to exercise exclusions in small samples.
    if(d>4*a^2,cusp++;removed++;next);
    if(mapisdefined(central,d,&old),mapput(central,d,old+1),mapput(central,d,1))
  );
  for(d=X+1,2*X,
    if(!isfundamental(-d),next);
    allfields++;
    my(nodes=inverse_orbits(d),distinct=0,kept=0,cl=quadclassunit(-d)[2]);
    my(expected=(prod(i=1,#cl,gcd(3,cl[i]))-1)/2);
    if(mapisdefined(byfield,d,&distinct)==0,distinct=0);
    if(mapisdefined(central,d,&kept)==0,kept=0);
    if(distinct!=expected,error("class group multiplicity ",[d,distinct,expected]));
    pairs+=distinct*(distinct-1)/2;
    if(distinct>=2,rank2++;if(kept<2,miss++;if(distinct-kept<3,error("rank gap"))));
    for(i=2,#nodes,
      my(a=nodes[i][1],b=nodes[i][2],c=(b^2+d)/(4*a));
      if(component(qfbpow(Qfb(a,b,c),3),1)!=1,next);
      my(P=odd_power(d,nodes[i],3,1),r=gcd(a,d),y=r*P[3],x);
      if(P[1]!=1 || !y || !issquare(4*a^3-d*y^2,&x),error("ideal cube"));
      listput(classes,[d,a,b,y,x,r])
    )
  );
  if(S!=Set(Vec(classes)) || #S!=#classes || 3*miss>removed,error("independent lists or rank cutoff"));
  print("Hessian window X,fields,lines,field pairs,rank>=2,miss T=1,removed,r>1,squarefree A,phase bins,example ",
        [X,allfields,#S,pairs,rank2,miss,cusp,common,rawsq,phase,example]);
  return([allfields,#S,pairs,rank2,common,rawsq])
};

test_hessian() = {
  my(t=vector(6));
  for(i=1,5,t+=verify_hessian([16,2000,4000,12000,24000][i]));
  if(!t[3] || !t[5],error("missing collision or ramification"));
  print("Hessian pooled ",t);
  print("PASS independent cubic Hessian and ideal class lists")
};
test_hessian();
