\\ Run in this directory with gp -s 180M -qf check-odd-conductor-fields.gp.
read("check-odd-power-profiles.gp");
read("check-critical-torsion-norms.gp");

odd_conductor_fields(X,k,A,Y) = {
  my(e=(k-1)/2,smallest=factor(k)[1,1],traces=List(),forms=List());
  my(checked=0,lower=0,ram=0,evenram=0,examples=[]);
  for(a=2,min(A,sqrtint((2*X)\3)),
    my(H=4*a^k);
    if(H<=X,next);
    for(x=1,sqrtint(H-X-1),
      my(diff=H-x^2,t=core(diff),d=if(t%4==3,t,4*t),y);
      if(d<=X || d>2*X || !issquare(diff/d,&y) || denominator(y)!=1 || y>Y,next);
      my(b=odd_trace_mark(d,a,x,y,k),r=gcd(a,y));
      if(4*a^2<d,
        my(accept=issquarefree(r) && gcd(a/r,r)==1 && y%(r^e)==0
                  && gcd(y/(r^e),r)==1 && x%(r^(e+1))==0);
        if(accept!=(b>0),error("local trace criterion ",[d,k,a,x,y,r]));
        checked++
      );
      if(!b,next);
      my(Q=Qfb(a,b,(b^2+d)/(4*a)));
      if(!exact_order(Q,k),
        if(4*a^(k/smallest)<d,error("proper order in exact core"));
        lower++;next
      );
      listput(traces,[d,a,b,y]);
      if(r>1,
        ram++;if(r%2==0,evenram++);
        if(!#examples,examples=[d,a,b,x,y,r])
      )
    )
  );
  for(d=X+1,2*X,
    if(!isfundamental(-d),next);
    for(a=2,min(A,sqrtint(d\3)),for(b=1,a-1,
      if((b^2+d)%(4*a) || b^2+d<=4*a^2,next);
      my(Q=Qfb(a,b,(b^2+d)/(4*a)));
      if(!exact_order(Q,k),next);
      my(P=odd_power(d,[a,b],k,1),y=gcd(a,d)^e*P[3]);
      if(P[1]!=1 || y<=0,error("bad form power"));
      if(y<=Y,listput(forms,[d,a,b,y]))
    ))
  );
  my(S=Set(Vec(traces)),F=Set(Vec(forms)));
  if(S!=F || #S!=#traces || #F!=#forms,error("trace/form mismatch ",[k,X]));
  print("odd field census X,k,A,Y,lines,fields,local comparisons,proper orders,ramified,even ramified,example ",
        [X,k,A,Y,#S,#Set(vector(#S,i,S[i][1])),checked,lower,ram,evenram,examples]);
  return([#S,checked,ram,evenram,lower])
};

odd_conductor_all() = {
  my(t=vector(5));
  t+=odd_conductor_fields(4000,5,24,64);
  t+=odd_conductor_fields(12000,5,24,64);
  t+=odd_conductor_fields(4000,7,10,96);
  t+=odd_conductor_fields(4000,9,7,128);
  t+=odd_conductor_fields(12000,9,7,128);
  t+=odd_conductor_fields(12000,15,4,512);
  t+=odd_conductor_fields(120,9,6,500);
  t+=odd_conductor_fields(120,15,3,6000);
  if(!t[3] || !t[4] || !t[5],error("missing ramified or proper-order example"));
  print("pooled exact odd fields ",t);
  print("PASS odd conductor field tests")
};
odd_conductor_all();
