\\ From this directory run gp -s 180M -qf check-cubic-conductor-law.gp </dev/null.
\\ Each imported file also runs its existing regression checks.
read("check-odd-power-profiles.gp");
read("check-critical-torsion-norms.gp");

conductor_trace_rows(X,Y) = {
  my(rows=List(), corecomparisons=0);
  for(y=1,Y,for(a=2,sqrtint((2*X)\3),
    my(H=4*a^3,L=H-2*X*y^2,U=H-X*y^2-1);
    if(U<1,next);
    my(lo=if(L<=1,1,sqrtint(L-1)+1));
    for(x=lo,sqrtint(U),
      if((H-x^2)%(y^2),next);
      my(d=(H-x^2)/(y^2));
      if(!isfundamental(-d),next);
      my(b=odd_trace_mark(d,a,x,y,3));
      if(4*a^2<d,
        my(r=gcd(a,y), admissible=issquarefree(r) && gcd(a/r,r)==1 && gcd(y/r,r)==1 && x%(r^2)==0);
        if(admissible != (b>0),error("local candidate and ideal test disagree ",[d,a,x,y]));
        corecomparisons++
      );
      if(b,listput(rows,[d,a,b,y]))
    )
  ));
  my(sorted=Set(Vec(rows)));
  if(#sorted!=#rows,error("one trace appeared twice"));
  return([sorted,corecomparisons])
};

conductor_form_rows(X,Y) = {
  my(rows=List(), all=0);
  for(d=X+1,2*X,
    if(!isfundamental(-d),next);
    my(nodes=inverse_orbits(d), cyclic=quadclassunit(-d)[2], m=0);
    for(i=2,#nodes,
      my(a=nodes[i][1],b=nodes[i][2], Q=Qfb(a,b,(b^2+d)/(4*a)));
      if(qfbpow(Q,3)!=qfbpow(Q,0),next);
      m++;
      my(P=odd_power(d,nodes[i],3,1),y=gcd(a,d)*P[3]);
      if(P[1]!=1 || y<=0,error("bad reduced power coordinate"));
      if(y<=Y,listput(rows,[d,a,b,y]))
    );
    if(1+2*m!=prod(i=1,#cyclic,gcd(cyclic[i],3)),error("incorrect number of lines ",d));
    all+=m
  );
  return([Set(Vec(rows)),all])
};

compare_conductor_rows(X,Y) = {
  my(T=conductor_trace_rows(X,Y), F=conductor_form_rows(X,Y));
  if(T[1]!=F[1],error("trace and form rows differ ",[X,Y]));
  my(rows=T[1], byy=vector(Y), ram=0, two=0, fields=Set(vector(#rows,i,rows[i][1])));
  for(i=1,#rows,
    my(row=rows[i],r=gcd(row[1],row[2]));
    byy[row[4]]++;
    if(r>1,ram++);if(r%2==0,two++)
  );
  print("fields X,Y,matched marks,distinct fields,all lines,local comparisons,ramified,even ramified,by y ",
        [X,Y,#rows,#fields,F[2],T[2],ram,two,byy]);
  if(#rows==F[2],
    my(small=select(row -> row[2]^8 <= row[1]^3, rows));
    my(smallfields=Set(vector(#small,i,small[i][1])));
    print("fieldwise a^8<=d^3 X,lines,fields ",[X,#small,#smallfields])
  )
};

conductor_integral() = {
  my(I=intnum(t=0,1,1/(sqrt(1-t^2/2)+sqrt(1-t^2)))/sqrt(2)
       +intnum(t=0,1,t^2/(1-t^2/2)^(3/2))/(2*sqrt(2)));
  if(abs(I-Pi*(sqrt(2)-1)/2)>1e-16,error("archimedean integral differs ",I));
  print("full-family norm coefficient ",I/zeta(2)^2)
};

compare_conductor_rows(4000,8);
compare_conductor_rows(12000,12);
compare_conductor_rows(30000,16);
conductor_integral();
print("PASS cubic conductor law arithmetic and field tests");
