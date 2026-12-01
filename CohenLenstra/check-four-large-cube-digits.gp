\\ Run from this directory with gp -qf check-four-large-cube-digits.gp.
read("check-conductor-one-pair-family.gp");

four_rows(s,v) = {
  my(p=pair_forms(s,v));
  return([[p[1],p[3],1],[p[2],p[4],1],
    [48*s^2+340*s*v+75*v^2,3108*s^3+1018*s^2*v+3753*s*v^2+9965*v^3,253],
    [24*s^2+14*s*v+95*v^2,600*s^3-4*s^2*v-626*s*v^2-2580*v^3,46]])
};

following_digit(K,d,Q,z,c) = {
  my(row=Vec(Q),a=row[1],b=abs(row[2]),r=gcd(a,d),e=d%2);
  my(I=idealhnf(K,a,'y+(b-e)/2),P=idealpow(K,I,3)/r,n=idealnorm(K,P));
  if(n!=a^3/r^2 || P[2,2]!=1,error("wrong primitive integral cube"));
  my(second=lift(nfbasistoalg(K,P[,2])),sgn=polcoef(second,1));
  my(B=(2*sgn*polcoef(second,0)+e)%(2*n),cf=contfrac(B/(2*n)));
  if(abs(sgn)!=1 || (B^2+d)%(4*n),error("primitive basis"));
  my(p0=0,p=1,q0=1,q=0);
  for(i=1,#cf-1,
    my(pn=cf[i]*p+p0,qn=cf[i]*q+q0,u=B*qn-2*n*pn);
    if(u^2+d*qn^2==4*n,
      if(abs(u)*r!=abs(z) || qn*r!=c,error("cube generator and polynomial certificate disagree"));
      my(h=cf[i+1],w=2*a^3/(c*abs(z)));
      if(w-h<0 || w-h>=2,error("digit and reciprocal error disagree"));
      return(h)
    );
    p0=p;p=pn;q0=q;q=qn
  );
  error("principal cube undetected")
};

find_large_plane(alpha,T) = {
  forstep(v=101,40001,2,
    my(s=2*floor(alpha*v/2));
    if(gcd(s,v)!=1,next);
    my(d=pair_forms(s,v)[5],rows=four_rows(s,v));
    if(d<=4*vecmax(vector(4,i,rows[i][1]))^2,next);
    if(sum(i=1,4,(2*rows[i][1]^3-2*rows[i][3]*abs(rows[i][2]))^2
                  > T^2*d*(rows[i][3]*rows[i][2])^2)!=4,next);
    if(!isfundamental(-d),next);
    my(f=qfbred(Qfb(rows[1][1],rows[1][2],rows[1][1]^2)),
       g=qfbred(Qfb(rows[2][1],rows[2][2],rows[2][1]^2)));
    my(qs=[f,g,qfbcomp(f,g),qfbcomp(f,qfbpow(g,-1))]);
    if(#Set(vector(4,i,folded_label(qs[i])))!=4,error("not four distinct lines"));
    my(K=nfinit('y^2-'y+(1+d)/4),h=vector(4));
    for(i=1,4,
      my(H=rows[i][1],z=rows[i][2],c=rows[i][3]);
      if(z^2+d*c^2!=4*H^3 || component(qs[i],1)!=H || component(qfbpow(qs[i],3),1)!=1,
         error("wrong ideal class or generator norm"));
      h[i]=following_digit(K,d,qs[i],z,c);
      if(h[i]^2<=T^2*d,error("required four-digit cutoff failed"))
    );
    print("T, s, v, d, four following digits ",[T,s,v,d,h]);return(d)
  );
  error("no squarefree example in scan ",T)
};

run_large_planes() = {
  my(F=pair_forms(x,1)[5],rows=four_rows(x,1),lo=3,hi=13/4);
  if(subst(F,x,lo)<=0 || subst(F,x,hi)>=0 || polsturm(F,[lo,hi])!=1 || !polisirreducible(F),
     error("sextic root certificate"));
  for(i=1,4,if(gcd(F,rows[i][1]*rows[i][2])!=1,error("nonzero endpoint factors")));
  for(i=1,4,for(j=i+1,4,if(gcd(F,rows[i][1]-rows[j][1])!=1,
    error("two least norms equal at the endpoint"))));
  my(root=polrootsreal(F,[lo,hi])[1]);
  print("simple root in [3,13/4], F(3), F(13/4) ",[subst(F,x,lo),subst(F,x,hi)]);
  my(ds=vector(4,i,find_large_plane(root,2^(i+2))));
  if(#Set(ds)!=4,error("expected four different example fields"));
  print("PASS same-field independent classes, four polynomial generators and four actual digits")
};

iferr(run_large_planes(),err,print("FAILED ",err);quit(1));
quit(0);
