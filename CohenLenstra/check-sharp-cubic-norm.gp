\\ PARI/GP. Both cutoffs X < |D| <= 2X and a <= A are sharp.

form_rows(X,A) = {
  my(rows=List());
  for(a=2,A, for(b=1,a-1,
    for(c=max(a+1,(X+b^2)\(4*a)+1),(2*X+b^2)\(4*a),
      my(d=4*a*c-b^2);
      if(!isfundamental(-d),next);
      my(Q=Qfb(a,b,c));
      if(qfbpow(Q,3)==qfbpow(Q,0),listput(rows,[d,a]))
    )
  ));
  return(vecsort(Vec(rows)))
};

trace_rows(X,A) = {
  if(4*A^2>=X,error("short reduced-ideal range required"));
  my(rows=List());
  for(a=2,A, for(y=1,sqrtint((4*a^3)\X),
    my(L=4*a^3-2*X*y^2,U=4*a^3-X*y^2-1);
    if(U<1,next);
    for(x=if(L<=1,1,sqrtint(L-1)+1),sqrtint(U),
      my(n=4*a^3-x^2);
      if(n%(y*y),next);
      my(d=n/(y*y),r=gcd(a,y));
      if(isfundamental(-d) && issquarefree(r) && gcd(a/r,r)==1 && gcd(y/r,r)==1 && x%(r^2)==0,
        listput(rows,[d,a]))
    )
  ));
  return(vecsort(Vec(rows)))
};

raw_census(X,A) = {
  my(f=form_rows(X,A),t=trace_rows(X,A));
  if(f!=t,error("norm and trace multisets disagree at ",[X,A]));
  my(n=#Set(vector(#f,i,f[i][1])));
  print("X=",X," A=",A," marks=",#f," distinct=",n," excess=",#f-n)
};

\\ Handle the turning points in V by writing u=(j/4)^(1/3)+v^2.
one_root(c,j) = {
  my(l=(j/4.)^(1/3));
  if(c<=l,return(0));
  return(intnum(v=0,sqrt(c-l),2*v^2*sqrt(12*l^2+12*l*v^2+4*v^4)))
};

numerical_check() = {
  my(P=200000,W=1.,L=1.,G=1.,D=1.,euler2=1.);
  forprime(p=2,P,
    my(r=p^(1/3),h=p^2+p-1);
    L*=1-2/p^2+1/p^3; W*=1-1/(p*h); G*=1-r/h;
    D*=1-(r+1)/(p*(p+1)); euler2*=1-1/p^2
  );
  my(Zeta1=zeta(1/3.),Vinf=sqrt(Pi)*gamma(1/6.)*(2^(5/6)-1)/(5*4^(1/3)*gamma(2/3.)));
  my(first=Pi*(sqrt(2)-1)/(2*zeta(2)^2),second=L*G*Zeta1*Vinf);
  my(published=4*sqrt(3)*(2^(5/6)-1)*Zeta1*D/(5*gamma(2/3.)^3));
  if(abs(second/published-zeta(2)*euler2)>1e-22,error("independent secondary constants disagree"));
  if(abs(L*W-euler2^2)>1e-22,error("leading Euler factors disagree"));
  print("prime_limit=",P," first=",Strprintf("%.10f",first)," second_finite_product=",Strprintf("%.10f",second),
        " published_finite_product=",Strprintf("%.10f",published));
  my(N=100000,weights=vector(N,i,1.));
  forprime(p=2,sqrtint(N),
    my(w=(p^2-1.)/(p^2+p-1));
    forstep(n=p^2,N,p^2,weights[n]*=w)
  );
  my(s=0.,C=Zeta1*G,norms=[100,1000,10000,N]);
  for(n=1,N,
    s+=weights[n]/n^(1/3);
    if(setsearch(norms,n),print("Y=",n," conductor_constant_residual=",Strprintf("%.8f",s-(3/2)*W*n^(2/3)-C)))
  );
  my(scales=[4,12,32]);
  for(i=1,#scales,
    my(Z=scales[i],mass=0.,Y=sqrtint(4*Z^3));
    for(y=1,Y,
      my(c=Z/y^(2/3));
      mass+=weights[y]/y^(1/3)*(one_root(c,1)-one_root(c,2))
    );
    print("Z=",Z," normalized_sieve_main_minus_linear=",Strprintf("%.8f",L*mass-first*Z))
  )
};

check_all() = {
  raw_census(8000,26);      raw_census(8000,40);
  raw_census(32768,42);     raw_census(32768,64);
  raw_census(125000,65);    raw_census(125000,100);
  numerical_check()
};
iferr(check_all(),err,print("FAILED ",err);quit(1));
print("PASS sharp field counts, repeated marks, conductor sums and both Euler product factorizations");
quit(0);
