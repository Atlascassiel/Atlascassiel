\\ The marked form in quadratic orders of conductor p^(n+1).
identity_form(d) = Qfb(1,d%2,((d%2)^2-d)/4);
inertia_form(D,p,n) = {
  my(t=D%2,c=(t^2-D)/4,a=1+p*t+p^2*c,q=p^n);
  qfbred(Qfb(a,q*(2+p*t),q^2))
};

primary_basis(d,h,p) = {
  my(g=quadclassunit(d),one=identity_form(d),orders=List(),tops=List());
  if(g[1]!=h,error("ordinary class number ",[d,h,g[1]]));
  for(j=1,#g[2],my(o=g[2][j],e=valuation(o,p));if(!e,next);
    my(b=qfbred(qfbpow(g[3][j],o/p^e)),z=qfbred(qfbpow(b,p^(e-1))));
    if(qfbred(qfbpow(z,p))!=one,error("torsion order ",d));
    listput(orders,p^e);listput(tops,z));
  if(prod(j=1,#orders,orders[j])!=p^valuation(h,p),error("primary class number ",d));
  for(i=1,p^#tops-1,my(a=one,t=i);
    for(j=1,#tops,a=qfbcomp(a,qfbpow(tops[j],t%p));t=t\p);
    if(qfbred(a)==one,error("torsion independence ",d)));
  [Vec(orders),Vec(tops)]
};

is_multiple(d,p,data,q) = {
  my(top=vector(#data[1],j,if(data[1][j]>p,data[2][j],0)));
  top=select(z->z!=0,top);
  for(i=0,p^#top-1,my(a=identity_form(d),t=i);
    for(j=1,#top,a=qfbcomp(a,qfbpow(top[j],t%p));t=t\p);
    if(qfbred(a)==q,return(1)));
  0
};

show_order_nine_pair(D) = {
  my(d=81*D,g=quadclassunit(d),mark=inertia_form(D,3,1),lifted=0,powers);
  for(j=1,#g[2],my(o=g[2][j]);if(valuation(o,3)!=2,next);
    my(b=qfbred(qfbpow(g[3][j],o/9)));
    powers=vector(3,i,qfbred(qfbpow(b,3*(i-1))));
    for(i=1,2,if(powers[i+1]==mark,lifted=qfbred(qfbpow(b,i)))));
  if(!powers || (D==-3896)!=(lifted!=0),error("inertia comparison ",D));
  if(lifted!=0 && qfbred(qfbpow(lifted,3))!=mark,error("cube witness ",D));
  print("D, marked form, cube subgroup, cube root or zero ",[D,mark,powers,lifted])
};

census(p,limit) = {
  my(count=0,inside=0,slice=matrix(2,3),weighted=0,classes=0);
  for(t=5,limit,my(D=-t);if(!isfundamental(D) || kronecker(D,p)!=1,next);
    my(h=qfbclassno(D),d=p^4*D,mark=inertia_form(D,p,1),one=identity_form(d));
    if(mark==one || qfbred(qfbpow(mark,p))!=one,error("inertia has wrong order ",[D,p]));
    my(B=primary_basis(d,p*(p-1)*h,p),in_p=is_multiple(d,p,B,mark));
    my(A=primary_basis(D,h,p),r=#B[1]-1+in_p);
    if(r!=#A[1],error("predicted base rank ",[D,p,r,A,B,mark]));
    count++;inside+=in_p;classes+=p^r;if(!in_p,weighted+=p^r);
    if(valuation(h,p)==2,slice[r,#B[1]]++));
  print("p, bound, split count, mark in pB, base weight, weight outside pB, exact slice ",[p,limit,count,inside,classes,weighted,slice]);
  if(p==3 && limit==200000 && (count!=22804 || inside!=6395 || weighted!=21467 || slice!=[1438,589,0;0,104,5]),error("independent split census"))
};

check_cases() = {
  census(3,200000);census(5,20000);census(7,20000);
  foreach([-1967,-3896],D,show_order_nine_pair(D));
  foreach([[3,-23],[3,-1967],[3,-3896],[5,-11],[7,-19]],row,
    my(p=row[1],D=row[2]);if(kronecker(D,p)!=1,error("expected split ",row));
    for(n=1,4,my(d=p^(2*n+2)*D,q=inertia_form(D,p,n),one=identity_form(d));
      if(qfbred(qfbpow(q,p^n))!=one || qfbred(qfbpow(q,p^(n-1)))==one,error("higher layer mark ",[D,p,n]))));
  print("PASS explicit inertia forms and quadratic base ranks")
};
iferr(check_cases(),err,print("FAIL ",err);quit(1));
