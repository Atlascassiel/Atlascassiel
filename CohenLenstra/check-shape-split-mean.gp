\\ First-layer fixed spaces from quadratic orders of conductor 9 and 27.
\\ The known ordinary class number bounds the subgroup certified by the forms.
order_type(disc,h) = {
  my(g=quadclassunit(disc),one=Qfb(1,disc%2,((disc%2)^2-disc)/4),forms=List(),type=List());
  if(g[1]!=h,error("order class number ",[disc,g[1],h]));
  for(j=1,#g[2],
    my(o=g[2][j],k=valuation(o,3));if(!k,next);
    my(f=qfbred(qfbpow(g[3][j],o/3^k)));
    if(qfbred(qfbpow(f,3^k))!=one,error("form order ",disc));
    listput(forms,qfbred(qfbpow(f,3^(k-1))));listput(type,3^k));
  if(prod(j=1,#type,type[j])!=3^valuation(h,3),error("3-primary order ",disc));
  for(i=1,3^#forms-1,my(t=i,f=one);
    for(j=1,#forms,f=qfbcomp(f,qfbpow(forms[j],t%3));t=t\3);
    if(qfbred(f)==one,error("dependent 3-torsion ",[disc,i])));
  vecsort(Vec(type),,4)
};

check_fixed(limit) = {
  my(cnt=[0,0],weight=[0,0],fixed=[0,0],totaljump=0,weightedjump=0,deep=0);
  my(slice=matrix(2,3),seen=Map(),pair=[],examples=Map());
  for(t=5,limit,my(D=-t);if(!isfundamental(D),next);
    my(h=qfbclassno(D),A=order_type(D,h),T=3^#A,s=1+(kronecker(D,3)==1));
    cnt[s]++;weight[s]+=T;
    if(s==1,fixed[s]+=T;next);
    my(B=order_type(81*D,6*h),U=3^#B);
    if(U!=T && U!=3*T,error("inertia relation ",D));
    fixed[s]+=U;
    if(U==3*T,totaljump++;weightedjump+=T);
    if(t<=12000,
      my(C=order_type(729*D,18*h));deep++;if(#C!=#B,error("level two fixed space ",D)));
    if(D==-23 || D==-59,if(B!=[9],error("split sextic control ",D)));
    if(valuation(h,3)==2,
      slice[#A,#B]++;
      if(!mapisdefined(examples,[#A,#B]),mapput(examples,[#A,#B],[D,A,B]));
      my(key=[h,B],prev);
      if(!#pair && mapisdefined(seen,key,&prev) && prev[2]!=A,pair=[prev,[D,A,B],h]);
      if(!mapisdefined(seen,key),mapput(seen,key,[D,A,B]))));
  if(fixed[2]!=weight[2]+2*weightedjump,error("weighted splitting identity"));
  print("bound, nonsplit/split counts, base torsion sums, fixed-space sums ",[limit,cnt,weight,fixed]);
  print("split extra dimension, weighted extra dimension, also verified at level two ",[totaljump,weightedjump,deep]);
  print("split order-nine fields: rows C9,C3^2; columns fixed dimensions 1,2,3 ",slice);
  print("examples by base and fixed ranks ",Mat(examples));print("same split coinvariants and ordinary h ",pair);
  if(limit>=10000 && !#pair,error("missing opposite types with same split coinvariants"));
  foreach([-1967,-3896],D,
    my(h=qfbclassno(D),layers=vector(4,n,order_type(3^(2*n+2)*D,2*3^n*h)));
    if(h!=36 || layers!=vector(4,n,[3^(n+1),3]),error("split tower shape ",D));
    print("split collision at levels 1 to 4 ",[D,layers]));
  print("PASS split fixed-space calculation")
};
iferr(check_fixed(200000),err,print("FAIL ",err);quit(1));
