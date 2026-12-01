\\ Run in the directory containing SexticNormCensus.tsv and SexticCubicMarks.tsv.
sextic(s,v) = (s^3-28*v^3)^2-108*v^6;
norm_weight(m) = sumdiv(m,l,kronecker(-3,l));

direct_norms(d) = {
  my(total=0,active=0,candidates=0);
  forstep(b=1,sqrtint(d-1),2,
    my(w=norm_weight((d-b^2)/4));
    if(w<0,error("negative Eisenstein norm weight"));
    total+=w; active+=(w>0); candidates++);
  [total,active,candidates]
};

unsigned_decimal(s) = {
  my(digits=Vecsmall(s));
  if(!#digits || vecmin(digits)<48 || vecmax(digits)>57,error("invalid TSV integer"));
  fromdigits(vector(#digits,i,digits[i]-48))
};

check_presentation(A,h,G) = {
  my(orders=G[2],gens=G[3],one=Qfb(1,1,(A+1)/4));
  if(G[1]!=h || prod(j=1,#orders,orders[j])!=h,error("candidate group order ",A));
  for(j=1,#orders,
    my(q=Vec(gens[j]));
    if(orders[j]<2 || q[1]<=0 || q[2]^2-4*q[1]*q[3]!=-A || gcd(q)!=1 ||
       qfbred(qfbpow(gens[j],orders[j]))!=one,
      error("invalid form or relation ",A)));
  foreach(Vec(factor(h)[,1]),p,
    my(base=List());
    for(j=1,#orders,if(orders[j]%p==0,listput(base,qfbpow(gens[j],orders[j]/p))));
    \\ One vector per projective line. Its first nonzero coordinate is one.
    for(pivot=1,#base,for(code=0,p^(#base-pivot)-1,
      my(k=code,c=base[pivot]);
      for(j=pivot+1,#base,c=qfbcomp(c,qfbpow(base[j],k%p));k=k\p);
      if(qfbred(c)==one,error("dependent form generators ",[A,p,pivot,code])))));
  select(x->x>1,apply(n->3^valuation(n,3),orders))
};

cubic_marks(A,h,G) = {
  my(ix=select(i->G[2][i]%3==0,[1..#G[2]]),r=#ix,orders=vector(r,j,3^valuation(G[2][ix[j]],3)));
  my(primary=prod(j=1,r,orders[j]),cofactor=h/primary,one=Qfb(1,1,(A+1)/4));
  my(basis=vector(r,j,qfbpow(G[3][ix[j]],cofactor)),coordinates=Map());
  forvec(v=vector(r,j,[0,orders[j]-1]),
    my(g=one);for(j=1,r,g=qfbcomp(g,qfbpow(basis[j],v[j])));
    mapput(coordinates,Vec(qfbred(g)),vector(r,j,v[j]%3)));
  if(#Vec(coordinates)!=primary,error("3-primary coordinate table ",A));
  my(chars=List(),depth=List());
  for(pivot=1,r,for(code=0,3^(r-pivot)-1,
    my(v=vector(r),k=code);v[pivot]=1;
    for(j=pivot+1,r,v[j]=k%3;k=k\3);
    listput(chars,v);
    listput(depth,vecmin(vector(r,j,if(v[j],valuation(orders[j],3),valuation(primary,3)+1))))));
  my(first=vector(#chars),left=#chars);
  forprime(q=2,1000,if(kronecker(-A,q)==1,
    my(g=qfbpow(qfbprimeform(-A,q),cofactor),c=mapget(coordinates,Vec(qfbred(g))));
    for(i=1,#chars,if(!first[i] && sum(j=1,r,c[j]*chars[i][j])%3,
      first[i]=q;left--));
    if(!left,break)));
  if(left || #chars!=(3^r-1)/2 || sum(i=1,#first,first[i]==2)!=3^(r-1) ||
     sum(i=1,#first,first[i]==5)!=3^(r-2),error("first-prime labels ",A));
  for(k=1,vecmax(Vec(depth)),
    my(js=select(i->depth[i]>=k,[1..#first]),rank=sum(j=1,r,3^k<=orders[j]));
    if(#js!=(3^rank-1)/2 || #Set(vector(#js,i,first[js[i]]))!=rank,
      error("cyclic lifting depth ",[A,k])));
  vector(#first,i,[first[i],depth[i]])
};

check_local(p) = {
  my(q=p^2,direct=vector(3),dirs=vector(3));
  for(s=0,q-1,for(v=0,q-1,
    my(d=sextic(s,v)); if(d%q,direct[2+kronecker(d,p)]++)));
  for(t=0,p-1,dirs[2+kronecker(sextic(t,1),p)]++);
  dirs[3]++;  \\ The projective point at infinity has value 1.
  my(pred=vector(3,i,dirs[i]*(p-1)*q));
  pred[2]=if(p==13,0,dirs[2]*p*(p-1)^2);
  if(pred!=direct,error("prime-square lifting disagrees ",[p,pred,direct]));
  print("p=",p," allowed counts (-,0,+) ",direct)
};

root_lower(q,scale) = sqrtnint((numerator(q)*scale^3)\denominator(q),3)/scale;

check_constants() = {
  my(W=10000,sf=1,mean=5/2);
  forprime(p=7,W,
    my(sign=vector(p,i,-1),total=1,roots=0);
    sign[1]=0;for(i=1,(p-1)\2,sign[1+(i*i)%p]=1);
    for(t=0,p-1,
      my(x=t^3%p,z=sign[1+((x-28)^2-108)%p]);
      total+=z;roots+=(z==0));
    my(den=p+1-if(p==13,roots,roots/p),ez=total/den,ez2=(p+1-roots)/den);
    sf*=if(p==13,1-1/p,1-1/p^2-roots*(p-1)/p^3);
    mean*=1+(p*kronecker(-3,p)*ez+ez2)/(p^2-1));
  my(scale=10^10,steps=2000,dt=7/(5*steps),lower=0,upper=0);
  for(i=0,steps,my(q=root_lower(1/sextic(1+i*dt,1),scale));
    if(i<steps,lower+=q*dt);if(i>0,upper+=(q+1/scale)*dt));
  my(diff=root_lower(2/3,scale)-root_lower(1/3,scale));
  my(lo=lower*(diff-1/scale)/2*8/900*sf*(1-7/W));
  my(hi=upper*(diff+1/scale)/2*8/900*sf);
  my(mlo=mean*(1-22/1000)/(2*355/113),mhi=mean/(1-22/1000)/(2*333/106));
  if(lo>=hi || mlo>=mhi,error("invalid comparison intervals"));
  print("C lower/upper rounded outward at 1e-9 ",[floor(10^9*lo),ceil(10^9*hi)]);
  print("mean S/sqrt(absD) lower/upper rounded outward at 1e-5 ",
    [floor(10^5*mlo),ceil(10^5*mhi)])
};

check_census() = {
  my(bound=10^15,fields=Map(),rows=readstr("SexticNormCensus.tsv"));
  my(vmax=sqrtnint((bound*5^6)\(3*sextic(12,5)),6));
  forstep(v=3,vmax,6,if(v%5,
    forstep(s=v,(12*v)\5,2,if(s%3 && (s+v)%5==0,
      my(d=sextic(s,v)); if(3*d>bound || !issquarefree(d),next);
      if(!isfundamental(-3*d),error("nonfundamental discriminant"));
      if(mapisdefined(fields,3*d),
        my(h=mapget(fields,3*d)); h[3]++; mapput(fields,3*d,h),
        mapput(fields,3*d,[s,v,1]))))));
  my(keys=Vec(fields),hist=vector(3),active=0,traces=0,small=0,types=Map(),markcounts=Map());
  my(tab=Strchr(9),markrows=List(),pair2=0,pair5=0,slice_pairs=0);
  listput(markrows,Str("absD",tab,"3_primary_factors",tab,"cubic_fields",tab,"first_prime_lift_count"));
  if(#rows!=#keys+1 || #keys!=46,error("incomplete census"));
  for(i=1,#keys,
    my(r=apply(unsigned_decimal,strsplit(rows[i+1],Strchr(9))),A=keys[i],d=A/3);
    if(#r!=8 || r[1]!=A || r[2..4]!=mapget(fields,A),error("parameter mismatch ",A));
    if(r[5]%9 || r[5]%27!=r[6],error("group digit ",A));
    my(G=quadclassunit(-A),type=check_presentation(A,2*r[5],G),num=0);
    if(#type<2 || ((type==[3,3]) != (r[6]!=0)),error("Sylow shape ",A));
    mapisdefined(types,type,&num);mapput(types,type,num+1);
    if(#type>=3 || type[1]>=729,print("example D=",-A," 3-Sylow ",type));
    my(marks=cubic_marks(A,2*r[5],G),c2=0,c5=0);
    my(labels=Set(marks),counts=vector(#labels,j,
      concat(labels[j],sum(k=1,#marks,marks[k]==labels[j]))));
    listput(markrows,Str(A,tab,type,tab,#marks,tab,counts));
    foreach(marks,m,
      num=0;mapisdefined(markcounts,m,&num);mapput(markcounts,m,num+1);
      c2+=(m[1]==2);c5+=(m[1]==5));
    pair2+=binomial(c2,2);pair5+=binomial(c5,2);
    if(r[6],slice_pairs+=binomial(c2,2));
    if(A<2*10^10,small++;if(qfbclassno(-A)!=2*r[5],error("BSGS class number ",A)));
    if(r[8]!=(sqrtint(d-1)+1)\2 || r[7]<1 || r[7]>r[8],error("trace counts ",A));
    if(i<=2 && direct_norms(d)!=[r[5],r[7],r[8]],error("direct norms ",A));
    hist[r[6]\9+1]++;active+=r[7];traces+=r[8]);
  if(hist!=[27,10,9] || active!=46288565 || traces!=162011941,error("census totals"));
  if(Vec(markrows)!=readstr("SexticCubicMarks.tsv"),error("per-field cubic mark table"));
  print("PASS fields ",#keys,", residues (0,9,18) ",hist,", active ",active,"/",traces);
  foreach(Vec(types),t,print("3-Sylow ",t," fields ",mapget(types,t)));
  foreach(Vec(markcounts),m,print("cubic [first inert prime, lift exponent] ",m,
    " count ",mapget(markcounts,m)));
  if([pair2,pair5,slice_pairs]!=[900,78,57],error("same-prime cubic pairs"));
  print("PASS unordered pairs first at 2, first at 5, first at 2 on exact order nine ",
    [pair2,pair5,slice_pairs]);
  print("PASS exact form presentations ",#keys,", additional qfbclassno checks ",small)
};

run_checks() = {
  my(k=0);
  forstep(d=13,5000,24,if(issquarefree(d),
    my(s=sum(m=1,d\3,kronecker(d,m)));
    if(s!=direct_norms(d)[1] || 2*s!=qfbclassno(-3*d),error("mirror sum ",d));k++));
  print("PASS direct character sums, Eisenstein weights and class numbers on ",k," fields");
  foreach([7,11,13,17,19],p,check_local(p));
  check_census();
  check_constants();
  print("PASS sextic character law checks")
};
run_checks();
