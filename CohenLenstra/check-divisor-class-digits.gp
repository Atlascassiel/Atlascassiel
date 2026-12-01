\\ Exact divisor moments and class-number residues in the four-cubic family.
divisor_digits(d) = {
  my(A=0,B=0,u=0,v=0,mom=vector(5),res=0,third=0);
  forstep(b=1,sqrtint(d-1),2,
    my(m=(d-b^2)/4,z=m/3^valuation(m,3));
    A+=sigma(m);B+=sigma(m,3);u+=sigma(z);v+=sigma(z,3);
    my(ds=divisors(m),w=0);
    foreach(ds,l,
      w+=kronecker(-3,l);
      for(j=1,5,mom[j]+=binomial(l,j)));
    res+=w;if(b%3==0,third+=w));
  my(newton=mom*[1,-3,6,-9,9]~);
  if(2*third!=res || (newton-res)%27 || (4*v-3*u-res)%27 ||
     (4*(B-3*A)-res)%27,error("universal digit or trace symmetry ",d));
  if(res%9==0 && ((B-3*A-res)%27 || (mom[1]-3*mom[2]+6*mom[3])%9),
    error("order-nine decoder ",d));
  [res,A%27,B%27,apply(t->t%27,mom)]
};

large_symmetry(d,known) = {
  my(s=0,third=0,A=0,B=0);
  forstep(b=1,sqrtint(d-1),2,
    my(f=factor((d-b^2)/4),w=1,x=1,y=1);
    for(j=1,matsize(f)[1],
      my(p=f[j,1],e=f[j,2]);
      if(p%3==1,w*=e+1,if(p%3==2 && e%2,w=0));
      x*=sum(k=0,e,p^k);y*=sum(k=0,e,p^(3*k)));
    A=(A+x)%27;B=(B+y)%27;s+=w;
    if(b%3==0,third+=w));
  if(s!=known || 2*third!=s || A%9 || (B-s)%27,error("selected family residue ",d));
  print("half-trace and two divisor sums [d,S/2,A mod 27,B mod 27,S mod 27] ",
    [d,third,A,B,s%27])
};

local_char(p,a) = kronecker(a,p);

precision_check() = {
  my(cases=0,points=0);
  forprime(p=3,43,
    for(k=1,6,
      my(r=(p-1)/2,n=(k-1)*(p-1)+r,m=p^k);
      my(row=vector(p,i,local_char(p,i-1)),c=vector(n+1));
      for(j=0,n+p,
        if(j<=n,c[j+1]=row[1],if(row[1]%m,error("Newton tail ",[p,k,j])));
        row=vector(p,i,row[1+i%p]-row[i]));
      if((c[n+1]-(-p)^(k-1)*r!)%m,error("leading coefficient ",[p,k]));
      for(t=0,2*n+p,
        my(value=sum(j=0,min(t,n),binomial(t,j)*c[j+1]));
        if((value-local_char(p,t))%m,error("Newton polynomial ",[p,k,t]));points++);
      cases++));
  print("PASS optimal-degree coefficients and polynomial values ",[cases,points])
};

run_digits() = {
  my(all=0,fields=0,slice=0,seen=Map(),higher=0,control=0);
  forstep(d=13,5000,24,
    my(x=divisor_digits(d),s=x[1]);all++;
    if(!issquarefree(d),next);
    if(2*s!=qfbclassno(-3*d) || s!=sum(j=1,d\3,kronecker(d,j)),error("class number ",d));
    my(factors=quadclassunit(-3*d)[2],r=sum(i=1,#factors,factors[i]%3==0));
    if(x[2]%3^min(r,3),error("mirror rank bound ",d));
    if(r>=2,higher++;if((s-x[3])%27,error("single cube sum ",d)));
    if(!control && s%9==0 && (s-x[3])%27,control=[d,factors,x]);
    if(s%9==0,slice++;if(!mapisdefined(seen,s%27),mapput(seen,s%27,[d,x])));
    fields++);
  print("PASS trace symmetry, squarefree class numbers, nine-divisible ",[all,fields,slice]);
  print("PASS cube sum on rank at least two ",higher,", rank-one control ",control);
  foreach(Vec(seen),j,print("small residue ",j," ",mapget(seen,j)));
  foreach([[91837,234],[306688933,7992]],sample,
    my(x=divisor_digits(sample[1]));
    if(x[1]!=sample[2],error("certified family example ",sample));
    print("family d, [S,A mod 27,B mod 27,M1..M5 mod 27] ",[sample[1],x]));
  foreach([[275511,234],[920066799,7992],[137772586479,177120],
    [359883708591,233280],[541743545631,249336],[1074640839231,249462]],s,
    large_symmetry(s[1]/3,s[2]));
  precision_check();
  print("PASS divisor class digits")
};
iferr(run_digits(),err,print("FAIL ",err);quit(1));
