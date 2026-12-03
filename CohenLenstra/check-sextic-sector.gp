\\ Count every represented negative fundamental discriminant in the stated cone.
\\ In the expanded family v is absorbed into the two positive integer sides.
sector_census(limit, certify) = {
  my(fields=Map(),raw=0,representations=0);
  my(y=sqrtnint((729*limit)\264,6));
  for(m=3,y,for(n=1,m\3,for(s=n,(12*n)\5,
    my(a=m^3,b=n^3,u=s^3, f=(a-b-u)^2-4*b*u, d=3*f);
    if(729*f<88*m^6 || f!=s^6-2*(m^3+n^3)*s^3+(m^3-n^3)^2,error("height or sextic"));
    if(d>limit,next);
    raw++;
    if(!isfundamental(-d),next);
    representations++;
    my(c=m+n, e=m^2+m*n+n^2, A=s^2+c*s+e, B=s^3+2*c*s^2+2*e*s+c*e);
    my(form=Qfb(3*A,3*B,A^2));
    if(f!=4*A^3-3*B^2 || f<=4*A || gcd(A,B)!=1 || A%3==0 ||
       component(qfbred(form),1)==1 || component(qfbred(qfbpow(form,3)),1)!=1,
       error("explicit class of order three ",[m,n,s,-d]));
    if(!mapisdefined(fields,d),mapput(fields,d,[m,n,s])))));
  print("cutoff ",limit," coefficient triples ",raw," fundamental triples ",representations," verified order-three fields ",#fields);
  if(certify,
    my(hist=Map(),first=Map(),marks=0,excess=0,zero=0);
    foreach(Vec(fields),d,
      my(k=bnfinit(quadpoly(-d),1));
      if(!bnfcertify(k),error("class group certificate ",d));
      my(r=sum(j=1,#k.cyc,k.cyc[j]%3==0),t=3^r);
      if(!mapisdefined(first,r),mapput(first,r,[-d,mapget(fields,d),k.cyc]));
      mapput(hist,r,1+if(mapisdefined(hist,r),mapget(hist,r),0));
      marks+=t-1; zero+=(r==0); if(r>=2,excess+=t-3));
    if(2*zero!=2*#fields-marks+excess,error("rank identity"));
    print("certified ranks ",Mat(hist)," marks ",marks," excess ",excess," witnesses ",Mat(first)))
};

sector_census(2^20,1);
sector_census(2^26,1);
sector_census(2^32,0);
sector_census(2^38,0);

principal_mark_census(top) = {
  my(total=0,principal=0,even=0,seen=Map(),branches=[0,0]);
  for(A=1,top,for(B=0,sqrtint((4*A^3-2)\3),
    my(f=4*A^3-3*B^2,d=3*f);
    if(f<=1 || !isfundamental(-d),next);
    total++; even+=(d%2==0); mapput(seen,d,1);
    my(q=Qfb(3*A,3*B,A^2),actual=component(qfbred(q),1)==1);
    if(component(qfbred(qfbpow(q,3)),1)!=1,error("class cube ",[A,B]));
    if(actual!=(abs(f-3*A)==1),error("principal criterion ",[A,B,f]));
    if(actual,
      principal++;
      my(e=f-3*A,k=sqrtint((A-e)\3));
      if(A!=3*k^2+e || B!=k*(2*A+e) || f!=9*k^2+4*e,error("exceptional parameter"));
      branches[if(e==1,2,1)]++)));
  if(!branches[1] || !branches[2],error("both signs required"));
  print("unrestricted A through ",top," representations ",total," distinct fields ",#seen,
        " even discriminant representations ",even," principal by sign ",branches," exact order three ",total-principal)
};

principal_mark_census(150);

principal_sequences(top,primecut) = {
  foreach([-1,1],e,
    my(count=0,odd=0,even=0);
    for(k=1,top,
      my(f=9*k^2+4*e,d=-3*f,A=3*k^2+e,B=k*(2*A+e));
      if(4*A^3-3*B^2!=f,error("parametrization"));
      my(at2=k%2 || k%4==if(e==1,2,0));
      my(valid=at2 && issquarefree(if(k%2,f,f\4)));
      if(valid!=isfundamental(d),error("local tests ",[k,e]));
      if(valid,count++;if(k%2,odd++,even++)));
    my(upper=3/4);
    forprime(p=5,primecut,if(e==-1 || p%4==1,upper*=1-2/p^2));
    print("principal sequence sign ",e," parameters ",top," fundamental ",count,
          " odd and even ",[odd,even]," density bounds in ten-millionths ",
          [floor(10^7*upper*(1-2/primecut)),ceil(10^7*upper)]))
};

principal_sequences(100000,10000);

represented_count(limit) = {
  my(fields=Map(),nonprincipal=Map(),lines=Map(),raw=0,good=0,marked=0);
  my(top=sqrtnint(limit^2,3));
  for(A=1,top,
    my(v=12*A^3,lo=if(v<=limit,0,1+sqrtint((v-limit-1)\9)),hi=sqrtint((v-1)\9));
    for(B=lo,hi,
      my(f=4*A^3-3*B^2,d=3*f);
      if(d<=0 || d>limit,error("boundary ",[limit,A,B,d]));
      raw++;
      if(f<=1 || !isfundamental(-d),next);
      good++;mapput(fields,d,1);
      if(abs(f-3*A)!=1,
        marked++;mapput(nonprincipal,d,1);
        my(q=Qfb(3*A,3*B,A^2),forward=Vec(qfbred(q)),backward=Vec(qfbred(qfbpow(q,-1))));
        if(component(qfbred(qfbpow(q,3)),1)!=1 || forward[1]==1,error("marked line"));
        my(key=Set([forward,backward])[1]);
        mapput(lines,d,setunion(if(mapisdefined(lines,d),mapget(lines,d),[]),[key])))));
  if(limit<=2^16,
    my(reverse=Map(),proper=Map(),ng=0,nm=0);
    for(B=0,sqrtint((4*top^3)\3),
      my(lo=1+sqrtnint((9*B^2)\12,3),hi=min(top,sqrtnint((limit+9*B^2)\12,3)));
      for(A=lo,hi,
        my(d=9*B^2-12*A^3);
        my(ok=if(d%4==1,issquarefree(-d),d%4==0 && (d/4)%4>=2 && issquarefree((-d)/4)));
        if(d>= -3 || !ok,next);
        ng++;mapput(reverse,-d,1);
        if(component(qfbred(Qfb(3*A,3*B,A^2)),1)!=1,nm++;mapput(proper,-d,1))));
    if(ng!=good || nm!=marked || Vec(reverse)!=Vec(fields) || Vec(proper)!=Vec(nonprincipal),
       error("reversed census and form reduction ",limit)));
  print("represented cutoff ",limit," raw ",raw," fundamental representations ",good,
        " distinct ",#fields," nonprincipal representations ",marked,
        " distinct with nonprincipal mark ",#nonprincipal);
  my(independent=0,complete=0,first=0,ranktwo=0,witness=[]);
  foreach(Vec(lines),d,
    my(l=mapget(lines,d));
    if(#l>=2,
      independent++;
      if(!first,first=d;witness=[l[1],l[2]]));
    if(limit<=2^16,
      my(k=bnfinit(quadpoly(-d),1));
      if(!bnfcertify(k),error("independent rank certificate ",d));
      my(r=sum(j=1,#k.cyc,k.cyc[j]%3==0),actual=(3^r-1)/2);
      if(#l>actual || r==0,error("line count ",d));
      ranktwo+=(r>=2); complete+=(#l==actual)));
  print("two independent bounded marks ",independent," first ",-first," witnesses ",witness);
  if(limit<=2^16,print("certified represented fields with rank at least two ",ranktwo,
        " fields with every three-torsion line represented ",complete," of ",#nonprincipal))
};

foreach([2^12,2^16,2^20,2^22],x,represented_count(x));

represented_constant(cut) = {
  my(density=5/12,area=gamma(1/6)*gamma(1/2)/(15*12^(1/3)*gamma(2/3)));
  forprime(p=5,cut,density*=1-2/p^2+1/p^3);
  forprime(p=5,13,
    my(bad=0);
    for(a=0,p^2-1,for(b=0,p^2-1,bad+=((4*a^3-3*b^2)%p^2==0)));
    if(bad!=2*p^2-p,error("local density ",p)));
  print("represented leading constant approximations ",[area*density*(1-2/cut),area*density])
};

represented_constant(10000);
