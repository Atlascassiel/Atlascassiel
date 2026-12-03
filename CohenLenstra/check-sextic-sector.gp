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
