\\ Certificates for the fixed ramification family at 3, 5, 7, 13 and 17.

ramified_h(D) = {
  if(D>=0 || !isfundamental(D),error("expected negative fundamental discriminant ",D));
  my(b=bnfinit(if(D%4==0,x^2-D/4,x^2-x+(1-D)/4),1));
  if(b.disc!=D || !bnfcertify(b) || b.no!=qfbclassno(D),error("class number ",D));
  if(prod(i=1,#b.cyc,b.cyc[i])!=b.no,error("invariant factors ",D));
  return([b.no,b.cyc])
}

run() = {
  my(ps=[3,5,7,13,17],Q=vecprod(ps),M=6*prod(i=1,#ps,ps[i]*(ps[i]+1))/8);
  my(seeds=[842063119,842063263,842063351],hs=[761536,893248,899680],g=0);
  if(Q!=23205 || M!=842063040,error("level calculation"));
  for(i=1,#seeds,
    my(q=seeds[i],D=-Q*q);
    if(!isprime(q) || q%4!=3 || q<=M+2,error("seed prime ",q));
    my(b=ramified_h(D));
    if(b[1]!=hs[i],error("seed class number ",D));g=gcd(g,b[1]);
    print("seed q=",q," D=",D," certified h=",b[1]," group=",b[2]," running gcd=",g)
  );
  if(g!=32,error("seed gcd"));
  for(i=1,5,
    my(r=[41,73,89,97,193][i],g=0,found=List());
    for(k=1,12000,
      my(D=-Q*r*k);
      if(!isfundamental(D),next);
      my(h=qfbclassno(D),g2=gcd(g,h));
      if(g2!=g,
        my(b=ramified_h(D));
        if(h!=b[1] || h%64,error("field content ",D));
        listput(found,[D,h]);g=g2;if(g==64,break)
      )
    );
    if(g!=64,error("finite search ",r));
    print("r=",r," certified witnesses=",Vec(found)," gcd=",g)
  );
  my(tests=0);
  foreach([19,23,29,31],r,
    forstep(u=3,95,2,
      if(u%4!=3 || gcd(u,Q*r)!=1,next);
      my(D=quaddisc(-Q*u));
      if(qfbhclassno(Q*r^2*u)-r*qfbhclassno(Q*u)!=(1-kronecker(D,r))*qfbhclassno(Q*u),
        error("ramified Hurwitz identity ",[r,u]));
      tests++
    )
  );
  print("fixed ramified primes=",ps," M=",M," Hurwitz identities=",tests)
}

default(nbthreads,2);
default(parisizemax,1024000000);
iferr(run(),E,print("FAIL ",E);quit(1));
quit(0)
