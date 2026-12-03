\\ Compare the two prime criteria with all projective roots through 10,000.
require(value,message)=if(!value,error(message));
cubic(z)=4*z^3-4*z^2-40*z-79;
first_cofactor(z)=6255001*(z^12+1)+18765003*(z^10+z^2)+24660294*(z^8+z^4)+18045583*z^6;
second_cofactor(z)=3733*z^6+14439*z^5+13866*z^4-7133*z^3-2334*z^2+7959*z+3733;
has_projective_root(f,p)=(pollead(f)%p==0 || #polrootsmod(f,p)>0);

audit_primes()={
  my(h=first_cofactor(x),f=(x^2+1)*h,g=second_cofactor(x),w=(x^2+x+1)*g);
  my(excluded1=0,excluded2=0,common=0,first_checked=0,second_checked=0);
  require(poldisc(cubic(x))==-16*11^5 && #polrootsmod(cubic(x),3)==0,"cubic splitting field");
  require(Vec(factor(abs(poldisc(f)))[,1])==[2,3,11,31,41,61],"degree-fourteen bad primes");
  require(Vec(factor(abs(poldisc(w)))[,1])==[2,3,11,31],"degree-eight bad primes");
  require(polisirreducible(g) && polsturm(w)==0 && subst(w,x,0)>0,"positive degree-eight form and irreducible sextic");
  require(subst(h,x,1)==3^6*11^5 && lift(Mod(h,x^2+1))==2501^2,"exceptional diagonal and pole");
  forprime(q=2,10000,
    if(2*3*11*31%q==0,next);
    my(split=(#polrootsmod(cubic(x),q)==3));
    require(has_projective_root(g,q)==split,"conic sextic root versus complete splitting");
    my(no2=!has_projective_root(w,q));
    require(no2==(q%3==2 && !split),"conic ramification criterion");
    second_checked++;excluded2+=no2;
    if(41*61%q==0,next);
    require(has_projective_root(h,q)==split,"degree-twelve root versus complete splitting");
    my(no1=!has_projective_root(f,q));
    require(no1==(q%4==3 && !split),"degree-fourteen ramification criterion");
    if(!no1,
      my(z=lift(polrootsmod(f,q)[1]),root=z);
      if(subst(f,x,root)%q^2==0,root+=q);
      require(valuation(subst(f,x,root),q)==1,"lift giving exact ramification")
    );
    first_checked++;excluded1+=no1;common+=(no1 && no2)
  );
  require(first_checked==1223 && excluded1==515 && second_checked==1225,"prime census");
  print("Degree fourteen: ",excluded1," excluded out of ",first_checked," good primes.");
  print("Degree eight: ",excluded2," excluded out of ",second_checked," good primes; ",common," excluded by both on shared good primes.");
  print("All ramification checks passed.")
};
\\ Count every reduced primitive form of negative fundamental discriminant.
\\ The second pass distinguishes C5 x C5 from C25 by counting fifth powers
\\ that are principal. The independent certification uses ideal arithmetic.
audit_exact_groups(bound)={
  my(fund=vector(bound,i,isfundamental(-i)),orders=vector(bound),killed=vector(bound));
  for(pass=1,2,
    for(a=1,sqrtint(bound\3),for(b=-a+1,a,for(c=a+(b<0),(bound+b^2)\(4*a),
      my(n=4*a*c-b^2);
      if(!fund[n] || gcd(gcd(a,b),c)>1,next);
      if(pass==1,orders[n]++,if(orders[n]%25==0 && orders[n]%125!=0,
        killed[n]+=(component(qfbpow(Qfb(a,b,c),5),1)==1)))
    )))
  );
  my(slice=0,extensions=0);
  for(n=3,bound,if(orders[n] && orders[n]%25==0 && orders[n]%125!=0,
    slice++;extensions+=(killed[n]-1)/4));
  my(nexact=0,miss14=0,miss8=0,both=0,same=0,smallest=0);
  for(n=3,bound,
    if(killed[n]!=25,next);
    my(K=bnfinit(quadpoly(-n),1));
    require(bnfcertify(K)==1 && K.no==orders[n],"independent enumeration of the class number");
    require(select(e->e>1,apply(v->5^valuation(v,5),K.cyc))==[5,5],"independent exact 5-primary group");
    nexact++;
    my(fac=factor(n),f14=0,f8=0,shared=0);
    for(j=1,matsize(fac)[1],
      my(q=fac[j,1]);if(2*3*11*31%q==0,next);
      my(split=(#polrootsmod(cubic(x),q)==3));
      my(a14=(41*61%q!=0 && q%4==3 && !split),a8=(q%3==2 && !split));
      f14=max(f14,a14);f8=max(f8,a8);shared=max(shared,a14 && a8)
    );
    miss14+=f14;miss8+=f8;both+=(f14 && f8);same+=shared;
    if(shared && !smallest,smallest=-n)
  );
  require([vecsum(fund),nexact,miss14,miss8,both,same,smallest]==[30392,37,21,16,10,8,-17944],"unrestricted census");
  require([slice,extensions]==[969,1154] && extensions-slice==5*nexact,"unrestricted exact-group identity");
  print("Fields with exact 5-valuation two: ",slice,", unramified cyclic quintic extensions above them: ",extensions);
  print("Through ",bound,": ",vecsum(fund)," fields, ",nexact," exact groups, all independently certified. Excluded by degree 14: ",miss14,", degree 8: ",miss8,", both: ",both,", same prime: ",same,", first shared witness D=",smallest)
};
iferr(audit_primes();audit_exact_groups(100000),err,print("FAIL ",err);quit(1));
print("All ramification and census checks passed.");
quit;
