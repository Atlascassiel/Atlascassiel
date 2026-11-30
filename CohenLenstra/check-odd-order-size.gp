\\ Size of the odd part of the class group in the exact discriminant sample.

odd_order_census(bounds) = {
  my(X=bounds[#bounds], fields=0, genusrank=0, oddlogs=0, excess=0, k=1);
  my(bins=Map(), byfive=matrix(3,3), structures=0);
  for(m=3,X,
    if(isfundamental(-m),
      my(h=qfbclassno(-m), g=omega(m)-1, v=valuation(h,2), u=h/2^v);
      if(g>v || 2^g*(u*2^(v-g))!=h,error("genus division at ",m));
      if(m<=40000,
        my(cyc=quadclassunit(-m)[2]);
        if(prod(i=1,#cyc,cyc[i])!=h ||
           sum(i=1,#cyc,cyc[i]%2==0)!=g ||
           prod(i=1,#cyc,cyc[i]/2^valuation(cyc[i],2))!=u ||
           prod(i=1,#cyc,cyc[i]/gcd(2,cyc[i]))!=h/2^g ||
           sum(i=1,#cyc,max(0,valuation(cyc[i],2)-1))!=v-g,
           error("class-group factorization at ",m));
        structures++
      );
      my(j=2+kronecker(-m,5));
      byfive[j,1]++; byfive[j,2]+=g; byfive[j,3]+=v-g;
      my(previous=0); mapisdefined(bins,u,&previous); mapput(bins,u,previous+1);
      fields++; genusrank+=g; oddlogs+=log(u); excess+=v-g
    );
    if(m!=bounds[k],next);
    my(L=log(log(m)), y=sqrt(m), lo=ceil(y/exp(2*log(2)*L)), hi=floor(y/exp(log(2)*L/2)));
    my(inwindow=0, truncatedwindow=0, captured=0, sizes=Mat(bins));
    for(i=1,matsize(sizes)[1],
      my(n=sizes[i,1], count=sizes[i,2], f=factor(n), part=1);
      for(j=1,matsize(f)[1],if(f[j,1]<=sqrtint(m),part*=f[j,1]^f[j,2]));
      inwindow+=count*(lo<=n && n<=hi); truncatedwindow+=count*(lo<=part && part<=hi);
      captured+=count*(part==n)
    );
    my(modelzero=1., harmonic=0);
    forprime(p=3,sqrtint(m),modelzero*=prod(j=1,32,1.-p^(-j)));
    forstep(n=if(lo%2,lo,lo+1),hi,2,
      my(f=factor(n), weight=1/n);
      for(i=1,matsize(f)[1],weight/=prod(j=1,f[i,2],1-f[i,1]^(-j)));
      harmonic+=weight
    );
    print("X=",m," fields=",fields," window=",lo,"..",hi," full hits=",inwindow,
          " visible hits=",truncatedwindow," model window mass=",1.*modelzero*harmonic,
          " all factors visible=",captured,
          " avg genus rank=",1.*genusrank/fields," avg extra twos=",1.*excess/fields,
          " avg log odd=",oddlogs/fields);
    print("q=5 rows (inert,ramified,split), columns (fields,total genus rank,total extra twos): ",byfive);
    k++
  );
  print("All ",structures," group-structure checks passed")
}

odd_order_census([10000,40000,100000,400000,1600000]);
quit
