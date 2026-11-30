\\ Independent class numbers and trivial p-Sylow frequencies, with p varying.

surplus_census(bounds) = {
  my(X=bounds[#bounds],counts=vector(sqrtint(X)),n=0,logh=0,genus=0,k=1);
  for(m=1,X,
    if(isfundamental(-m),
      my(h=qfbclassno(-m),g=omega(m)-1,fac=factor(h),odd=1);
      for(i=1,matsize(fac)[1],
        my(p=fac[i,1]);if(p==2,next);odd*=p;if(p<=#counts,counts[p]++)
      );
      if(h%(2^g*odd),error("genus and odd prime divisibility at ",m));
      logh+=log(h);genus+=g;n++
    );
    if(m!=bounds[k],next);
    my(expected=0,observed=0,positive=0,total=0,largest=0,incs=0);
    forprime(p=3,sqrtint(m),
      my(top=prod(j=1,32,1-1/p^j),bottom=top*(1-1/(p^32*(p-1))),freq=1-counts[p]/n);
      if(freq>top,positive++;largest=p,if(freq>=bottom,error("uncertain Euler sign")));
      expected+=log(p)*(1-(top+bottom)/2);observed+=log(p)*counts[p]/n;
      total++;incs+=counts[p]
    );
    print("X=",m," fields=",n," positive=",positive,"/",total," largest=",largest,
          " total surplus=",expected-observed," genus bound=",expected-logh/n+log(2)*genus/n,
          " prime incidences=",incs);
    if(expected-observed+10^-20<expected-logh/n+log(2)*genus/n,error("log inequality"));
    k++
  );
  print("All prime-frequency and genus checks passed")
}

surplus_census([10000,40000,100000,400000,1600000]);
quit
