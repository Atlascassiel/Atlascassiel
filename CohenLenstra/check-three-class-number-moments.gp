\\ Cross-check cubic multiplicities and class numbers in class-number and genus slices.

mixed_census(bounds) = {
  my(X=bounds[#bounds], lines=vector(X), hs=vector(X), ts=vector(X), polys=nflist("S3",[1,X],1));
  for(i=1,#polys,
    my(D=nfdisc(polys[i]));
    if(isfundamental(D),lines[-D]++)
  );
  for(m=3,X,
    if(!isfundamental(-m),next);
    my(h=qfbclassno(-m),T=1);
    if(h%3==0,
      my(cyc=quadclassunit(-m)[2]);
      if(vecprod(cyc)!=h,error("class number at ",-m));
      T=prod(i=1,#cyc,gcd(3,cyc[i]))
    );
    if(T!=1+2*lines[m],error("cubic multiplicity at ",-m));
    hs[m]=h;ts[m]=T
  );
  for(j=1,#bounds,
    my(x=bounds[j],N=0,totalT=0,s1=0,t1=0,s2=0,t2=0,L=log(log(x)), bins=matrix(9,3));
    for(m=3,x,
      my(h=hs[m],T=ts[m]);if(h==0,next);
      my(z=(omega(m)-L)/sqrt(L),i=1+(z> -1/2)+(z>1/2));
      my(v=25*h^2,k=1+(v>m)+(v>4*m),r=3*(i-1)+k);
      bins[r,1]++;bins[r,2]+=T;bins[r,3]+=(T==1);
      N++;totalT+=T;s1+=h;t1+=h*T;s2+=h^2;t2+=h^2*T
    );
    print("X=",x," fields=",N," total T=",totalT," sum h=",s1," sum hT=",t1,
          " sum h^2=",s2," sum h^2 T=",t2," tilted means=",1.*t1/s1,", ",1.*t2/s2);
    print("nine cells (fields,total T,trivial 3-Sylows)=",bins);
    if(sum(k=1,9,bins[k,1])!=N || sum(k=1,9,bins[k,2])!=totalT,error("bin totals"))
  );
  my(P=1.);
  forprime(q=2,100000,P*=1+q/((q+1)*(q^2-1)));
  print("Euler product through 100000=",P," mixed leading coefficient=",4*P/Pi^3);
  print("All class orders and cubic multiplicities agree")
}

default(nbthreads,2);
default(parisizemax,"1024M");
default(parisize,"96M");
mixed_census([10000,40000,100000,400000]);
quit
