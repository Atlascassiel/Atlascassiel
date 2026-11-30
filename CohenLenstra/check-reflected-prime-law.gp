\\ Recover the five local noncube flags independently, starting from real cubic fields.

is_inert_cubic(f,dpol,q) = {
  if(dpol%q,return(polisirreducible(Mod(1,q)*f)));
  my(v=idealprimedec(nfinit(f),q)); #v==1 && v[1].f==3
}

reflected_prime_census(bounds) = {
  my(X=bounds[#bounds],qs=[3,2,5,7,13],hist=matrix(#bounds,2^#qs));
  my(negative=vector(X),positive=vector(X));
  foreach(nflist("S3",[1,X],1),f,
    my(D=nfdisc(f));if(isfundamental(D),negative[-D]++)
  );
  foreach(nflist("S3",[1,27*X],0),f,
    my(g=nfdisc(f),D,ram);
    if(isfundamental(g),
      D=if(g%3,-3*g,-g/3);ram=0,
      if(g%27,next); D=-g/27;ram=1
    );
    if(D>=-3 || -D>X || !isfundamental(D),next);
    my(pd=poldisc(f),mask=(ram || is_inert_cubic(f,pd,3)));
    for(j=2,#qs,if(is_inert_cubic(f,pd,qs[j]),mask+=2^(j-1)));
    positive[-D]++;
    for(i=1,#bounds,if(-D<=bounds[i],hist[i,1+mask]+=2))
  );
  if(positive!=negative,error("pointwise Ohno-Nakagawa count disagrees"));
  for(i=1,#bounds,
    my(h=hist[i,],n=vecsum(h),primary=sum(m=0,#h-1,if(!bittest(m,0),h[m+1])));
    my(total=j->sum(m=0,#h-1,bittest(m,j)*h[m+1]));
    my(joint=(j,k)->sum(m=0,#h-1,bittest(m,j)*bittest(m,k)*h[m+1]));
    print("X=",bounds[i]," all nonzero marks=",n," primary at 3=",primary,
          " mask counts=",h);
    print("Noncube proportions=",vector(#qs,j,1.*total(j-1)/n),
          " covariance x1000 for (2,5),(3,7),(5,13)=",
          apply(z->1000.*(joint(z[1],z[2])*n-total(z[1])*total(z[2]))/n^2,[[1,2],[0,3],[2,4]]));
    if(bounds[i]==12000 && h!=[28,442,54,154,70,228,26,70,48,240,32,60,48,116,12,28,
          38,264,30,92,42,116,12,34,62,120,16,44,22,46,4,6],
       error("direct imaginary radical census disagrees"))
  );
  print("All real and imaginary cubic counts and the five-bit cross-check passed")
}

default(parisizemax,1000000000);
default(nbthreads,2);
default(threadsizemax,256000000);
reflected_prime_census([12000,40000,120000]);
quit
