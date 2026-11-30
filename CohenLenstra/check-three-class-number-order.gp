\\ Watkins's unconditional cutoff includes every field of class number at most 100.

class_number_order() = {
  my(top=2383747, byh=matrix(100,9), higher=0);
  for(m=3,top,
    if(!isfundamental(-m),next);
    my(h=qfbclassno(-m));if(h>100,next);
    my(T=if(h%3,1,3));
    if(h%9==0,
      my(K=bnfinit(quadpoly(-m),1));
      if(!bnfcertify(K) || K.no!=h,error("rank certificate at ",-m));
      T=prod(i=1,#K.cyc,gcd(3,K.cyc[i]));higher++
    );
    my(row=2+kronecker(-m,3));
    byh[h,1]++;byh[h,2]+=T;byh[h,3]=m;
    byh[h,3+row]++;byh[h,6+row]+=T
  );
  if(byh[100,1]!=1736 || byh[100,3]!=1856563 || byh[98,1]!=580 || byh[98,3]!=top,
     error("Watkins rows"));
  for(i=1,4,
    my(H=[10,25,50,100][i],N=sum(h=1,H,byh[h,1]),total=sum(h=1,H,byh[h,2]));
    my(classes=vector(3,j,sum(h=1,H,byh[h,3+j])),marks=vector(3,j,sum(h=1,H,byh[h,6+j])));
    if(vecsum(classes)!=N || vecsum(marks)!=total,error("local totals"));
    print("H=",H," fields=",N," total 3-torsion=",total," mean=",1.*total/N,
          " at q=3 (inert,ramified,split): fields=",classes," sums T=",marks)
  );
  if(sum(h=1,100,byh[h,1])!=42272,error("Watkins total"));
  print("Certified all ",higher," fields requiring a higher 3-rank test");
  print("All class-number-order checks passed")
}

class_number_order();
quit
