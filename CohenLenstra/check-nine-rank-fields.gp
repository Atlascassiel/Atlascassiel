\\ Explicit order-nine ideal classes. No full class-group computation is required.

nine_ideal(a,b,s,sign) = {
  my(D=4*s,Q=Qfb(1,0,-s),fac=factor(a*b),z=a^9+sign*8*b^9);
  for(i=1,matsize(fac)[1],
    my(l=fac[i,1],v=fac[i,2],r=lift(-2*Mod(z,l)/63));
    if(r%2,r+=l);
    if((r^2-D)%(4*l),error("wrong split prime ideal"));
    Q=qfbcomp(Q,qfbpow(Qfb(l,r,(r^2-D)/(4*l)),v))
  );
  return(qfbred(Q))
}

check_nine_classes(a,b) = {
  my(A=a^9,B=b^9,F=(A-B)*(A-64*B),s=F/63^2);
  if(gcd(a,b)!=1 || gcd(a*b,42)!=1 || denominator(s)!=1,error("unsuitable parameters"));
  if(!issquarefree(s) || s>=0 || s%2!=0,error("wrong squarefree part or sign"));
  if((A+8*B)%9 || (A-8*B)%7,error("nonintegral norm witness"));
  if((A+8*B)^2-F!=81*(a*b)^9 || (A-8*B)^2-F!=49*(a*b)^9,error("norm witness"));
  if(max(a,b)^6>=abs(s),error("independence bound too weak"));
  my(Q=nine_ideal(a,b,s,1),R=nine_ideal(a,b,s,-1),one=Qfb(1,0,-s));
  if(qfbpow(Q,9)!=one || qfbpow(R,9)!=one,error("ninth power not principal"));
  my(classes=Map());
  for(i=0,8,for(j=0,8,mapput(classes,Vec(qfbred(qfbcomp(qfbpow(Q,i),qfbpow(R,j)))),1)));
  if(#classes!=81,error("classes are dependent"));
  print("a=",a," b=",b," D=",4*s," reduced_forms=",Q,", ",R," distinct_classes=",#classes);
}

find_nine_examples() = {
  my(found=0);
  for(b=589,880,
    my(a=b+294);
    if(gcd(b,42)!=1,next);
    my(F=(a^9-b^9)*(a^9-64*b^9));
    if(valuation(F,2)!=1 || valuation(F,3)!=5 || valuation(F,7)!=3,error("local valuations"));
    if(!issquarefree(F/63^2),next);
    check_nine_classes(a,b); found++;
    if(found==3,break)
  );
  if(found!=3,error("fewer than three examples"))
}

myfactor=factor((x^9-1)*(x^9-64));
if(vecmax(vector(matsize(myfactor)[1],i,poldegree(myfactor[i,1])))!=6,error("degree bound"));
print("factor_degrees=",vector(matsize(myfactor)[1],i,poldegree(myfactor[i,1])));
find_nine_examples();
print("all nine-rank field checks passed");
quit
