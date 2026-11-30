\\ Construct five maximal quaternion orders and compare their theta coefficients with class numbers.

quatmul(a,b,x,y) = {
 return([
 x[1]*y[1]-a*x[2]*y[2]-b*x[3]*y[3]-a*b*x[4]*y[4],
 x[1]*y[2]+x[2]*y[1]+b*(x[3]*y[4]-x[4]*y[3]),
 x[1]*y[3]+x[3]*y[1]+a*(x[4]*y[2]-x[2]*y[4]),
 x[1]*y[4]+x[4]*y[1]+x[2]*y[3]-x[3]*y[2]]~)
}

isorder(a,b,M) = {
  my(inv=M^-1);
  for(i=1,4,for(j=1,4,
    if(denominator(inv*quatmul(a,b,M[,i],M[,j]))!=1,return(0))
  ));
  return(1)
}

maxorder(a,b,q,M,{wanted=0}) = {
  my(index=4*a*b*abs(matdet(M))/q);
  if(index==1,
    if(!wanted || qfrep(2*M~*matdiagonal([1,a,b,a*b])*M,1,1)[1]==wanted,return(M),return(0))
  );
  forprime(ell=2,index,
    if(index%ell,next);
    for(j=2,4,for(code=0,ell^(j-1)-1,
      my(v=vector(4,i,if(i==j,1,if(i<j,(code\ell^(i-1))%ell,0)))~,T=M);
      T[,j]=M*v/ell;
      if(isorder(a,b,T),
        my(U=maxorder(a,b,q,T,wanted));
        if(type(U)=="t_MAT",return(U))
      )
    ))
  );
  return(0)
}

cusp_congruence(q,p,algs,units,X) = {
  my(scale=lcm(units),ct=sum(i=1,#units,scale/units[i]),reps=vector(#units));
  if(ct%p || scale%p==0 || sum(i=1,#units,1/units[i])!=(q-1)/12,error("mass congruence"));
  for(i=1,#algs,
    my(a=algs[i],M=maxorder(a,q,q,matid(4),units[i]));
    if(type(M)!="t_MAT",error("no maximal order with prescribed units at ",[q,a,units[i]]));
    my(P=2*vecextract(M,"2..4","2..4"),G=P~*matdiagonal([a,q,a*q])*P,U=qflllgram(G));
    G=U~*G*U;reps[i]=2*Vec(qfrep(2*G,X,1));
    print("cusp q=",q," w=",units[i]," Gram=",G)
  );
  my(covered=0,indivisible=0);
  for(n=3,X,
    if(!isfundamental(-n),next);
    my(u=if(n==3,3,if(n==4,2,1)),c=1-kronecker(-n,q),h=qfbclassno(-n));
    my(B=sum(i=1,#units,(scale/units[i])*reps[i][n]),C=B-ct*reps[1][n]);
    if(u*B!=scale*c*h || (u*C-scale*c*h)%p,error("Eisenstein or cusp coefficient ",[q,n]));
    if(c && n>4,
      covered++;indivisible+=(C%p!=0);
      if((C%p==0)!=(h%p==0),error("trivial Sylow test ",[q,n]))
    )
  );
  print("q=",q," modulus=",p," nonsplit fields excluding extra units=",covered,
        " trivial Sylow classifications=",indivisible);
}

order_factor(D,c) = {
  my(F=factor(c));
  return(prod(i=1,matsize(F)[1],F[i,1]^(F[i,2]-1)*(F[i,1]-kronecker(D,F[i,1]))))
}

check_all_coefficients(qs,w,rep,X) = {
  my(b=vector(X+1),hcache=vector(X),tested=0); b[1]=24/w[1];
  for(n=1,X,
    if(n%4!=0 && n%4!=3,
      for(i=1,#qs,if(rep[i][n],error("non-discriminant represented ",[n,qs[i]])));
      next
    );
    my(D=coredisc(-n),f=sqrtint(n/(-D)),u=if(D== -3,3,if(D== -4,2,1)));
    if(n!=(-D)*f^2,error("order discriminant ",n));
    if(!hcache[-D],hcache[-D]=qfbclassno(D));
    my(h=hcache[-D],picked=0);
    for(i=1,#qs,
      my(q=qs[i],full=sumdiv(f,c,if(c%q,order_factor(D,c),0)),flag=1-kronecker(-n,q));
      my(want=w[i]*(1-kronecker(D,q))*h/u*full);
      if(want!=rep[i][n],error("nonmaximal order theta coefficient ",[n,q,want,rep[i][n]]));
      if(flag && !picked,b[n+1]=24*rep[i][n]/(w[i]*flag);picked=1);
      tested++
    )
  );
  if(denominator(b)!=1,error("patched form not integral"));
  for(i=1,#qs,for(m=1,X\4,
    my(r=4*m,s=rep[i][r]);
    for(t=1,sqrtint(r),s+=2*if(t^2==r,1,rep[i][r-t^2]));
    if(s!=2*w[i]*sumdiv(m,d,if(d%qs[i],d,0)),error("quaternion norm identity ",[m,qs[i]]))
  ));
  print("Order coefficients checked=",tested," exact quaternary divisor identities=",#qs*(X\4));
  for(j=1,3,
    my(M=[3,5,9][j],hit=0,eligible=0,correct=0);
    for(n=1,X,
      my(c=b[n+1]+2*sum(t=1,sqrtint(n),b[n-t^2+1]));
      if(c%M==0,hit++);
      if(isfundamental(-n) && n>4 && b[n+1]!=0,
        eligible++;if(c%(24*M)==0,correct++)
      )
    );
    print("M=",M," divisible theta-product coefficients=",hit,"/",X,
          " covered fields passing stronger 24M test=",correct,"/",eligible)
  )
}

theta_check(X) = {
  my(qs=[2,3,5,7,13], rep=vector(#qs), w=vector(#qs));
  for(i=1,#qs,
    my(q=qs[i],a=if(q==5||q==13,2,1),b=if(q==2,1,q),M=maxorder(a,b,q,matid(4)));
    if(type(M)!="t_MAT" || !isorder(a,b,M) || 4*a*b*abs(matdet(M))!=q,error("maximal order at ",q));
    my(G4=M~*matdiagonal([1,a,b,a*b])*M);
    w[i]=qfrep(2*G4,1,1)[1];
    if(w[i]*(q-1)!=12,error("Eichler mass at ",q));
    my(P=2*vecextract(M,"2..4","2..4"),G=P~*matdiagonal([a,b,a*b])*P,U=qflllgram(G));
    G=U~*G*U;rep[i]=2*Vec(qfrep(2*G,X,1));
    print("q=",q," units/2=",w[i]," maximal basis=",M," pure norm Gram=",G)
  );
  my(N=0,miss=0,checks=0,first=vector(#qs),firstmiss=0);
  for(n=3,X,
    if(!isfundamental(-n),next);
    my(h=qfbclassno(-n),u=if(n==3,3,if(n==4,2,1)),picked=0);
    for(i=1,#qs,
      my(c=1-kronecker(-n,qs[i]),r=rep[i][n]);
      if(u*r!=w[i]*c*h,error("theta coefficient at ",[-n,qs[i],r,h]));
      checks++;
      if(!picked && c,
        if(u*r/(w[i]*c)!=h,error("patched order"));first[i]++;picked=1
      )
    );
    if(!picked,miss++;if(!firstmiss,firstmiss=-n));N++
  );
  print("X=",X," fields=",N," exact coefficients=",checks," first hits=",first,
        " missed=",miss," first all-split discriminant=",firstmiss);
  check_all_coefficients(qs,w,rep,X);
  print("All theta coefficients and class numbers agree")
}

height_mask(qs) = {
  my(missed=0,worst=0);
  for(m=3,2383747,
    if(!isfundamental(-m) || !prod(i=1,#qs,kronecker(-m,qs[i])==1),next);
    if(qfbclassno(-m)<=100,missed++;worst=m)
  );
  print("Among Watkins's 42272 fields with class number <=100: missed=",missed,
        " greatest missed absolute discriminant=",worst)
}

default(parisizemax,"512M");
theta_check(40000);
height_mask([2,3,5,7,13]);
cusp_congruence(11,5,[1,3],[2,3],40000);
cusp_congruence(19,3,[1,5],[2,1],40000);
quit
