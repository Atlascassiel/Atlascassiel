\\ Run with gp -fq check-quartic-three-classes.gp.

first_quartic(s) = 79025*s^4-28160*s^3+28720974*s^2+1729024*s+297921089;
second_quartic(s) = 3732428825*s^4+483151570*s^3+132065612202*s^2-29665506398*s+14071107373097;
sqclass(a) = core(numerator(a)*denominator(a));

family() = {
  my(rho=-179685/176128,sigma=16976452635/6043786912,b=-rho-sigma,c=rho*sigma);
  my(v=[668/253,188/437,-501/329],lam=apply(t->t^3*(2-t)/(2*t-1),v));
  if(lam[1]!=sigma/rho || lam[2]!=(1-sigma)/(1-rho) || lam[1]!=lam[2]*lam[3],
    error("Legendre parameters"));
  my(ds=[1290,79206,-138],dd=[ds[1]*ds[3],ds[2]*ds[3],prod(i=1,3,ds[i])]);
  my(r=[-151855605/91399424,-678163/253184,-1126002595543245/1064480101236736]);
  my(aa=[b,-2-b,2*c+b],bb=[c,b+c+1,c*(b+c+1)],T=vector(3),bad=6);
  for(i=1,3,
    my(A=dd[i]*aa[i],B=dd[i]^2*bb[i],U=dd[i]*r[i],z=0);
    if(!issquare(U,&z),error("3-point abscissa"));
    my(V=U*z*(bb[i]/r[i]^2-1)/2,m=(3*U^2+2*A*U+B)/(2*V));
    my(E=ellinit([0,A,0,B,0]),P=[U,V]);
    if(!ellisoncurve(E,P) || ellmul(E,P,3)!=[0],error("torsion point"));
    T[i]=[A,B,U,V,m];bad*=abs(numerator(V))*prod(j=1,5,denominator(T[i][j]))
  );
  if(Vec(factor(bad)[,1])!=[2,3,5,7,11,19,23,47,83,167,307],error("exceptional set"));
  return([b,c,ds,dd,T])
}

fiber(G,s) = {
  my(b=G[1],c=G[2],dx=G[3][1],dy=G[3][2],dw=G[3][3],dd=G[4],T=G[5]);
  my(x0=5/12,y0=3377/12,h=-2*(x0/dx+y0*s/dy)/(1/dx+s^2/dy),xx=x0+h,yy=y0+s*h,u=xx^2/dx);
  if(u+yy^2/dy!=1,error("conic identity"));
  my(F=dw*(u^2+b*u+c),X=[dd[1]*u,dd[2]*(1-u),dd[3]*c*(1/u-1)]);
  my(Z=[dd[1]*xx,dd[2]*yy,dd[3]*c*xx*yy/u^2],L=vector(3),N=vector(3));
  if(6*F!=(1535/(21647232*(5*s^2+307)^2))^2*first_quartic(s)*second_quartic(s),error("branch product"));
  for(i=1,3,
    my(t=T[i]);N[i]=t[3]-X[i];L[i]=t[4]-t[5]*N[i];
    if(F*Z[i]^2!=X[i]^3+t[1]*X[i]^2+t[2]*X[i] || L[i]^2-F*Z[i]^2!=N[i]^3,error("tangent ",i))
  );
  return([F,Z,L,N])
}

branch_factors() = {
  my(q1=first_quartic('s),q2=second_quartic('s));
  if(!polisirreducible(q1) || !polisirreducible(q2) || poldegree(gcd(q1,q2))!=0,error("factorization"));
  my(r=[-179685/176128,16976452635/6043786912],cs=concat(vector(2,i,sqclass(1290*r[i])),vector(2,i,sqclass(79206*(1-r[i])))));
  if(cs!=[-22,11523,6954,-22701],error("root squareclasses"));
  my(squareclasses=Set(vector(16,k,core(prod(i=1,4,if(bittest(k-1,i-1),cs[i],1))))));
  if(#squareclasses!=16,error("branch field degree"));
  my(exclude=poldisc(q1*q2)*pollead(q1*q2)*prod(i=1,4,cs[i]),hist=vector(3));
  forprime(q=3,5000,
    if(exclude%q==0,next);
    my(n=#polrootsmod(q1*q2,q),pred=4*sum(i=1,2,kronecker(cs[i],q)==1 && kronecker(cs[i+2],q)==1));
    if(n!=pred,error("local branch count at ",q));
    hist[1+n/4]++
  );
  print("Good primes through 5000 with 0, 4 or 8 branch roots: ",hist)
}

center(G) = {
  my(data=fiber(G,-9/13),F=data[1],Z=data[2],L=data[3],N=data[4],D=quaddisc(F),Dm=quaddisc(-3*F),scale=0);
  if(D!=4255712919333535272 || Dm!=-1418570973111178424 || !issquare(F/D,&scale),error("discriminants"));
  my(pol=quadpoly(D,'z),K=nfinit(pol),w=scale*Mod(2*'z+polcoef(pol,1),pol));
  my(rows=[[7,1,2,[1,0,1]],[37,8,26,[0,2,2]],[67,19,37,[0,1,2]]]);
  my(M=matrix(3,3,i,j,rows[i][4][j]));
  if(matdet(M)%3!=2,error("independence determinant"));
  for(i=1,3,
    my(alpha=Z[i]*w-L[i],fa=idealfactor(K,alpha),P='x^3-3*N[i]*'x+2*L[i]);
    if(norm(alpha)!=N[i]^3 || sum(j=1,matsize(fa)[1],fa[j,2]%3),error("ordinary ideal cube"));
    if(idealpow(K,idealfactorback(K,fa[,1],fa[,2]/3),3)!=idealhnf(K,alpha),error("ideal composition"));
    if(!polisirreducible(P),error("reducible cubic"));
    my(R=polredabs(P));if(nfdisc(R)!=Dm,error("ramified cubic extension"));
    for(k=1,3,
      my(row=rows[k],q=row[1],r=Mod(row[2],q),zeta=Mod(row[3],q));
      if(r^2!=Mod(F,q) || zeta^3!=1 || zeta==1 || (Z[i]*r-L[i])^((q-1)/3)!=zeta^row[4][i],
        error("cubic character ",[q,i]))
    );
    print("Cubic field ",i," has reduced polynomial ",R," and discriminant ",nfdisc(R))
  );
  print("Imaginary discriminant ",Dm,"; real mirror ",D,"; prime-ideal basis 7, 37, 67.")
}

run() = {
  my(G=family());
  fiber(G,'s);
  branch_factors();
  center(G);
  print("All split-quartic class certificates passed.")
}

iferr(run(),err,print("FAIL: ",err);quit(1));
quit
