\\ Run with gp -fq check-genus-three-classes.gp. Every arithmetic test is exact.

curve_data() = {
  return([[151593,124140272256,132496,146408080,741],
          [-11507,733665856,11236,2865180,149],
          [-247880919,15361355896233984,121528576,26857815296,-10803]])
}

octic(s) = 403052832*s^8+123864663*s^6+14286554*s^4+732927*s^2+14112;

fiber(s) = {
  my(b=-11661/77, c=1362816/11, xx=26*s/(1+13*s^2), yy=(13*s^2-1)/(1+13*s^2));
  my(u=xx^2/13, F=-77*(u^2+b*u+c), ds=[-1001,-77,-1001], data=curve_data());
  if(xx^2/13+yy^2!=1 || F!=-(26/(1+13*s^2)^2)^2*octic(s),error("parameter identity"));
  my(X=[ds[1]*u,ds[2]*(1-u),ds[3]*c*(1/u-1)]);
  my(Z=[ds[1]*xx,ds[2]*yy,ds[3]*c*xx*yy/u^2], L=vector(3));
  for(i=1,3,
    my(t=data[i], A=t[1], B=t[2], U=t[3], V=t[4], m=t[5]);
    L[i]=V+m*(X[i]-U);
    if(F*Z[i]^2!=X[i]^3+A*X[i]^2+B*X[i],error("elliptic quotient ",i));
    if(L[i]^2-F*Z[i]^2!=-(X[i]-U)^3,error("tangent norm ",i))
  );
  return([F,X,Z,L])
}

check_curve() = {
  my(s='s, P=octic(s), b=-11661/77, c=1362816/11, points=curve_data(), bad=6);
  my(n=[13^2*c,1+b+c,13^2*c*(1+b+c)]);
  if(core(numerator(b^2-4*c)*denominator(b^2-4*c))!=-255 ||
     vector(3,i,core(numerator(n[i])*denominator(n[i])))!=[154,4081,106],error("norm squareclasses"));
  if(!polisirreducible(P) || poldegree(gcd(P,deriv(P)))!=0,error("smooth branch polynomial"));
  fiber(s);
  for(i=1,3,
    my(t=points[i], E=ellinit([0,t[1],0,t[2],0]), T=[t[3],t[4]]);
    if(!ellisoncurve(E,T) || ellmul(E,T,3)!=[0],error("three-torsion ",i));
    bad*=t[4]
  );
  if(Vec(factor(bad)[,1])!=[2,3,5,7,13,17,53],error("exceptional tangent primes"));
  print("Smooth irreducible octic, three elliptic quotient and tangent identities, and three points of order 3 passed.")
}

check_center() = {
  my(data=fiber(-1/8), F=data[1], Z=data[3], L=data[4], D=quaddisc(F), scale=0);
  if(D!=-123935151032 || !issquare(F/D,&scale),error("center squareclass"));
  my(pol=quadpoly(D,'t), K=bnfinit(pol,1), w=scale*Mod(2*'t+polcoef(pol,1),pol));
  if(w^2!=F || bnfcertify(K)!=1 || K.no!=164592 || K.cyc!=[2286,6,6,2],error("field certification"));
  my(classes=vector(3), character_table=[[43,7,36,[2,2,1]],[61,26,47,[0,1,2]],[67,33,37,[2,2,0]]]);
  for(i=1,3,
    my(alpha=Z[i]*w-L[i], fa=idealfactor(K,alpha));
    if(sum(j=1,matsize(fa)[1],fa[j,2]%3),error("noncubical ideal ",i));
    my(I=idealfactorback(K,fa[,1],fa[,2]/3));
    if(idealpow(K,I,3)!=idealhnf(K,alpha),error("cube-root ideal ",i));
    classes[i]=bnfisprincipal(K,I,0)
  );
  my(products=List());
  for(a=0,2,for(b=0,2,for(c=0,2,
    my(v=a*classes[1]+b*classes[2]+c*classes[3]);
    listput(products,vector(#K.cyc,j,v[j]%K.cyc[j]))
  )));
  if(#Set(Vec(products))!=27,error("class group relations"));
  for(k=1,3,
    my(row=character_table[k], q=row[1], root=Mod(row[2],q), zeta=Mod(row[3],q));
    if(!isprime(q) || root^2!=Mod(F,q) || zeta==1 || zeta^3!=1,error("residue inputs"));
    for(i=1,3,if((Z[i]*root-L[i])^((q-1)/3)!=zeta^row[4][i],error("residue entry ",[q,i])))
  );
  my(M=matrix(3,3,i,j,character_table[i][4][j]));
  if(matdet(M)%3!=1,error("residue determinant"));
  print("D=",D,"  h=",K.no,"  invariants=",K.cyc,"  distinct cube-root ideal classes=",#Set(Vec(products)));
  print("Cubic characters at 43, 61 and 67: ",M,"  determinant=",matdet(M))
}

check_cubic_space(data,T,rows,fields,invariants) = {
  my(F=data[1],X=data[2],Z=data[3],L=data[4]);
  my(D=quaddisc(F),M=quaddisc(-3*F),scale=0,pol=quadpoly(D,'z));
  if([D,M]!=fields || !issquare(F/D,&scale),error("mirror center"));
  my(w=scale*Mod(2*'z+polcoef(pol,1),pol), al=vector(3,i,Z[i]*w-L[i]));
  my(roots=vector(3,i,T[i][3]-X[i]));
  my(source=nfinit(pol));
  for(i=1,3,
    my(fa=idealfactor(source,al[i]));
    if(sum(j=1,matsize(fa)[1],fa[j,2]%3),error("source ideal exponent"))
  );
  my(A=matrix(3,3,i,j,rows[i][4][j]));
  if(matdet(A)%3==0,error("mirror characters dependent"));
  for(k=1,3,
    my(row=rows[k],q=row[1],rw=Mod(row[2],q),g=Mod(row[3],q));
    if(!isprime(q) || rw^2!=Mod(F,q) || g==1 || g^3!=1,error("mirror character field"));
    for(i=1,3,if((Z[i]*rw-L[i])^((q-1)/3)!=g^row[4][i],error("mirror character entry")))
  );
  my(reps=List(),cubics=List(),hist=vector(4));
  for(i=1,3,forvec(tail=vector(3-i,j,[-1,1]),
    listput(reps,concat(concat(vector(i-1),[1]),Vec(tail)))));
  for(n=1,#reps,
    my(a=reps[n],theta=Mod(1,pol),N=1,hits=0);
    for(i=1,3,if(a[i],theta*=if(a[i]==1,al[i],conj(al[i]));N*=roots[i]));
    if(norm(theta)!=N^3,error("mirror product norm"));
    my(P='x^3-3*N*'x-trace(theta));
    if(!polisirreducible(P),error("reducible mirror cubic"));
    my(R=polredabs(P));
    if(nfdisc(R)!=M,error("ramified mirror extension"));
    for(k=1,#cubics,if(nfisisom(R,cubics[k])!=0,error("duplicate cubic field")));
    my(cubic=nfinit(R));
    for(k=1,3,
      my(q=rows[k][1],split=sum(i=1,3,a[i]*A[k,i])%3==0,dec=idealprimedec(cubic,q));
      if(#dec!=if(split,3,1) || sum(i=1,#dec,dec[i].e!=1),error("prime decomposition"));
      hits+=split
    );
    hist[1+hits]++;listput(cubics,R)
  );
  if(#cubics!=13 || hist!=[4,6,3,0],error("mirror cubic distribution"));
  for(i=1,2,
    my(K=bnfinit(quadpoly(fields[i]),1));
    if(bnfcertify(K)!=1 || K.cyc!=invariants[i],error("mirror class group certification"))
  );
  print("Certified mirror pair ",fields," has ordinary invariant factors ",invariants);
  print("Thirteen pairwise nonisomorphic cubics of discriminant ",M,"; split-test histogram ",hist)
}

positive_data() = {
  return([[3424/25,12544/5,16,1408/5,68/5],
          [962/75,-175/9,25/9,-220/27,-23/5],
          [-2272/75,-87808/45,784/9,-68992/135,-76/5]])
}

positive_octic(s) = 63504*s^8+27000*s^6-2403*s^4+750*s^2+49;

positive_fiber(s) = {
  my(b=-1712/375,c=3136/1125,xx=12*s/(1-6*s^2),yy=(1+6*s^2)/(1-6*s^2));
  my(u=-xx^2/6,F=5*(u^2+b*u+c),T=positive_data());
  my(X=[-30*u,5*(1-u),-30*c*(1/u-1)],Z=[-30*xx,5*yy,-30*c*xx*yy/u^2],L=vector(3));
  if(u!=1-yy^2 || F!=(8/(15*(1-6*s^2)^2))^2*positive_octic(s),error("positive conic"));
  for(i=1,3,
    my(t=T[i],U=t[3],V=t[4],m=t[5]);
    L[i]=V+m*(X[i]-U);
    if(F*Z[i]^2!=X[i]^3+t[1]*X[i]^2+t[2]*X[i],error("positive elliptic quotient"));
    if(L[i]^2-F*Z[i]^2!=-(X[i]-U)^3,error("positive tangent"))
  );
  return([F,X,Z,L])
}

check_mirrors() = {
  my(rows=[[31,4,25,[2,0,0]],[37,8,26,[2,0,1]],[73,28,8,[2,2,1]]]);
  check_cubic_space(fiber(13/28),curve_data(),rows,[-19654992378692,58964977136076],[[24060,6,6,2],[12,6,6,2]]);
  my(s='s,T=positive_data(),bad=6);
  if(!polisirreducible(positive_octic(s)),error("positive branch irreducibility"));
  positive_fiber(s);
  for(i=1,3,
    my(t=T[i],E=ellinit([0,t[1],0,t[2],0]),P=[t[3],t[4]]);
    if(!ellisoncurve(E,P) || ellmul(E,P,3)!=[0],error("positive torsion"));
    bad*=abs(numerator(t[4]))*prod(j=1,5,denominator(t[j]))
  );
  if(Vec(factor(bad)[,1])!=[2,3,5,7,11],error("positive exceptional primes"));
  rows=[[13,1,3,[0,1,1]],[19,8,7,[2,2,1]],[37,3,26,[1,1,1]]];
  check_cubic_space(positive_fiber(15/8),T,rows,[93999782569,-281999347707],[[24,6],[1776,6,6,2]])
}

run_checks() = {
  check_curve();
  check_center();
  check_mirrors();
  print("All genus-three field checks passed.")
}

iferr(run_checks(),err,print("FAIL: ",err);quit(1));
quit
