\\ Run gp -fq check-local-odd-class-pairs.gp.
need(v,s)=if(!v,error(s));
branch(m,t)=(t^m-1)*(t^m-4^m);

local_conditions(m,p)={
  my(c=2^m,A=m*(1-c^2),k=valuation(A,p),e=max(valuation(c-1,p),valuation(c+1,p)),modulus=if(p==2,8,p));
  my(units=if(p==2,[1,3,5,7],[1,lift(znprimroot(p))]),seen=Set([]));
  for(par=0,1,
    my(h=2*(k+e+4)+(par-k)%2);
    for(i=1,#units,
      my(a=lift(Mod(units[i],modulus)/Mod(A/p^k,modulus)),t=1+p^h*a,f=branch(m,t),v=valuation(f,p));
      need(v==k+h && v%2==par && lift(Mod(f/p^v,modulus))==units[i],"assigned local squareclass");
      need(v>2*e && valuation(t^m-1,p)>e,"both generators specialize to local units at the rational branch");
      seen=setunion(seen,[[par,units[i]]])
    )
  );#seen
}
field_five()={
  my(m=5,c=32,t=19/7,v=t^m,raw=(19^m-7^m)*(19^m-4^m*7^m),D=quaddisc(raw));
  need(D==-8656203,"worked fundamental discriminant");
  my(fn=quadpoly(D),K=bnfinit(fn,1),s);need(bnfcertify(K)==1 && K.cyc==[80,10],"unconditional class group");
  need(issquare(raw/D,&s),"square multiplier");
  my(y=s*(2*Mod(x,fn)+polcoef(fn,1))/7^m,u=[(y-v+c)/(c-1),(v+c-y)/(c+1)],J=vector(2),coords=vector(2));
  need(y^2==branch(m,t) && (c-1)*u[1]+(c+1)*u[2]==2*c,"curve and common line");
  for(i=1,2,my(f=idealfactor(K,u[i]));need(nfeltnorm(K,u[i])==v && denominator(f[,2]/m)==1,"fifth-power norm and fractional ideal");
    J[i]=idealfactorback(K,f[,1],f[,2]/m);need(idealpow(K,J[i],m)==idealhnf(K,u[i]),"verified ideal root");coords[i]=bnfisprincipal(K,J[i],0));
  my(seen=Set([]));for(i=0,4,for(j=0,4,my(a=i*coords[1]+j*coords[2]);seen=setunion(seen,[vector(2,k,a[k]%K.cyc[k])])));need(#seen==25,"all 25 products distinct in the actual class group");
  my(pr=[41,131],yy=[30,82],om=[10,53],ex=matrix(2,2));
  for(i=1,2,my(p=pr[i],v0=Mod(v,p),u0=Mod(yy[i],p),w=Mod(om[i],p),a=[(u0-v0+c)/(c-1),(v0+c-u0)/(c+1)]);
    need(u0^2==Mod(branch(m,t),p) && u0!=0 && w^5==1 && w!=1,"chosen split embeddings");
    for(j=1,2,my(ch=a[j]^((p-1)/5));for(k=0,4,if(ch==w^k,ex[i,j]=k;break)))
  );
  need(ex==[0,1;3,3] && matdet(ex)%5!=0,"independence certificate");
  print("D=",D," class factors ",K.cyc,", root coordinates ",coords,", distinct ideal classes ",#seen,", fifth-character rows ",ex)
}
run_checks()={
  for(i=1,7,my(m=[3,5,7,9,11,15,25][i],c=2^m,F=branch(m,x));
    need(poldegree(gcd(F,deriv(F)))==0 && factor(F)[,1]!=[]~,"separable branch form");
    my(deg=vecmax(apply(poldegree,Vec(factor(F)[,1]))));
    need(deg==eulerphi(m),"largest irreducible cyclotomic degree");
    need(quaddisc(branch(m,2))==-8,"x=2 exceptional of class number one");
    my(n=0);forprime(p=2,47,n+=local_conditions(m,p));
    print("m=",m,", maximal factor degree ",deg,", local squareclasses checked ",n)
  );
  need(qfbclassno(-8)==1,"failed specialization class number");
  field_five();print("All local odd-class checks passed.")
}
run_checks();
