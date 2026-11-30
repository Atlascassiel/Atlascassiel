\\ Independent central L-value check at level 37 for class groups of order 1 or 3.
\\ This constructs the Euler factors for a weight-two form times a dihedral character.

rankin_factor(E,D,nontrivial,p) = {
  my(a=ellap(E,p),d=kronecker(D,p),r);
  if(p==37,
    if(d!=-1,error("inert level required"));
    return(1-a^2*'X^2)
  );
  if(!d,return(1-a*'X+p*'X^2));
  if(d==-1,r=0,
    r=2;
    if(nontrivial,
      my(f=qfbred(qfbprimeform(D,p)));
      if(f!=f^0,r= -1)
    )
  );
  return(1-a*r*'X+(a^2*d+p*(r^2-2*d))*'X^2-p*d*a*r*'X^3+p^2*'X^4)
}

rankin_value(E,D,nontrivial) = {
  my(L=lfuncreate([n->direuler(p=2,n,1/rankin_factor(E,D,nontrivial,p)),
                     0,[0,0,1,1],2,(37*D)^2,1]));
  if(lfuncheckfeq(L)> -52,error("functional equation ",[D,nontrivial,ellap(E,2)]));
  my(z=lfun(L,1));
  if(!nontrivial && abs(z-lfun(E,1)*lfun(elltwist(E,D),1))>10^-15,
    error("independent elliptic factorization"));
  return(z)
}

run_rankin_check() = {
  my(Es=[ellinit([0,0,1,-1,0]),ellinit([0,1,1,-23,-50])],mf=mfinit([37,2],0));
  my(forms=mfeigenbasis(mf),norms=vector(2));
  if(#forms!=2,error("newspace"));
  for(i=1,2,
    my(f=select(x->mfcoef(x,2)==ellap(Es[i],2),forms));
    if(#f!=1 || ellglobalred(Es[i])[1]!=37,error("level-37 forms"));
    norms[i]=mfpetersson(mfsymbol(mf,f[1]))
  );
  my(base= -8,den=sqrt(-base)*sum(i=1,2,rankin_value(Es[i],base,0)/norms[i]));
  if(abs(den)<10^-12,error("zero reference"));
  my(scale=3/(8*Pi^2*(37+1)));
  if(abs(scale*den-2)>10^-16,error("absolute Petersson normalization"));
  for(j=1,3,
    my(D=[-23,-31,-59][j],h=qfbclassno(D));
    if(h!=3 || kronecker(D,37)!=-1,error("class-number-three field"));
    my(trivial=sqrt(-D)*sum(i=1,2,rankin_value(Es[i],D,0)/norms[i])/den);
    my(nontrivial=sqrt(-D)*sum(i=1,2,rankin_value(Es[i],D,1)/norms[i])/den);
    my(W1=2*(trivial+2*nontrivial),W3=2*h*trivial);
    my(poly=factormod(polclass(D),37),C=sum(k=1,matsize(poly)[1],poldegree(poly[k,1])*poly[k,2]^2));
    if(abs(W1-2*h^2)>10^-14 || abs(W3-(3*h*C-h^3))>10^-14,error("spectral value ",D));
    print("Euler products D=",D," W1=",round(W1)," W3=",round(W3),
      " normalized nontrivial character sum=",bestappr(nontrivial,12))
  );
  my(D= -87,E1= -3,E2=29,genus=0);
  if(D!=E1*E2 || qfbclassno(D)!=6 || kronecker(D,37)!=-1,error("genus check input"));
  for(i=1,2,
    my(E=Es[i]);
    genus+=(lfun(E,1)*lfun(elltwist(E,D),1)+
      lfun(elltwist(E,E1),1)*lfun(elltwist(E,E2),1))/norms[i]
  );
  my(W=scale*sqrt(-D)*3*genus);
  if(abs(W-72)>10^-14,error("independent nonzero cubic trace ",W));
  print("D=-87 genus-character Euler products give W3=",round(W));
  print("All functional-equation, product and powered Rankin checks passed")
}

default(realprecision,38);
default(parisizemax,"384M");
run_rankin_check();
quit
