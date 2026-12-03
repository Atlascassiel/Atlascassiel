\\ Run with gp -fq -s 256M check-quintic-pair.gp.
require(value,message)=if(!value,error(message));
cubic(z)=4*z^3-4*z^2-40*z-79;
quintic(z,t)=z^5-2*z^4+3*z^3-2*z+1-t*z^2*(z-1)^2;
abscissae(t)={
  my(l=-2501*(t^4+t^2+1)/(1116*(t^2+1)));
  [1/3+l,1/3+l/t^2]
};
h12(r,s)=6255001*(r^12+s^12)+18765003*(r^10*s^2+r^2*s^10)+24660294*(r^8*s^4+r^4*s^8)+18045583*r^6*s^6;
branch_form(r,s)=-77531*(r^2+s^2)*h12(r,s);
support_form(r,s)=2501*r^4+7709*r^2*s^2+7709*s^4;

\\ Find how many translations by the kernel generator send a lift to its
\\ arithmetic Frobenius. The target ordinate fixes the sign of the lift.
translation(q,t,y0)={
  my(v=ffgen(q^5,'v), E=ellinit([0,-1,1,0,0],v));
  my(phi=ellisogeny(E,[0,0])[2], target=[t+0*v,y0+0*v]);
  my(roots=polrootsmod(quintic(x,t),v));
  for(i=1,#roots,
    my(z=roots[i],ys=ellordinate(E,z));
    for(j=1,#ys,
      my(point=[z,ys[j]]);
      if(ellisogenyapply(phi,point)!=target,next);
      my(frob=[z^q,ys[j]^q]);
      for(k=0,4,if(point==frob,return(k));point=elladd(E,point,[0,0]))
    )
  );
  error("the specified rational target has no computed Frobenius action")
};

certificate(t,expected_disc,expected_group,expected_matrix)={
  my(xx=abscissae(t), D=quaddisc(cubic(xx[1])));
  require(cubic(xx[1])==t^6*cubic(xx[2]),"shared quadratic field");
  require(D==expected_disc && D==quaddisc(branch_form(numerator(t),denominator(t))),"field discriminant");
  my(K=bnfinit(quadpoly(D),1), eq=K.pol, coords=vector(2), ys=vector(2), M=matrix(2,2));
  require(bnfcertify(K)==1,"unconditional class group");
  my(group5=select(v->v>1,apply(n->5^valuation(n,5),K.cyc)));
  require(group5==expected_group,"full 5-primary invariant factors");
  for(j=1,2,
    my(u=xx[j],a=numerator(u),b=denominator(u),m);
    require(valuation(cubic(u),11)==0 && valuation(u,11)>=0,"unramified at eleven");
    require(issquare(cubic(u)/D,&m),"common square root");
    ys[j]=(m*(2*Mod(x,eq)+polcoef(eq,1))-1)/2;
    my(f=(u-4)*ys[j]-(4*u^2-30*u+55),fac=idealfactor(K,f));
    require(nfeltnorm(K,f)==-(u-5)^5 && denominator(fac[,2]/5)==1,"integral ideal root");
    my(I=idealfactorback(K,fac[,1],fac[,2]/5));
    require(idealpow(K,I,5)==idealhnf(K,f),"recovered principal ideal");
    coords[j]=bnfisprincipal(K,I,0);
    my(primes=factor(abs(a-5*b)));
    for(k=1,matsize(primes)[1],
      my(q=primes[k,1],v=primes[k,2],values=vector(2));
      require(q!=2 && q!=11 && valuation(t,q)==0,"unit orientation at this seed");
      for(i=1,2,
        require(denominator(xx[i])%q!=0,"finite specialization at the support prime");
        my(x0=lift(Mod(xx[i],q)),y0=lift(Mod((11*t^(3*(j-i))-1)/2,q)));
        require(Mod(y0^2+y0-x0^3+x0^2+10*x0+20,q)==0,"reduced target");
        values[i]=translation(q,x0,y0);
        M[i,j]=(M[i,j]+v*values[i])%5
      );
      print("t=",t,", ideal ",j,", q=",q,", v=",v,", Frobenius=",values)
    )
  );
  require(2*ys[1]+1==t^3*(2*ys[2]+1),"consistent quadratic embeddings");
  require(M==expected_matrix && matdet(M)%5!=0,"nonsingular Artin matrix");
  my(residues=Set([]));
  for(i=0,4,for(j=0,4,
    my(v=i*coords[1]+j*coords[2]);
    residues=setunion(residues,[vector(#v,k,v[k]%gcd(K.cyc[k],5))])
  ));
  require(#residues==25,"all 25 marked products are distinct modulo fifth powers");
  my(extension_planes=(5^(#group5-2)-1)/4,quintic_extensions=(5^#group5-1)/4);
  require(quintic_extensions==6+25*extension_planes,"extra cyclic extensions above the two marks");
  require([extension_planes,quintic_extensions]==if(t==2,[0,6],[1,31]),"extension counts from the certified rank");
  print("t=",t,", D=",D,", class invariants=",K.cyc,", 5-part=",group5,
        ", Artin matrix=",M,", determinant mod 5=",matdet(M)%5,", cosets=",#residues,
        ", elementary extensions containing both marks=",extension_planes,", cyclic quintic extensions=",quintic_extensions)
};

certify_conic_pair()={
  my(t=-26,k=-(6+5*t)/(1+t+t^2),xx=[8/3+k,5/3+t*k]);
  require(xx==[20/7,-23/7] && cubic(xx[1])==cubic(xx[2]),"conic specialization");
  my(D=quaddisc(cubic(xx[1])),K=bnfinit(quadpoly(D),1),eq=K.pol,ss);
  require(D==-318479 && valuation(D,7)==1 && bnfcertify(K)==1 && K.cyc==[140,5],"certified entire conic seed group");
  require(issquare(cubic(xx[1])/D,&ss),"conic ordinate");
  my(y0=(ss*(2*Mod(x,eq)+polcoef(eq,1))-1)/2,M=matrix(2,2),coords=vector(2));
  for(j=1,2,
    my(z=xx[j],f=(z-4)*y0-(4*z^2-30*z+55),fac=idealfactor(K,f));
    require(valuation(cubic(z),11)==0 && denominator(fac[,2]/5)==1,"unramified seed and integral ideal exponents");
    my(I=idealfactorback(K,fac[,1],fac[,2]/5));
    require(idealpow(K,I,5)==idealhnf(K,f),"conic ideal fifth power");
    coords[j]=bnfisprincipal(K,I,0);
    my(F=factor(abs(numerator(z)-5*denominator(z))));
    for(k=1,matsize(F)[1],
      my(q=F[k,1],v=vector(2));
      for(i=1,2,v[i]=translation(q,lift(Mod(xx[i],q)),5%q);M[i,j]=(M[i,j]+F[k,2]*v[i])%5);
      print("conic seed, ideal ",j,", q=",q,", Frobenius=",v)
    )
  );
  require(matrank(Mod(1,5)*Mat(coords))==2,"conic ideals independent modulo fifth powers");
  require(M==[2,0;3,3] && matdet(M)%5==1,"conic Artin determinant");
  print("Conic seed D=",D,", class invariants=",K.cyc,", 5-part=[5,5], matrix=",M)
};

run_quintic_pairs()={
  my(z='x,t='y,ab=abscissae(t),h=h12(z,1),f=support_form(z,1));
  require(simplify(cubic(ab[1])-t^6*cubic(ab[2]))==0,"rational shared-square identity");
  require(poldisc(quintic(z,t),z)==cubic(t)^2,"fiber discriminant");
  require(issquare(simplify(cubic(abscissae(z)[1])/branch_form(z,1))),"squareclass of the binary form");
  require(poldegree(gcd(h,deriv(h)))==0 && lift(Mod(h,z^2+1))==2501^2,"separable branch and Gaussian prime");
  require(polisirreducible(f) && polisirreducible(support_form(1,z)),"two support fields");
  require(gcd(f,support_form(1,z))==1 && gcd(f,z*(z^2+1))==1,"distinct good support");
  require(abscissae(1)[1]==abscissae(1)[2],"diagonal specialization degenerates");
  certificate(2,-28066264254395,[5,5],[4,0;0,2]);
  certificate(5,-20603178316136,[625,5,5],[2,4;0,4]);
  certify_conic_pair();
  print("All paired quintic checks passed.")
};
iferr(run_quintic_pairs(),err,print("FAIL ",err);quit(1));
quit;
