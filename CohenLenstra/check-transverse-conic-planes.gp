\\ Run gp -fq check-transverse-conic-planes.gp.
need(v,message)=if(!v,error(message));
pairmul(v,w,k)=[v[1]*w[1]+k*v[2]*w[2],v[1]*w[2]+v[2]*w[1]];
tracefun(l,b)=l^3*b^2+(3*l^2-1)*b+3*l;
center(l,b)=2*l^3*b+3*l^2-1;
centerconst(l)=1-6*l^2-3*l^4;

test_seed(B,b,t,P,U) = {
  my(A=matrix(3,3),d=quaddisc(B^2-4),groups=List(),dets);
  for(i=1,2,need(1+b[i]*B+b[i]^2==t[i]^3 && gcd(t[i],B+2*b[i])==1,"primitive cube norm"));
  for(i=1,3,
    my(p=P[i],u=U[i],e=(p-1)/3,w);
    need(isprime(p) && p%3==1 && (u^2-B*u+1)%p==0 && (2*u-B)%p!=0,"simple split root");
    for(k=2,p-1,w=Mod(k,p)^e;if(w!=1,break));
    my(vals=[u,u+b[1],u+b[2]]);
    for(j=1,3,my(v=Mod(vals[j],p)^e);need(v!=0,"unit at chosen embedding");
      A[i,j]=if(v==1,0,if(v==w,1,2)))
  );
  need(matdet(A)%3!=0,"three independent cubic residue signatures");
  for(i=1,2,
    my(D=if(i==1,d,-3*d),f=bnfinit(quadpoly(D),1));
    need(bnfcertify(f)==1,"unconditional class group certificate");listput(groups,f.cyc)
  );
  print("B=",B," real/imaginary discriminants ",[d,-3*d]," class groups ",Vec(groups)," character rows ",A);
  [A,Vec(groups)]
}

test_denominator(B,b,k,j,S)={
  my(count=0);
  forprime(p=5,500,
    if(S%p==0 || kronecker(numerator(k)*denominator(k),p)!=1,next);
    my(r=lift(1/sqrt(Mod(k,p))),z=r);
    if(valuation(1-k*z^2,p)!=1,z+=p);
    need(valuation(1-k*z^2,p)==1,"simple denominator");
    my(Bp=subst(B,x,z),bs=apply(a->subst(a,x,z),b));
    need(valuation(Bp,p)==-2*j && apply(a->valuation(a,p),bs)==[-j,-j],"orders of prescribed rational functions");
    my(rr=Vec(polrootspadic(y^2-Bp*y+1,p,20)),vv=vecsort(apply(a->valuation(a,p),rr)));
    need(vv==[-2*j,2*j],"two split valuations of the reciprocal roots");
    for(i=1,2,
      my(vb=vecsort(apply(u->valuation(1+bs[i]/u,p),rr)));
      need(vb==[-3*j,0],"cube-ideal valuations of each normalized shift")
    );
    count++;if(count==6,break)
  );
  need(count==6,"six clean split denominator primes");count
}

test_curve(j)={
  my(B0=183033,b0=[1295820,15633],l=[3/313,18/193]);
  my(x0=vector(2,i,center(l[i],b0[i])),d=apply(centerconst,l),k=(l[2]/l[1])^3,c=d[2]-k*d[1]);
  my(v=[(1+k*x^2)/(1-k*x^2),2*x/(1-k*x^2)],w=[x0[2],x0[1]]);
  for(i=1,j,w=pairmul(w,v,k));need(w[1]^2-k*w[2]^2==c && c!=0,"conic norm");
  my(b=[(w[2]-(3*l[1]^2-1))/(2*l[1]^3),(w[1]-(3*l[2]^2-1))/(2*l[2]^3)]);
  my(B=tracefun(l[1],b[1]));
  need(B==tracefun(l[2],b[2]) && subst(B,x,0)==B0,"shared trace and seed");
  for(i=1,2,need(subst(b[i],x,0)==b0[i] && 1+b[i]*B+b[i]^2==(1+l[i]*b[i])^3,"rational shift identity"));
  my(A=numerator(B),Q=denominator(B),F=A^2-4*Q^2);
  need(poldegree(A)==4*j && poldegree(Q)==4*j && poldegree(F)==8*j,"height degrees");
  need(poldegree(gcd(F,deriv(F)))==0 && poldegree(gcd(A,Q))==0,"geometrically squarefree branch numerator");
  my(S=2*3*61*127*229);
  for(i=1,2,S*=numerator(l[i])*denominator(l[i])*numerator(l[i]^2-1));
  S*=numerator(c)*denominator(c)*denominator(x0[1])*denominator(x0[2]);
  my(tests=test_denominator(B,b,k,j,abs(S)));
  print("conic power ",j," degree ",poldegree(F)," genus ",(poldegree(F)-2)/2," denominator primes checked ",tests)
}

test_pell()={
  my(M=864*9*5*7*19*79*139,fac=factor(M),h=1);
  for(i=1,matsize(fac)[1],
    my(m=fac[i,1]^fac[i,2],v=[1,0],n=0);
    until(v==[1,0],v=apply(a->a%m,pairmul(v,[2,1],3));n++;need(n<=10000,"local Pell period"));
    h=lcm(h,n)
  );
  my(E=Mod(1,M)*[2,3;1,2]);need(E^h==matid(2),"Pell period preserves every residue");
  my(Y=-1189,Z=-687);
  need(Y^2-3*Z^2==-2186 && (Z/3)^2==32*1641-71 && Y^2==864*1641-4103,"Pell seed");
  need((-2*(-2186)+108*71)/3456==1505/432,"nonzero constant in the unit equation");
  my(u=Mod(Mod(1,9)*y,Mod(1,9)*(y^2-1641*y+1)));
  need(u^8!=1 && (u-15)^8==1 && (u*(u-3))^8==1,"unit obstruction and two explicit local lifts");
  print("integral Pell modulus ",M,", exponent ",h,", local unit/lifts ",[u^8==1,(u-15)^8==1,(u*(u-3))^8==1])
}

run_checks()={
  my(a=test_seed(183033,[1295820,15633],[12421,1459],[61,127,229],[31,114,192]));
  need(a[1]==[2,0,1;1,1,0;1,0,1] && a[2]==[[462,6],[2034,6,6,2]],"rank-three seed");
  my(u=Mod(Mod(1,9)*y,Mod(1,9)*(y^2-183033*y+1)));
  need(u^8==1 && (u+1295820)^8==1 && (u+15633)^8==1,"three unramified classes at the seed");
  my(b=test_seed(1641,[-15,-3],[-29,-17],[19,79,139],[17,71,132]));
  need(b[1]==[1,1,1;0,2,2;2,2,0],"integral obstructed-unit seed");
  test_curve(1);test_curve(3);test_pell();print("All transverse conic checks passed.")
}
run_checks();
