\\ Run with gp -qf check-central-cubic-pair.gp.

central_hessian(f) = {
  my(a=f[1],b=f[2],c=f[3],e=f[4]);return([b^2-a*c,b*c-a*e,c^2-b*e])
};

central_generator(Q,z,y) = {
  my(a=component(Q,1),b=component(Q,2),c=component(Q,3));
  if((z-y*b)%2,return(0));
  my(u=(z-y*b)/2,v=-y,tmp);
  for(j=1,3,tmp=-a*c*v;v=u-b*v;u=tmp;if(u%a^j || v%a^j,return(0)));
  return(1)
};

central_class(f,D,norm0,coord0) = {
  my(g=[f[4],-f[3],f[2],-f[1]],h=central_hessian(g));
  my(a=h[1],b=h[2],c=h[3],z=2*a*g[2]-g[1]*b,Q=Qfb(a,b,c));
  if(b^2-4*a*c!=D || abs(b)>=a || c<=a || a!=norm0,error("unreduced least norm"));
  if(qfbred(Q)!=Q || abs(g[1])!=coord0 || z^2-D*g[1]^2!=4*a^3,error("incorrect norm data"));
  if(!central_generator(Q,z,g[1]) && !central_generator(Q,z,-g[1]),error("actual cube ideal"));
  if(component(qfbpow(Q,3),1)!=1 || -D>=36*a^2,error("order or height-three cutoff"));
  return(Q)
};

central_product(Q,D,h,z,y,lo,hi) = {
  Q=qfbred(Q);
  if(component(Q,1)!=h || z^2-D*y^2!=4*h^3,error("product class or norm"));
  if(!central_generator(Q,z,y) && !central_generator(Q,z,-y),error("product cube generator"));
  if(-D<=4*lo^2*h^2 || -D>=4*hi^2*h^2,error("product height interval"));
  return(Q)
};

check_central_pair(T) = {
  my(values=Map(),count=0,first=[],repeat=0);
  my(f=25*x^4+130*x^2+729,g=25*x^4-2430*x^2+729);
  if(poldisc(f*g)==0 || poldegree(f)!=4 || poldegree(g)!=4,error("squarefree binary form"));
  forstep(t=2,T,2,for(s=(t+19)\20,t\16,
    if(s%2==0,next);
    my(U=5*s^2+27*t^2,N=5*s^2-27*t^2,V=10*s*t);
    my(k1=25*s^4+130*s^2*t^2+729*t^4,k2=25*s^4-2430*s^2*t^2+729*t^4,G=5*k1*k2);
    if(G!=(5*U^2-7*V^2)*(U^2-27*V^2) || G<=0 || G%4!=1,error("octic sector"));
    if(gcd(5*k1,k2)!=1 || !issquarefree(5*k1) || !issquarefree(k2),next);
    my(D=-4*G,cs=[[-5*U,3*V,U,-7*V],[-5*N,6*V,N,2*V]]);
    my(a=[U^2+21*V^2,N^2-12*V^2],Y=[7*V,2*V]);
    if(!isfundamental(D) || 5*(a[1]-a[2])!=192*V^2 || a[1]==a[2],error("field or independence"));
    my(Q=vector(2,j,central_class(cs[j],D,a[j],Y[j])));
    my(hp=(5*s^2+9*t^2)^2,hm=125*s^4-1150*s^2*t^2+405*t^4);
    my(zp=-250*s^6-1250*s^4*t^2-12150*s^2*t^4+1458*t^6,yp=2*s*t);
    my(zm=-22500*s^5*t-117000*s^3*t^3+35100*s*t^5,ym=5*t^2-25*s^2);
    my(P=central_product(qfbcomp(Q[1],Q[2]),D,hp,zp,yp,16,21));
    my(M=central_product(qfbcomp(Q[1],qfbpow(Q[2],-1)),D,hm,zm,ym,3,5));
    if(#Set([a[1],a[2],hp,hm])!=4 || gcd(hp,yp)!=1 || gcd(hm,ym)!=5,error("least norms or content"));
    my(plane=Set(vector(9,j,qfbcomp(qfbpow(Q[1],(j-1)\3),qfbpow(Q[2],(j-1)%3)))));
    if(#plane!=9,error("wrong two-class plane"));
    if(mapisdefined(values,D),repeat++,mapput(values,D,1));
    if(!#first,first=[s,t,D,concat(a,[hp,hm]),concat(Y,[yp,ym])]);
    count++
  ));
  if(!count,error("empty field sample"));
  print("central pair denominator bound,parameters,distinct fields,repeats ",[T,count,#Vec(values),repeat]);
  print("first s,t,D,four least norms,four raw conductors ",first);
  print("PASS four lines, four cube generators and height cutoffs 3,16,21")
};
check_central_pair(800);
