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

check_variable_pencils() = {
  my(slopes=[25/51,26/53,30/61,36/73,1/2,37/73,31/61,27/53,26/51]);
  my(fields=Map(),ratios=Map(),invariants=Map(),stats=List(),first=[]);
  for(i=1,#slopes,
    my(r=slopes[i],n=denominator(r),L=10*n^2,u=r^2,k=36/5*(1-8*u+28*u^2),K=k*L^2);
    my(P=16/5*(3-r)*(1+r)^3,S=16/5*(3+r)*(1-r)^3);
    my(B=4*(1-u),E=(4*u-36)/5,b=32*u-2,e=(18-32*u)/5);
    my(ratio=abs(E/e),cross=1-k/P,count=0,prev=0);
    if(denominator(K)!=1 || ratio!=(36-4*u)/(18-32*u) || S>=k || k>=P,error("moving slope"));
    if(mapisdefined(ratios,ratio) || mapisdefined(invariants,cross),error("equivalent test slopes"));
    mapput(ratios,ratio,1);mapput(invariants,cross,1);
    forstep(y0=2,16,2,
      my(xlo=(L*y0+19)\20,xhi=L*y0\16);
      forstep(x0=xlo+(xlo%2==0),min(xhi,xlo+11),2,
        my(U=x0^2+K*y0^2,N=x0^2-K*y0^2,V=2*L*x0*y0);
        my(f=U^2-P*V^2,g=U^2-S*V^2);
        if(denominator(f*g)!=1 || gcd(5*f,g)!=1,next);
        if(!issquarefree(5*f) || !issquarefree(g),next);
        my(D=-20*f*g,a1=U^2-B*E*V^2,a2=N^2-b*e*V^2);
        if(!isfundamental(D) || a1<=a2 || -E*V/(e*V)!=ratio,error("variable field or independence"));
        my(Q=central_class([-5*U,B*V,U,E*V],D,a1,-E*V));
        my(R=central_class([-5*N,b*V,N,e*V],D,a2,e*V));
        if(#Set(vector(9,j,qfbcomp(qfbpow(Q,(j-1)\3),qfbpow(R,(j-1)%3))))!=9,error("variable subgroup"));
        if(mapisdefined(fields,D),prev++,mapput(fields,D,1));
        if(!#first && r!=1/2,first=[r,x0,y0,D,ratio,[a1,a2],[-E*V,e*V]]);
        count++
      )
    );
    if(!count,error("empty variable sample"));
    listput(stats,[r,count,prev])
  );
  print("variable slopes, distinct fields, distinct ratios, inequivalent real root sets ",[#slopes,#Vec(fields),#Vec(ratios),#Vec(invariants)]);
  print("variable counts and repeats by slope ",Vec(stats));
  print("first varying parameter, x,y,D,ratio,least norms,raw conductors ",first);
  print("PASS variable conductor ratios, ideal generators and all nine classes")
};
check_variable_pencils();
