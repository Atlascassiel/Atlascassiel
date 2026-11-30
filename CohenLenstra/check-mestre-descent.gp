\\ Reconstruct the Mestre curve used by Levin, Yan and Wiljanen at u=-9/5.
\\ The point at infinity of the plane cubic is the origin of our map.

mestre_points(u) = {
  my(v=[(1-u^3)/(4*u)+t,(1-u^3)/(4*u)-t,-(u^3+3)/(4*u)+t,
    (u^6-6*u^3-3)/(4*(u^4-u))-t,(u^9-u^6+15*u^3+1)/(4*(u^7-u))+t]);
  v=concat(v,-sum(i=1,5,v[i]));
  my(P=prod(i=1,6,x-v[i]),g=x^2+polcoef(P,4,x)/3,R=g^3-P);
  if(poldegree(R,x)!=3 || polcoef(R,3,x)!=1,error("expected monic plane cubic"));
  my(a=polcoef(R,2,x),S=subst(R,x,x-a/3),A=polcoef(S,1,x),B=polcoef(S,0,x));
  my(f=16*poldisc(R,x),lambda=6*B/A);
  my(points=vector(6));
  for(i=1,6,
    my(U=v[i]+a/3,V=subst(g,x,v[i]),k=V-U);
    if(V^3!=U^3+A*U+B || k==0,error("bad point on Mestre's cubic"));
    my(T=6*k*U+3*k^2-A,h=(T+A+lambda*k)/k^2);
    my(X=2*A*(h-1),Y=2*A*((h^2+3)*k-lambda*h));
    if(Y^2!=X^3+f,error("Mordell curve identity failed"));
    points[i]=[X,Y]
  );
  [f,points]
}

degree_at_infinity(g) = poldegree(numerator(g),t)-poldegree(denominator(g),t);
leading_at_infinity(g) = pollead(numerator(g),t)/pollead(denominator(g),t);

cubic_log(a,zeta,q) = {
  my(v=Mod(a,q)^((q-1)/3));
  if(v==1,return(0));if(v==zeta,return(1));if(v==zeta^2,return(2));
  error("not a nonzero cubic character value")
}

prove_independence(f,Y) = {
  forprime(q=97,1100,
    if(q%3!=1 || denominator(content(f))%q==0 ||
      !prod(i=1,5,denominator(content(Y[i]))%q),next);
    if(lift(Mod(poldisc(f,t),q))==0,next);
    my(zeta=znprimroot(q)^((q-1)/3),ref=[],pts=List(),mat=matrix(0,4));
    for(s=0,q-1,
      my(value=Mod(subst(f,t,s),q));
      if(!issquare(value) || !value,next);
      my(y=sqrt(value),ys=vector(5,i,Mod(subst(Y[i],t,s),q)));
      for(j=1,2,
        my(v=(-1)^j*y,alpha=vector(5,i,v-ys[i]));
        if(prod(i=1,5,alpha[i])==0,next);
        my(row=vector(4,i,cubic_log(alpha[i]/alpha[5],zeta,q)));
        if(!#ref,ref=row;listput(pts,[s,lift(v)]);next);
        my(nextmat=matconcat([mat;Mat(Mod(row-ref,3))]));
        if(matrank(nextmat)>matsize(mat)[1],
          mat=nextmat;listput(pts,[s,lift(v)]);
          if(matsize(mat)[1]==4,
            print("finite-field independence q=",q," zeta=",lift(zeta),
              " base and four points=",Vec(pts)," matrix=",lift(mat)," determinant=",lift(matdet(mat)));
            return(1)
          )
        )
      )
    )
  );
  error("no independence certificate found")
}

four_prime_certificate(f,Y,X) = {
  my(mat=matrix(0,4),cert=List());
  forprime(q=97,1500,
    if(q%3!=1 || denominator(content(f))%q==0 ||
      !prod(i=1,5,denominator(content(Y[i]))%q && denominator(content(X[i]))%q),next);
    if(Mod(poldisc(f,t)*pollead(f,t),q)==0,next);
    if(!prod(i=1,5,Mod(polresultant(f,X[i],t)*pollead(X[i],t),q)!=0),next);
    my(zeta=znprimroot(q)^((q-1)/3));
    for(s=0,q-1,
      my(v=Mod(subst(f,t,s),q));if(!issquare(v) || !v,next);
      my(y=sqrt(v),alpha=vector(5,i,y-Mod(subst(Y[i],t,s),q)));
      if(prod(i=1,5,alpha[i])==0,next);
      my(row=vector(4,i,cubic_log(alpha[i]/alpha[5],zeta,q)));
      my(nextmat=matconcat([mat;Mat(Mod(row,3))]));
      if(matrank(nextmat)>matsize(mat)[1],
        mat=nextmat;listput(cert,[q,s,lift(y),lift(zeta),row]);break
      )
    );
    if(matsize(mat)[1]==4,
      print("four distinct primes [q,t,y,zeta,row]=",Vec(cert)," determinant=",lift(matdet(mat)));
      return(Vec(cert))
    )
  );
  error("could not certify all four ideal classes at distinct primes")
}

integer_support(a) = abs(numerator(a))*denominator(a);

exhibit_parameter(f,Y,X,cert) = {
  my(lc=pollead(f,t),constant=polcoef(f,0,t),N=1);
  \\ All odd primes where an integral or an infinite valuation check can fail.
  for(i=1,5,
    N=lcm(N,integer_support(polresultant(f,X[i],t)));
    N=lcm(N,integer_support(pollead(X[i],t)));
    N=lcm(N,denominator(content(Y[i]))*denominator(content(X[i])))
  );
  N=lcm(N,integer_support(lc)*denominator(content(f)));
  for(j=0,9,N=lcm(N,denominator(polcoef(f,j,t)/lc)));
  N=N/2^valuation(N,2);
  for(i=1,4,my(q=cert[i][1]);N=N/q^valuation(N,q));
  my(correction=abs(numerator(lc))*denominator(lc)^2);
  correction=correction/2^valuation(correction,2);
  my(k2=1+vecmax(vector(10,j,max(0,-valuation(polcoef(f,j,t)/constant,2)))));
  my(b=N^3*correction,target=Mod(1,N));
  if(gcd(b,prod(i=1,4,cert[i][1]))!=1,error("certificate prime in denominator"));
  target=chinese(target,Mod(0,2^k2));
  for(i=1,4,
    my(q=cert[i][1]);target=chinese(target,Mod(b*cert[i][2],q))
  );
  my(a=lift(target),s=a/b,value=subst(f,t,s));
  if(gcd(a,b)!=1 || value>=0 || valuation(value,2)%2!=1,error("wrong real or 2-adic sign"));
  for(i=1,4,
    my(q=cert[i][1],y=Mod(cert[i][3],q));
    if(Mod(s,q)!=cert[i][2] || y^2!=Mod(value,q),error("wrong local branch"));
    my(alpha=vector(5,j,y-Mod(subst(Y[j],t,s),q)));
    my(row=vector(4,j,cubic_log(alpha[j]/alpha[5],Mod(cert[i][4],q),q)));
    if(row!=cert[i][5],error("specialized row differs"))
  );
  print("explicit CRT specialization numerator digits=",#digits(a),
    " denominator digits=",#digits(b)," negative value, v2=",valuation(value,2),
    " and all four residue rows verified");
  [a,b]
}

five_class_example(f,Y,X,s) = {
  my(value=subst(f,t,s),xs=vector(5,i,subst(X[i],t,s)),ys=vector(5,i,subst(Y[i],t,s)));
  if(value>=0 || valuation(value,2)%2!=1,error("the example must be imaginary and ramified at 2"));
  for(i=1,5,
    my(g=abs(gcd(value,xs[i]^3)));g=g/2^valuation(g,2);
    if(!ispower(g,3),error("odd local ideal condition failed at ",i))
  );
  my(mat=matrix(0,5),cert=List());
  forprime(q=7,2000,
    if(q%3!=1 || denominator(value)%q==0 || !prod(i=1,5,denominator(ys[i])%q),next);
    my(v=Mod(value,q));if(v==0 || !issquare(v),next);
    my(y=sqrt(v),alpha=vector(5,i,y-Mod(ys[i],q)));if(!prod(i=1,5,alpha[i]),next);
    my(zeta=znprimroot(q)^((q-1)/3),row=vector(5,i,cubic_log(alpha[i],zeta,q)));
    my(nextmat=matconcat([mat;Mat(Mod(row,3))]));
    if(matrank(nextmat)>matsize(mat)[1],
      mat=nextmat;listput(cert,[q,lift(y),lift(zeta),row]);
      if(matsize(mat)[1]==5,
        print("five-class example t=",s," numerator digits=",#digits(abs(numerator(value))),
          " v2=",valuation(value,2)," [q,y,zeta,row]=",Vec(cert)," determinant=",lift(matdet(mat)));
        return(Vec(cert))
      )
    )
  );
  error("five independent rows not found for the example")
}

run_checks() = {
  my(data=mestre_points(-9/5),f=data[1],points=data[2],c);
  if(poldegree(f,t)!=10 || poldegree(gcd(f,deriv(f,t)),t)!=0,error("singular decic"));
  if(!issquare(pollead(f,t),&c) || subst(f,t,0)>=0,error("wrong real branch"));
  print("degree ten, squarefree, rational infinity, negative constant. v2(f(0))=",
    valuation(subst(f,t,0),2)," v5(f(0))=",valuation(subst(f,t,0),5));
  for(i=1,6,my(X=points[i][1],Y=points[i][2]);
    if(type(X)!="t_POL" || type(Y)!="t_POL" || degree_at_infinity(X)!=3 ||
       degree_at_infinity(Y)!=5 || leading_at_infinity(Y)^2!=c^2,error("wrong degrees"));
    if(poldegree(gcd(f,X),t)!=0,error("common zero of f and X"));
    print("point ",i,
    " degX=",degree_at_infinity(X)," degY=",degree_at_infinity(Y),
    " Y-leading/branch=",leading_at_infinity(Y)/c,
    " polynomial coordinates=",type(X)=="t_POL" && type(Y)=="t_POL"));
  my(normalized=vector(6,i,points[i][2]*leading_at_infinity(points[i][2])/c));
  prove_independence(f,normalized);
  my(xs=vector(6,i,points[i][1]),cert=four_prime_certificate(f,normalized,xs));
  exhibit_parameter(f,normalized,xs,cert);
  my(samples=[10/1331,10/4913,20/4913],values=apply(s->subst(f,t,s),samples));
  for(i=1,#samples,
    five_class_example(f,normalized,xs,samples[i]);
    for(j=1,i-1,if(issquare(values[i]/values[j]),error("repeated field in examples")))
  );
  print("three pairwise distinct imaginary quadratic fields passed the five-class test");
  print("all Mestre point identities passed")
}

default(parisizemax,500000000);
run_checks();
quit
