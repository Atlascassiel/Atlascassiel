\\ Exact splitting-type counts, Fourier identities, and a narrow-box count of fields.

check_local_tables() = {
  default(realprecision,50);
  my(rows=0,values=0,fourier=0,root=0.,klo=0.);
  forprime(q=5,113,
    my(e=vector(q,j,exp(2*Pi*I*(j-1)/q)));
    for(u=1,q-1,
      my(R=vector(q),S=vector(q),W=vector(q),phase=vector(q));
      for(x0=0,q-1,R[(u*x0-x0^3)%q+1]++);
      for(v=0,q-1,
        my(a=4*u^3-27*v^2,chi=kronecker(a,q),ram=(a%q==0));
        my(n=R[v+1]);
        S[v+1]=(-1+2*n+chi-3*ram)/6;W[v+1]=(2-n+chi)/3;
        if(S[v+1]!=((n==3)&&!ram) || W[v+1]!=(n==0),error("local indicator ",[q,u,v]));
        if(q<=29,
          my(fac=factormod(x^3-u*x+v,q)[,1],deg=vecmax(apply(poldegree,fac)));
          if(W[v+1]!=(deg==3) || S[v+1]!=(deg==1 && !ram),error("finite field factorization"))
        );
        phase[v+1]=chi;values++
      );
      my(d=1+kronecker(3*u,q));
      if(6*vecsum(S)!=q-kronecker(-3,q)-3*d || 3*vecsum(W)!=q-kronecker(-3,q),error("local mass ",[q,u]));
      rows++;
      if(u!=1 && u!=q-1 && u!=q\2,next);
      for(h=1,min(q-1,5),
        my(sR=sum(v=0,q-1,R[v+1]*e[h*v%q+1]));
        my(air=sum(j=0,q-1,e[(h*(u*j-j^3))%q+1]));
        my(sChi=sum(v=0,q-1,phase[v+1]*e[h*v%q+1]));
        my(K=kronecker(-27,q)*sum(j=1,q-1,e[lift(Mod(4*u^3*j,q)+Mod(h^2,q)/Mod(108*j,q))+1]));
        if(abs(sR-air)>1e-35 || abs(sChi-K)>1e-35,error("Fourier identity ",[q,u,h]));
        if(abs(air)>2*sqrt(q)+1e-35 || abs(K)>2*sqrt(q)+1e-35,error("Weil bound"));
        root=max(root,abs(air)/sqrt(q));klo=max(klo,abs(K)/sqrt(q));fourier++
      )
    )
  );
  print("local rows=",rows," exact polynomial values=",values," factorizations through q=29; Fourier pairs=",fourier);
  print("largest sampled normalized cubic and Kloosterman amplitudes=",root,", ",klo)
}

narrow_boxes() = {
  my(tvals=[11,13,17,19,23,29,31,37],fields=Map(),tries=0,kept=0,verified=0);
  for(j=1,#tvals,
    my(t=tvals[j],U=t^4,V=t^6,H=t^10,seen=0,good=0);
    forstep(u=U+((1-U)%210),101*U\100,210,
      if(u%t==0,next);
      for(r=0,t^2-1,
        if((27*r^2-4*u^3)%(t^2),next);
        my(L=210*t^2,a=lift(chinese(Mod(147,210),Mod(r,t^2))));
        forstep(v=V+((a-V)%L),101*V\100,L,
          my(d=(27*v^2-4*u^3)/t^2);seen++;
          if(!(22*H<d && d<24*H),error("dyadic window"));
          if(!issquarefree(d),next);
          if(!isfundamental(-d),error("fundamental discriminant"));
          good++;mapput(fields,d,1);
          if(good<=3 || good%100==0,
            my(f=x^3-u*x+v);
            if(!polisirreducible(f) || nfdisc(f)!=-d,error("narrow-box field ",[u,v,t,d]));
            if(!polisirreducible(Mod(1,5)*f) || #factormod(f,7)[,1]!=3,error("prescribed 5 and 7"));
            verified++
          )
        )
      )
    );
    tries+=seen;kept+=good;print("t=",t," representations before and after squarefree sieve=",[seen,good])
  );
  print("all boxes: represented candidates=",tries," squarefree representations=",kept," distinct fields=",#Vec(fields)," checked field discriminants=",verified)
}
check_local_tables()
narrow_boxes()
