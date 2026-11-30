\\ Construct one cyclic quotient for which 19 gives the first nonzero reading.
\\ The earlier rational primes are all totally split or all partially split in the cubic.

first_detecting(kind) = {
  my(pr=[2,3,5,7,11,13,17],L=16*3*5*7*11*13*17,t=23,u=0);
  forprime(a=5,200000,
    if(a==19 || a==t || a%16!=if(kind==1,1,5),next);
    if(a%3!=if(kind==1,1,2),next);
    if(!prod(i=3,#pr,kronecker(a,pr[i])==if(kind==1,1,-1)),next);
    if(kronecker(3*a,t)!=1,next);
    u=a;break
  );
  if(!u,error("no auxiliary prime u"));
  for(k=1,20000,
    my(v=k*L,A=27*v^2-4*u^3);
    if(A<=0 || A%(4*t^2),next);
    my(d=A/(4*t^2),f=x^3-u*x+v);
    if(!issquarefree(d) || !polisirreducible(Mod(1,19)*f),next);
    if(!isfundamental(-d) || nfdisc(f)!=-d,error("field discriminant"));
    my(nf=nfinit(f),qs=concat(pr,[19]),sig=vector(#qs));
    for(i=1,#qs,
      my(fs=idealprimedec(nf,qs[i]));
      if(vecmax(apply(P->P.e,fs))!=1,error("ramified test prime"));
      sig[i]=vecmax(apply(P->P.f,fs));
      if(sig[i]!=if(i==#qs,3,kind),error("wrong local prescription ",[qs[i],sig[i]]));
      if(kronecker(-d,qs[i])!=if(sig[i]==2,-1,1),error("quadratic character"))
    );
    print("earlier cubic type=",kind," u=",u," v=",v," t=",t," D=",-d,
          " cubic residue degrees at ",qs,"=",sig);
    return(1)
  );
  error("no squarefree discriminant in the finite search")
}

prime_boxes() = {
  my(qs=[2,3,5,7,11,13],tvals=[13,17,19,23,29,31,37],masks=Map(),kept=0,collision=Map());
  for(j=1,#tvals,
    my(t=tvals[j],U=t^4,V=t^6,H=t^10);
    forprime(u=U,101*U\100,
      if(u%16!=1 || u%3!=1,next);
      for(r=0,t^2-1,
        if((27*r^2-4*u^3)%t^2,next);
        my(step=48*t^2,a=lift(chinese(Mod(0,48),Mod(r,t^2))));
        forstep(v=V+((a-V)%step),101*V\100,step,
          my(d=(27*v^2-4*u^3)/(4*t^2));
          if(!issquarefree(d),next);
          my(f=x^3-u*x+v);
          if(!polisirreducible(f),next);
          my(sig=vector(#qs));
          for(i=1,#qs,
            my(q=qs[i]);if(i==1,sig[i]=1;next);
            if(q==t || d%q==0,sig[i]=0;next);
            my(fs=factormod(f,q)[,1]);sig[i]=vecmax(apply(poldegree,fs))
          );
          if(setsearch(Set(sig),0),next);
          my(old=0);mapisdefined(masks,sig,&old);mapput(masks,sig,old+1);
          mapput(collision,d,1);kept++;
          if(kept==1 || kept%1000==0,if(nfdisc(f)!=-d,error("prime box discriminant")))
        )
      )
    )
  );
  print("prime-u boxes: retained representations=",kept," distinct fields=",#Vec(collision),
        " distinct patterns at ",qs,"=",#Vec(masks))
}
check_partial_splitting() = {
  my(rows=0,points=0,lim=47);
  forprime(q=5,lim,for(u=1,q-1,
    my(b=1+kronecker(3*u,q),tot=0);
    for(v=0,q-1,
      my(D=4*u^3-27*v^2,w=(1-kronecker(D,q)-(D%q==0))/2);
      my(fs=factormod(x^3-u*x+v,q)[,1],deg=vecmax(apply(poldegree,fs)));
      if(w!=(D%q!=0 && deg==2),error("partially split indicator"));
      tot+=w;points++
    );
    if(2*tot!=q+kronecker(-27,q)-b,error("partially split mean"));
    rows++
  ));
  my(qs=[11,13,17],types=[1,2,3],Q=vecprod(qs),u=19);
  my(local=vector(3,j,vector(qs[j],r,
    my(q=qs[j],v=r-1,D=4*u^3-27*v^2);
    if(D%q,vecmax(apply(poldegree,factormod(x^3-u*x+v,q)[,1]))==types[j],0)
  )));
  my(hit=prod(j=1,3,vecsum(local[j])));
  for(a=0,4,
    my(step=48*23^2,total=0);
    for(j=0,Q-1,total+=prod(i=1,3,local[i][1+(a+j*step)%qs[i]]));
    if(total!=hit,error("composite local mass"))
  );
  print("partially split rows=",rows," independently factored values=",points,
        " complete CRT block=",Q," joint 111,21,3 hits=",hit)
}
check_partial_splitting()
first_detecting(1)
first_detecting(2)
prime_boxes()
