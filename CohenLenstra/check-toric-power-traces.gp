\\ Compare power-twisted toric periods with CM collisions in actual Hilbert class fields.

compose_perm(a,b) = Vecsmall(vector(#a,i,a[b[i]]));

class_coordinates(A,cyc) = {
  my(id=Vecsmall([1..#A[1]]),elts=[id],coords=[[]]);
  for(k=1,#cyc,
    my(d=cyc[k],found=0);
    for(i=1,#A,
      if(permorder(A[i])!=d,next);
      my(v=List(),w=List(),power=id);
      for(j=0,d-1,
        for(t=1,#elts,
          listput(v,compose_perm(elts[t],power));
          listput(w,concat(coords[t],[j]))
        );
        power=compose_perm(power,A[i])
      );
      if(#Set(Vec(v))==#v,elts=Vec(v);coords=Vec(w);found=1;break)
    );
    if(!found,error("missing independent generator"))
  );
  if(Set(elts)!=Set(A),error("Galois class subgroup"));
  return([elts,coords])
}

\\ The vectors (1,...,1,-i,0,...) give a rational orthogonal basis of the cusp space.
\\ Evaluate each character exactly in a cyclotomic field, and sum squared norms.
period_trace(n,cyc,coords,labels,N) = {
  my(h=#coords,occupied=vecmax(labels),E=if(#cyc,cyc[1],1),root=Mod('z,polcyclo(E,'z)),
     basis=vector(E,t,root^(t-1)),F=0);
  for(i=1,h,
    my(pos=vector(occupied),neg=vector(occupied));
    for(j=1,h,
      my(t=n*sum(k=1,#cyc,coords[i][k]*coords[j][k]*(E/cyc[k]))%E);
      pos[labels[j]]+=basis[t+1];neg[labels[j]]+=basis[(-t)%E+1]
    );
    my(s=0,t=0);
    for(k=1,occupied-1,
      s+=pos[k];t+=neg[k];
      F+=(s-k*pos[k+1])*(t-k*neg[k+1])/(k*(k+1))
    );
    F+=(s+pos[occupied])*(t+neg[occupied])*(1/occupied-1/N)
  );
  my(answer=lift(N*F));
  if(poldegree(answer,'z)>0,error("trace did not descend to the rationals"));
  return(polcoef(answer,0,'z))
}

cm_field(D) = {
  my(K=bnfinit(quadpoly(D,'y),1),h=K.no,cyc=K.cyc);
  if(!bnfcertify(K) || h!=qfbclassno(D),error("class group certificate"));
  my(F=subst(bnrclassfield(bnrinit(K,1),,2),'x,'y),L=nfinit(F),G=galoisinit(L));
  if(poldegree(F)!=2*h || abs(L.disc)!=abs(D)^h || #G.group!=2*h,error("Hilbert class field"));
  my(j0=nfroots(L,polclass(D))[1],w=nfroots(L,'x^2-D)[1]);
  my(A=select(s->nfgaloisapply(L,galoispermtopol(G,s),w)==w,G.group));
  my(C=class_coordinates(A,cyc),elts=C[1],coords=C[2]);
  my(roots=apply(s->nfgaloisapply(L,galoispermtopol(G,s),j0),elts));
  if(#Set(roots)!=h,error("singular moduli orbit"));
  return([cyc,coords,L,roots])
}

cm_labels(D,q,data) = {
  my(L=data[3],roots=data[4],h=#roots,N=(q-1)/12);
  if(!isprime(q) || denominator(N)!=1 || kronecker(D,q)!=-1,error("level"));
  my(pr=nfmodprinit(L,idealprimedec(L,q)[1]),js=apply(t->nfmodpr(L,t,pr),roots),classes=List());
  my(labels=vector(h));
  for(j=1,h,
    my(pos=0);
    for(k=1,#classes,if(js[j]==classes[k],pos=k;break));
    if(!pos,listput(classes,js[j]);pos=#classes);labels[j]=pos
  );
  if(#classes>N,error("supersingular classes"));
  my(pol=prod(k=1,h,'x-js[k]),hp=polclass(D),unit=js[1]^0);
  if(pol!=sum(k=0,h,unit*polcoef(hp,k)*'x^k),error("class polynomial reduction"));
  return(labels)
}

field_traces(D,qs,ns) = {
  my(data=cm_field(D),cyc=data[1],coords=data[2],h=#coords);
  my(allchecks=0);
  for(i=1,#qs,
    my(q=qs[i],N=(q-1)/12);
    if(kronecker(D,q)!= -1,next);
    my(labels=cm_labels(D,q,data));
    for(t=1,#ns,
      my(n=ns[t],T=prod(k=1,#cyc,gcd(n,cyc[k])),collision=0);
      for(a=1,h,for(b=1,h,
        if(labels[a]==labels[b] && prod(k=1,#cyc,(n*(coords[a][k]-coords[b][k]))%cyc[k]==0),
          collision++)
      ));
      my(W=period_trace(n,cyc,coords,labels,N));
      if(type(W)!="t_INT" || W<0 || W+h^2*T!=N*h*collision,error("powered trace ",[D,q,n]));
      if(q>abs(D) && W!=h^2*(N-T),error("stable spectral trace ",[D,q,n]));
      if(n==1 && W!=h^2*(N-1),error("ordinary double average"));
      if(q==37 && n%max(1,if(#cyc,cyc[1],1))==0,
        my(target=(N*collision-h^2)/(N-1));
        if(target!=ell_ratio(D),error("elliptic central L-value ratio ",[D,target,ell_ratio(D)]))
      );
      if((n==1 || n==3 || n==9) && N%3^(2*valuation(h,3)+1)==0,
        if(!W || valuation(W,3)!=2*valuation(h,3)+valuation(T,3),
          error("fixed-level Sylow classifier ",[D,q,n]))
      );
      if((q==37 && (n==1 || n==3 || n==9)) || (n==3 && q>=1297),
        print("D=",D," q=",q," n=",n," h=",h," T=",T," C=",collision," W=",W));
      allchecks++
    )
  );
  print("field ",D," group=",cyc," checked=",allchecks);return(allchecks)
}

orbit_census(X,q) = {
  my(N=(q-1)/12,fields=0,marked=0,orders=0,weighted=[0,0,0],count=[0,0,0],absdev=0);
  for(x=5,X,
    my(D= -x);
    if(!isfundamental(D) || kronecker(D,q)!= -1,next);
    fields++;
    my(h=qfbclassno(D));
    if(h%3,next);
    marked++;
    my(data=cm_field(D),cyc=data[1],coords=data[2],labels=cm_labels(D,q,data),index=Map());
    my(T=prod(i=1,#cyc,gcd(3,cyc[i])),types=[0,0,0]);
    for(a=1,h,mapput(index,coords[a],a));
    for(t=1,h,
      my(v=coords[t]);
      if(v==vector(#v) || !prod(i=1,#v,(3*v[i])%cyc[i]==0),next);
      for(a=1,h,
        my(triple=vector(3,k,labels[mapget(index,vector(#v,i,(coords[a][i]+(k-1)*v[i])%cyc[i]))]));
        types[#Set(triple)]++
      )
    );
    if(vecsum(types)!=h*(T-1),error("oriented orbit count"));
    my(C=h+types[1]+types[2]/3,W=period_trace(3,cyc,coords,labels,N));
    if(W!=N*h*C-h^2*T,error("triple and spectral counts"));
    count+=types;weighted+=types/h;orders+=T-1;absdev+=abs(W/h^2-(N-1))
  );
  print("q=",q," X=",X," inert fields=",fields," fields with order-three marks=",marked,
    " nonidentity marks=",orders," raw ordered triples=",count,
    " mark-weighted frequencies=",weighted/orders," mean absolute trace error=",absdev/fields)
}

\\ At prime level 37 only curve 37b has nonzero untwisted central value.
\\ Divide by the value at the class-number-one inert discriminant -8.
ell_ratio(D) = {
  my(E=ellinit([0,1,1,-23,-50]),base= -8);
  if(ellglobalred(E)[1]!=37 || kronecker(base,37)!=-1 || qfbclassno(base)!=1,
    error("reference curve or discriminant"));
  my(y=lfun(elltwist(E,D),1)*sqrt(-D)/(lfun(elltwist(E,base),1)*sqrt(-base)));
  my(z=bestappr(y,4));
  if(abs(y-z)>10^-15,error("central value precision ",[D,y]));
  return(z)
}

default(parisizemax,"512M");
default(realprecision,50);
checks=0;
for(i=1,6,checks+=field_traces([-7,-23,-31,-39,-87,-199][i],[37,73,109,1297],[1,2,3,5,9,18]));
for(i=1,2,checks+=field_traces([-419,-4027][i],[37,1297,2917],[1,3,9]));
checks+=field_traces(-1572,[1297],[1,3,9]);
print("Exact power-trace identities checked=",checks);
orbit_census(400,37);
quit
