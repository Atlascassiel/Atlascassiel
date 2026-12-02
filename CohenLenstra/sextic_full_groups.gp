\\ Discovery and exact finite-subgroup certificates for odd fundamental discriminants.

full_parameters(X) = {
  my(fields=Map(), v=9);
  while(270*v^6 <= 2*X,
    if(v%9 && v%5,
      my(v3=v^3);
      forstep(s=v,12*v\5,2,
        if(s%3 && (s+v)%5==0 && gcd(s,v)==1,
          my(d=(s^3-28*v3)^2-108*v3^2, A=3*d);
          if(X<A && A<=2*X && issquarefree(d),
            if(!mapisdefined(fields,A) || [s,v]<mapget(fields,A),
              mapput(fields,A,[s,v]))))));
    v+=6);
  apply(A->concat([A],mapget(fields,A)),Vec(fields))
};

full_certificate(A,orders,raw) = {
  my(D=-A,one=Qfb(1,1,(1-D)/4),h=prod(j=1,#orders,orders[j]));
  my(gens=apply(q->Qfb(q[1],q[2],q[3]),raw));
  if(D>= -4 || D%4!=1 || !issquarefree(A) || #raw!=#orders,error("invalid group input ",A));
  for(j=1,#orders,
    my(q=raw[j], n=orders[j]);
    if(n<=1 || (j>1 && orders[j-1]%n) || q[1]<=0 || gcd(q)!=1 ||
       q[2]^2-4*q[1]*q[3]!=D || qfbred(qfbpow(gens[j],n))!=one,
       error("invalid generator or relation ",[A,j])));
  foreach(Vec(factor(h)[,1]),p,
    my(base=List());
    for(j=1,#orders,if(orders[j]%p==0,listput(base,qfbpow(gens[j],orders[j]/p))));
    for(pivot=1,#base,for(code=0,p^(#base-pivot)-1,
      my(k=code,c=base[pivot]);
      for(j=pivot+1,#base,if(k%p,c=qfbcomp(c,qfbpow(base[j],k%p))); k=k\p);
      if(qfbred(c)==one,error("dependent generators ",[A,p,pivot,code])))));
  my(ps=Vec(factor(A)[,1]));
  my(characters=matrix(#ps,#raw,i,j,
    my(p=ps[i],q=raw[j],u=if(q[1]%p,q[1],q[3]),v=kronecker(u,p));
    if(!v,error("imprimitive genus coordinate ",[A,p,j])); (1-v)/2));
  if(matrank(Mod(characters,2))!=#ps-1,error("subgroup does not span the genera ",A));
  h
};

full_marked_orders(A,h) = {
  my(e=valuation(h,3), m=h/3^e, D=-A, one=Qfb(1,1,(1-D)/4), ps=[2,5]);
  vector(2,i,
    my(p=ps[i], j=0);
    if(kronecker(D,p)!=1,error("required split prime ",[A,p]));
    my(g=qfbred(qfbpow(qfbprimeform(D,p),m)));
    while(g!=one && j<e,g=qfbred(qfbpow(g,3)); j++);
    if(g!=one || j==0,error("invalid marked order ",[A,p]));
    3^j)
};

full_discover(X) = {
  my(fields=full_parameters(X));
  print("absD\ts\tv\tinvariants\tform_generators");
  foreach(fields,row,
    my(A=row[1],G=quadclassunit(-A),raw=apply(q->Vec(q),G.gen));
    if(G.no!=full_certificate(A,G.cyc,raw),error("invalid proposed order ",A));
    print(A,"\t",row[2],"\t",row[3],"\t",G.cyc,"\t",raw));
  print("DONE ",#fields)
};
