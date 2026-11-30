\\ Check the cubic polynomial, the index, and the quadratic class character.
\\ The two options at 2 have polynomial index t and 2t, respectively.

class_character(D,qs,types) = {
  my(K=bnfinit(quadpoly(D),1));
  if(!bnfcertify(K),error("unproved class group ",D));
  my(idx=select(i->K.cyc[i]%3==0,[1..#K.cyc]),r=#idx,coords=vector(#qs));
  for(i=1,#qs,
    if(kronecker(D,qs[i])==1,
      my(v=bnfisprincipal(K,idealprimedec(K,qs[i])[1],0));
      coords[i]=vector(r,j,v[idx[j]]%3)
    )
  );
  for(a=1,3^r-1,
    my(ok=1);
    for(i=1,#qs,if(type(coords[i])=="t_VEC",
      my(z=sum(j=1,r,((a\3^(j-1))%3)*coords[i][j])%3);
      if((z!=0)!=(types[i]==3),ok=0;break)
    ));
    if(ok,return(K.cyc))
  );
  error("no class character gives the prescribed cubic types ",D)
}

check_polynomials() = {
  my(qs=[2,3,5,7],counts=Map(),examples=Map(),hits=[0,0],ram=0,reps=0,tc=0);

  forprime(t=5,19,for(u=1,95,
    if(u%2==0 || u%3==0 || u%t==0,next);
    for(v=1,520,
      my(c=if(v%2,1,if(u%16==1 && v%16==0,4,0)));
      if(!c,next);
      my(a=27*v^2-4*u^3);
      if(a<=0 || a%(c*t^2),next);
      my(d=a/(c*t^2));if(!issquarefree(d),next);
      if(!isfundamental(-d),error("fundamental sign ",[u,v,t,d]));
      my(f=x^3-u*x+v);if(!polisirreducible(f),next);
      if(poldisc(f)!=-c*t^2*d || (12*u)^3-(108*v)^2!=432*poldisc(f),error("polynomial discriminant"));
      if(nfdisc(f)!=-d,error("field discriminant ",[u,v,t,d]));
      my(nf=nfinit(f),types=vector(#qs));
      for(i=1,#qs,
        my(decomp=idealprimedec(nf,qs[i]));
        types[i]=if(vecmax(apply(P->P.e,decomp))>1,0,vecmax(apply(P->P.f,decomp)))
      );
      if(types[1]!=if(c==1,3,1),error("incorrect local type at 2 ",[u,v,t,d]));
      hits[if(c==1,1,2)]++;if(d%t==0,ram++);
      my(old=0);mapisdefined(counts,d,&old);mapput(counts,d,old+1);
      my(key=[types,c,d%t==0]);
      if(!mapisdefined(examples,key),
        my(cyc=class_character(-d,qs,types));
        mapput(examples,key,[u,v,t,-d,cyc]);reps++
      );
      if(d%11==0,tc++);
      if((27*v)^2-27*c*d*t^2!=108*u^3,error("norm identity"))
    )
  ));
  my(keys=Vec(counts),n=sum(j=1,#keys,mapget(counts,keys[j])));
  my(coll=sum(j=1,#keys,mapget(counts,keys[j])*(mapget(counts,keys[j])-1)));
  if(n^2>#keys*(n+coll) || n!=sum(i=1,2,hits[i]),error("collision bound"));
  print("primes t=5..19, u=1..95, v=1..520, inert and split at 2=",hits,
        " distinct fields=",#keys," ordered collisions=",coll," t divides d=",ram,
        " 11 divides d=",tc," certified local-pattern examples=",reps);
  my(wanted=[[3,1,3,1],[1,1,3,1],[1,3,3,3],[3,3,3,3]]);
  for(i=1,#wanted,my(key=[wanted[i],if(wanted[i][1]==3,1,4),0]);if(mapisdefined(examples,key),
    print("local residue degrees at ",qs,"=",wanted[i]," [u,v,t,D,cyclic factors]=",mapget(examples,key))
  ))
}
check_polynomials()
