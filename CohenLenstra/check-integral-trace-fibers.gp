\\ Check integral relative trace-zero generators in unramified cyclic cubic extensions.
\\ Run with PARI/GP and galdata. Exact integer checks precede the numerical ball counts.

arch_gram(L,K) = {
  my(d=matsize(K)[2],emb=vector(d,j,nfeltembed(L,K[,j])),sig=L.sign);
  matrix(d,d,i,j,sum(k=1,sig[1]+sig[2],if(k<=sig[1],1,2)*real(emb[i][k]*conj(emb[j][k]))))
}

star_norm(L,b,c) = {
  my(eb=nfeltembed(L,b),ec=nfeltembed(L,c),sig=L.sign,s=I*sqrt(3));
  sum(j=1,#eb,if(j<=sig[1],1,2)*
      (abs((ec[j]+3*s*eb[j])/2)^(2/3)+abs((ec[j]-3*s*eb[j])/2)^(2/3)))/3
}

check_field(P,D,show_example) = {
  my(L=nfinit(P),E=matid(9),autos=nfgaloisconj(L),sub=nfsubfields(L,3));
  if(L.disc!=D^3 || L.sign!=[3,3] || #autos!=3 || #sub!=1,error("field invariants"));
  my(sig=select(t->t!=x,autos)[1],S=matconcat(vector(9,j,nfgaloisapply(L,sig,E[,j]))));
  my(tr=E+S+S^2,K=matkerint(tr),fixedBasis=matkerint(S-E));
  if(S^3!=E || matsize(K)!=[9,6] || mathnf(tr)!=mathnf(fixedBasis),error("trace image or kernel"));
  if(abs(matdet(matconcat([K,fixedBasis])))!=27,error("trace kernel index"));
  my(G=matrix(9,9,i,j,nfelttrace(L,nfeltmul(L,E[,i],E[,j]))));
  if(abs(matdet(K~*G*K))!=27*D^2,error("exact restricted discriminant"));
  my(Z=arch_gram(L,K));
  if(abs(matdet(Z)/(27*D^2)-1)>1e-45,error("Euclidean covolume"));
  my(samples=List());
  for(i=1,6,for(j=i,6,forstep(sign=-1,1,2,
    my(t=if(i==j,sign*K[,i],K[,i]+sign*K[,j]));
    for(k=0,2,listput(samples,S^k*t)))));
  my(vectors=Set(Vec(samples)),multiplicity=Map(),star_checks=0);
  for(i=1,#vectors,
    my(row=vectors[i],u=nfbasistoalg(L,row),v=nfbasistoalg(L,S*row),w=nfbasistoalg(L,S^2*row));
    my(a=-(u*v+v*w+w*u),b=u*v*w,c=(u-v)*(v-w)*(w-u));
    if(u+v+w!=0 || u^3-a*u-b!=0 || poldegree(minpoly(u))!=9 || c==0,error("primitive relative cubic"));
    if(c^2+27*b^2!=4*a^3 || denominator(nfalgtobasis(L,(c+3*b)/2))!=1,error("integral norm cube"));
    my(av=nfalgtobasis(L,a),bv=nfalgtobasis(L,b),cv=nfalgtobasis(L,c));
    if(S*av!=av || S*bv!=bv || S*cv!=cv,error("relative coefficients"));
    my(key=[Vec(av),Vec(bv)]);
    mapput(multiplicity,key,if(mapisdefined(multiplicity,key),mapget(multiplicity,key),0)+1);
    if(i%11==1,
      my(coords=matinverseimage(K,row),length2=coords~*Z*coords);
      if(abs(star_norm(L,b,c)/length2-1)>1e-45,error("star norm"));
      star_checks++);
  );
  if(#vectors!=3*#Vec(multiplicity) || Set(Vec(Mat(multiplicity)[,2]))!=[3],error("orbit size"));
  my(counts=vector(3,i,qfminim(Z,[201/2,401/2,801/2][i],0,2)[1]));
  if(sum(i=1,3,counts[i]%3),error("ball counts do not comprise complete cubic orbits"));
  if(show_example,
    my(t=Mod(sub[1][2],L.pol),B=matconcat([E[,1],nfalgtobasis(L,t),nfalgtobasis(L,t^2)]));
    my(u=nfbasistoalg(L,K[,1]),v=nfbasistoalg(L,S*K[,1]),w=nfbasistoalg(L,S^2*K[,1]));
    my(a=-(u*v+v*w+w*u),b=u*v*w,c=(u-v)*(v-w)*(w-u));
    print("Example cubic ",sub[1][1],"; coefficient columns a,b,c = ",
       [matinverseimage(B,nfalgtobasis(L,a)),matinverseimage(B,nfalgtobasis(L,b)),matinverseimage(B,nfalgtobasis(L,c))]);
  );
  [#vectors,#Vec(multiplicity),star_checks,counts]
}

check_sextic_test(P) = {
  my(f=y^3+10*y-1,C=polcompositum(f,y^2+y+1,1)[1],M=nfinit(C[1]),t=C[2],s=1+2*C[3]);
  my(a=4-3*t,b=1+2*t,c=11+18*t,z=(c+3*s*b)/2,zbar=(c-3*s*b)/2,L=nfinit(P));
  if(z*zbar!=a^3 || nfeltnorm(M,z)!=397^3 || denominator(nfalgtobasis(M,z))!=1,error("worked z"));
  my(fac=idealfactor(M,z),rel=rnfdisc(M,x^3-z)[1]);
  if(fac[,2]!=[3]~ || idealnorm(M,fac[1,1])!=397 || idealnorm(M,rel)!=1 || #nfroots(M,x^3-z),error("Kummer field test"));
  my(checked=0,noncubes=0);
  forprime(q=2,199,if(kronecker(-4027,q)==-1,
    my(rr=polrootsmod(f,q));if(#rr!=1,error("expected one base prime"));
    my(r=lift(rr[1]),places=select(pr->nfeltval(M,t-r,pr)>0,idealprimedec(M,q)));
    if(!#places,error("missing sextic place"));
    my(actual=vecsort(apply(pr->pr.f,idealprimedec(L,q)))==[3,6]);
    foreach(places,pr,if((!nfislocalpower(M,pr,z,3))!=actual,error("local splitting at ",q)));
    checked++;noncubes+=actual
  ));
  my(bad=(9-3*s)/2,wrong=rnfdisc(M,x^3-bad)[1],badnorm=idealnorm(M,wrong));
  if(badnorm<=1 || #nfroots(M,x^3-bad) || select(v->v%3,Vec(idealfactor(M,bad)[,2]))!=[],
     error("bad-prime control"));
  print("Worked sextic norm = 397^3; relative discriminant norm 1; ",checked,
        " inert test primes matched, ",noncubes," gave type (3,6).");
  print("Control with every ideal valuation divisible by three has relative discriminant norm ",badnorm)
}

run_trace_fibers() = {
  my(first=x^9-3*x^8+5*x^6+10*x^5-33*x^4+20*x^3+7*x^2-7*x-1);
  my(fields=List([first]),cubics=nflist("S3",4027,1));
  for(i=1,#cubics,
    my(B=bnrinit(bnfinit(subst(cubics[i],x,y),1),1),J=subgrouplist(B,[3]));
    if(#J!=1,error("unexpected class-field fiber"));
    my(P=polredabs(bnrclassfield(B,J[1],2)));
    if(!nfisisom(first,P),listput(fields,P))
  );
  if(#fields!=4,error("four distinct nonics expected"));
  my(total=[0,0,0],counts=[0,0,0]);
  for(i=1,#fields,
    for(j=1,i-1,if(nfisisom(fields[i],fields[j]),error("repeated field")));
    my(v=check_field(fields[i],-4027,i==1));
    total+=v[1..3];counts+=v[4]
  );
  my(C=bnrinit(bnfinit(y^3-y^2+19*y+66,1),1),J=subgrouplist(C,[3]));
  my(last=check_field(polredabs(bnrclassfield(C,J[1],2)),-18555,0));total+=last[1..3];
  print("Five exact trace images and determinants; ",total[1]," sampled generators in ",total[2],
        " three-element fibers; ",total[3]," star lengths checked numerically.");
  print("D=-4027, four nonisomorphic fields: trace-zero ball counts = ",counts);
  print("D=-4027, estimates of the true field count 4 = ",
       vector(3,i,round(counts[i]*3^(3/2)*4027/(Pi^3/6*[201/2,401/2,801/2][i]^3)*10^6)/10^6));
  print("D=-18555, one field: trace-zero ball counts = ",last[4]);
  check_sextic_test(first)
}

default(realprecision,70);
default(parisizemax,600000000);
iferr(run_trace_fibers(),E,print("FAILED: ",E);quit(1));
quit(0);
