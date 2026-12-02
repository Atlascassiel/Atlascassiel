\\ Load check-mirror-trace-powers.gp, check-trace-form-classes.gp and sextic_prime_witness.gp first.
\\ D=-A=-3*d, d squarefree and 13 mod 24; q=1 mod 3 is split in this quadratic field.

ramified_form_key(Q) = {
  my(v=Vec(qfbred(Q))); [v[1],abs(v[2]),v[3]]
};

ramified_root_forms(A,q,orders,raw) = {
  my(one=Qfb(1,1,(A+1)/4),goal=qfbpow(qfbprimeform(-A,q),-1));
  my(ix=select(i->orders[i]%3==0,[1..#orders]),r=#ix);
  my(powers=vector(r,j,3^valuation(orders[ix[j]],3)),top=if(r,powers[1],1));
  my(kill=if(#orders,orders[1]/top,1));
  my(t=if(kill==1,0,top*lift(1/Mod(3*top,kill))),root=qfbpow(goal,t));
  if(!r,if(qfbpow(root,3)!=goal,error("coprime cube inverse"));return([root]));
  my(base=vector(r,j,my(v=raw[ix[j]]);qfbpow(Qfb(v[1],v[2],v[3]),kill)));
  my(lookup=sextic_top_table(one,base,powers));
  my(coords=sextic_coordinates(goal,one,base,powers,lookup,kill));
  if(vecmax(apply(a->a%3,coords)),return([]));
  for(j=1,r,if(powers[j]>3,
    my(k=lift(Mod(coords[j]/3,powers[j]/3)/kill));
    root=qfbcomp(root,qfbpow(base[j],k))));
  my(out=List(),tops=vector(r,j,qfbpow(base[j],powers[j]/3)));
  forvec(digits=vector(r,j,[0,2]),
    my(y=root);for(j=1,r,if(digits[j],y=qfbcomp(y,qfbpow(tops[j],digits[j]))));
    y=qfbred(y);if(qfbpow(y,3)!=goal,error("wrong oriented cube root"));
    listput(out,y));
  if(#Set(apply(Vec,Vec(out)))!=3^r,error("repeated cube root"));
  Vec(out)
};

ramified_ideal(K,Q) = {
  my(v=Vec(Q)); idealhnf(K,v[1],(v[2]-1)/2+Mod(x,K.pol))
};

\\ An integral change of basis makes the leading coefficient a unit at q.
ramified_coprime_form(R,q) = {
  my(v=Vec(R),a=v[1],b=v[2],c=v[3]);
  if(a%q,return(R));
  if(c%q,return(Qfb(c,-b,a)));
  if(b%q==0,error("imprimitive quadratic form at q"));
  Qfb(a+b+c,b+2*c,c)
};

\\ A uniformizer has an Eisenstein cubic. Its norm divided by q gives
\\ the residue of its cube divided by q, up to a cube of residue units.
ramified_local_type(E,q) = {
  my(dec=idealprimedec(E,q));
  if(#dec!=1 || dec[1].e!=3 || dec[1].f!=1,error("expected tame total ramification"));
  my(unit=nfeltnorm(E,dec[1][2])/q);
  if(denominator(unit)!=1 || unit%q==0,error("bad uniformizer norm"));
  lift(Mod(unit,q)^((q-1)/3))
};

\\ For q=1 use a nontrivial order-three class and observe its field at observer.
ramified_cubic(K,A,q,Pq,R,baseprimes,{canonical=0},{observer=0}) = {
  my(S=ramified_coprime_form(R,if(q==1,observer,q)),n=Vec(S)[1],I=ramified_ideal(K,S));
  my(J=idealmul(K,idealpow(K,I,3),Pq),N=q*n^3);
  my(z=J[,1],u=J[,2],a=nfeltnorm(K,z)/N,c=nfeltnorm(K,u)/N,b=nfeltnorm(K,z+u)/N-a-c);
  my(reduction=qfbredsl2(Qfb(a,b,c)));
  if(Vec(reduction[1])[1]!=1,error("cube times marked ideal is not principal"));
  my(alpha=nfbasistoalg(K,J*reduction[2][,1]));
  if(idealhnf(K,alpha)!=J || nfeltnorm(K,alpha)!=N,error("generator certificate"));
  my(h=abs(nfelttrace(K,alpha)),v=0,P=x^3-3*q*n*x-q*h,disc=poldisc(P));
  if(!issquare((4*N-h^2)/A,&v) || denominator(v)!=1 || !v,error("trace conductor"));
  my(ps=Set(concat(baseprimes,concat(if(q==1,[3],[3,q]),Vec(factor(v)[,1])))));
  my(fac=matrix(#ps,2,i,j,if(j==1,ps[i],valuation(disc,ps[i]))));
  if(factorback(fac)!=disc || disc!=27*q^2*A*v^2,error("incomplete polynomial discriminant factors"));
  if(!polisirreducible(P),error("reducible marked real cubic"));
  my(E=nfinit([P,fac]),shelf=E.disc/(q^2*(A/3)));
  if(!setsearch([1,81],shelf),error("unexpected cubic field discriminant ",[A,q,E.disc]));
  my(L=trace_lattice(E),Q=qfbred(L[3]),coeff=Vec(Q));
  if(L[2]!=q*if(shelf==1,1,3) || coeff[2]^2-4*coeff[1]*coeff[3]!=-A,error("primitive trace form"));
  my(corrected=if(shelf==1,qfbcomp(Q,qfbprimeform(-A,3)),Q));
  if(ramified_form_key(corrected)!=ramified_form_key(R),error("mirror trace root ",[A,q,Vec(R),Vec(corrected)]));
  my(label);
  if(q==1,
    my(degs=vecsort(apply(pr->pr.f,idealprimedec(E,observer))));
    if(degs!=[3] && degs!=[1,1,1],error("mirror prime neither split nor inert"));
    label=(degs==[1,1,1]),
    label=lift(Mod(h,q)^((q-1)/3));
    if(!label || label!=ramified_local_type(E,q),error("tame local field from generator trace")));
  my(result=[shelf,n,h,v,Vec(Q),Vec(corrected),label]);
  if(canonical,concat(result,[Vecrev(polredabs(P))]),result)
};

\\ Enumerate all proper classes. Ambiguous boundary forms occur only once.
ramified_reduced_forms(A) = {
  my(forms=List());
  for(a=1,sqrtint(A\3),forstep(b=-a+(a+1)%2,a,2,
    if((b^2+A)%(4*a),next);
    my(c=(b^2+A)/(4*a));
    if(c<a || (b<0 && (abs(b)==a || a==c)),next);
    listput(forms,Qfb(a,b,c))));
  Vec(forms)
};

\\ Independently list cubic fields and quadratic forms for every eligible d.
ramified_small(bound,q) = {
  my(sums=vector(9),first=[],miss=[]);
  forstep(d=13,bound,24,
    if(!issquarefree(d) || kronecker(d,q)!=1,next);
    my(A=3*d,forms=ramified_reduced_forms(A),one=Qfb(1,1,(A+1)/4));
    my(goal=qfbpow(qfbprimeform(-A,q),-1),roots=select(R->qfbpow(R,3)==goal,forms));
    my(cubes=Set(apply(R->Vec(qfbpow(R,3)),forms)),ninth=Set(apply(R->Vec(qfbpow(R,9)),forms)));
    my(top=select(R->qfbpow(R,3)==one,forms),t=setintersect(Set(apply(Vec,top)),cubes));
    my(neg=nflist("S3",A,1),chars=apply(P->cubic_orientation_data(nfinit(P)),neg));
    if(#forms!=qfbclassno(-A) || 2*#neg+1!=#top,error("independent class count"));
    my(K=nfinit(quadpoly(-A)),Pq=ramified_ideal(K,qfbprimeform(-A,q)),ps=Vec(factor(A)[,1]));
    my(built=List(),listed=List(),lower=0,higher=0,pass=0,examples=List());
    for(i=1,#roots,
      my(row=ramified_cubic(K,A,q,Pq,roots[i],ps,1));
      listput(built,[row[8],row[1],row[7],ramified_form_key(roots[i])]));
    for(j=1,2,
      my(shelf=[1,81][j],polys=nflist("S3",d*q^2*shelf,0));
      for(i=1,#polys,
        my(P=polys[i],E=nfinit(P),L=trace_lattice(E),Q=qfbred(L[3]));
        if(E.disc!=d*q^2*shelf || L[2]!=q*if(j==1,1,3),error("listed trace content"));
        my(R=if(j==1,qfbcomp(Q,qfbprimeform(-A,3)),Q),v=Vec(R));
        my(label=ramified_local_type(E,q),isCube=setsearch(cubes,v)>0);
        if(isCube!=(!#chars || !vecmax(apply(c->cubic_form_reading(c,A,v[1],v[2])[1],chars))),
          error("all unramified cubic characters versus explicit cubes"));
        listput(listed,[Vecrev(polredabs(P)),shelf,label,ramified_form_key(R)]);
        if(j==1,lower++,higher++);pass+=isCube;
        listput(examples,[Vecrev(P),shelf,label,v,isCube])));
    if(vecsort(Vec(built))!=vecsort(Vec(listed)),error("independent cubic fields or roots differ ",[d,q]));
    my(isNinth=setsearch(ninth,Vec(goal))>0);
    if(pass!=#t*isNinth,error("ninth-power fiber"));
    sums+=[1,#roots,lower,higher,pass,#roots>0,isNinth,#chars>0,#forms];
    if(!#first && #chars && pass && pass<#roots,first=[d,#forms,q,Vec(goal),Vec(examples)]);
    if(!#miss && #chars && #roots && !pass,miss=[d,#forms,q,Vec(goal),Vec(examples)]));
  [q,sums,first,miss]
};

ramified_sextic(A,s,v,q,orders,raw) = {
  if(A%72!=39 || !isfundamental(-A) || q%3!=1 || kronecker(-A,q)!=1,error("input discriminant or prime"));
  my(roots=ramified_root_forms(A,q,orders,raw),K=nfinit(quadpoly(-A)),Pq=ramified_ideal(K,qfbprimeform(-A,q)));
  my(ps=Vec(factor(A)[,1]),ix=select(i->orders[i]%3==0,[1..#orders]),r=#ix);
  my(powers=vector(r,j,3^valuation(orders[ix[j]],3)),kill=orders[1]/powers[1]);
  my(base=vector(r,j,my(b=raw[ix[j]]);qfbpow(Qfb(b[1],b[2],b[3]),orders[ix[j]]/powers[j])));
  my(one=Qfb(1,1,(A+1)/4),cubes=sextic_power_image(one,base,powers,3));
  my(polys=vector(2,i,my(a=if(i==1,1,3)*s*v,b=s^3+if(i==1,-26,26)*v^3);
     [x^3-3*a*x-b,0,-3*a,-3*b,3]));
  my(counts=matrix(2,3),bins=matrix(6,3),labels=select(z->(z^3-1)%q==0,[1..q-1]),example=[]);
  for(i=1,#roots,
    my(row=ramified_cubic(K,A,q,Pq,roots[i],ps),j=if(row[1]==1,1,2),Q=row[5]);
    my(marked=vector(2,k,cubic_form_reading(polys[k],A,Q[1],Q[2])[1]));
    my(pass=vecmax(marked)==0,actual=setsearch(cubes,Vec(qfbred(qfbpow(roots[i],kill))))!=0);
    if(actual && !pass || r==2 && actual!=pass,error("marked zero readings"));
    counts[j,1]++;counts[j,2]+=pass;counts[j,3]+=actual;
    my(k=3*(j-1)+setsearch(labels,row[7]));
    bins[k,1]++;bins[k,2]+=pass;bins[k,3]+=actual;
    if(!#example,example=[row,marked,actual]));
  [A,q,r,Vec(counts[1,]),Vec(counts[2,]),example,vector(6,i,Vec(bins[i,]))]
};

\\ Count the directions of the affine root sets via different, unramified-at-q
\\ real cubic fields. Columns count every direction, low, split at q, and both.
ramified_directions(A,s,v,q,orders,raw) = {
  my(ix=select(i->orders[i]%3==0,[1..#orders]),r=#ix);
  my(powers=vector(r,i,3^valuation(orders[ix[i]],3)),kill=orders[1]/powers[1]);
  my(B=vector(r,i,my(Q=raw[ix[i]]);qfbpow(Qfb(Q[1],Q[2],Q[3]),orders[ix[i]]/powers[i])));
  my(top=vector(r,i,qfbpow(B[i],powers[i]/3)),one=Qfb(1,1,(A+1)/4));
  my(cubes=sextic_power_image(one,B,powers,3),K=nfinit(quadpoly(-A)),ps=Vec(factor(A)[,1]));
  my(polys=vector(2,i,my(a=if(i==1,1,3)*s*v,b=s^3+if(i==1,-26,26)*v^3);
     [x^3-3*a*x-b,0,-3*a,-3*b,3]));
  my(counts=matrix(3,4,i,j,1),unit=idealhnf(K,1));
  forvec(digits=vector(r,i,[0,2]),
    my(i=1);while(i<=r && !digits[i],i++);
    if(i>r || digits[i]!=1,next);
    my(R=one);for(k=i,r,if(digits[k],R=qfbcomp(R,qfbpow(top[k],digits[k]))));
    my(row=ramified_cubic(K,A,1,unit,R,ps,0,q),vQ=row[5],low=row[1]==1,split=row[7]);
    my(marked=!vecmax(apply(P->cubic_form_reading(P,A,vQ[1],vQ[2])[1],polys)));
    my(actual=setsearch(cubes,Vec(qfbred(qfbpow(R,kill))))>0);
    if(actual && !marked,error("marked direction misses a cube"));
    my(include=[1,marked,actual],kernels=[1,low,split,low && split]);
    for(j=1,3,if(include[j],for(k=1,4,counts[j,k]+=2*kernels[k]))));
  [A,q,vector(3,j,Vec(counts[j,]))]
};

\\ Count all signed products of the two marked primes. The two choices of
\\ relative sign occur together in the real cubic lists for conductor 7*13.
ramified_two_primes(bound) = {
  my(q1=7,q2=13,sums=vector(6));
  forstep(d=13,bound,24,
    if(!issquarefree(d) || kronecker(d,q1)!=1 || kronecker(d,q2)!=1,next);
    my(A=3*d,forms=ramified_reduced_forms(A),one=Qfb(1,1,(A+1)/4));
    my(F1=qfbpow(qfbprimeform(-A,q1),-1),F2=qfbpow(qfbprimeform(-A,q2),-1));
    my(T=sum(i=1,#forms,qfbpow(forms[i],3)==one),cubes=apply(R->qfbpow(R,3),forms));
    my(lookup=Set(apply(Vec,cubes)),n=vector(3),sample=vector(3));
    for(k=1,3,
      my(m=[q1,q2,q1*q2][k],targets=if(k==1,[F1],if(k==2,[F2],
        [qfbcomp(F1,F2),qfbcomp(F1,qfbpow(F2,-1))])));
      my(expected=List(),listed=List());
      for(j=1,#targets,for(i=1,#forms,if(cubes[i]==targets[j],
        listput(expected,[ramified_form_key(forms[i]),setsearch(lookup,Vec(forms[i]))>0]))));
      for(j=1,2,
        my(shelf=[1,81][j],polys=nflist("S3",d*m^2*shelf,0));
        for(i=1,#polys,
          my(E=nfinit(polys[i]),L=trace_lattice(E),Q=qfbred(L[3]));
          if(E.disc!=d*m^2*shelf || L[2]!=m*if(j==1,1,3),error("two-prime trace content"));
          my(R=if(j==1,qfbcomp(Q,qfbprimeform(-A,3)),Q));
          listput(listed,[ramified_form_key(R),setsearch(lookup,Vec(R))>0])));
      if(vecsort(Vec(expected))!=vecsort(Vec(listed)),error("signed marked relations ",[d,m]));
      n[k]=#listed;sample[k]=sum(i=1,#listed,listed[i][2]));
    my(span=List());for(i=0,2,for(j=0,2,
      my(t=qfbcomp(qfbpow(F1,i),qfbpow(F2,j)));
      for(k=1,#lookup,my(v=lookup[k]);listput(span,Vec(qfbcomp(t,Qfb(v[1],v[2],v[3])))))));
    my(image=#Set(Vec(span))/#lookup,rel=1+2*vecsum(n)/T);
    if(rel*image!=9,error("rank of the marked span"));
    sums+=[1,n[1],n[2],n[3],sample[3],image<T]);
  sums
};
