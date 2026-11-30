\\ Compare the local law with all lifts of the trace at each residue.
\\ At exact positive valuation s the first remaining unit digit is uniform.
prl_local(l,k,R) = {
  if(l==2 || !isprime(l) || k%2==0 || R<2,error("expected odd inputs"));
  my(L=l^R,P=l^2,tests=0);
  for(q=1,P,if(q%l,
    my(sign=kronecker(q,l),c=lift(4*Mod(q,L)^k),tab=matrix(R,2),tail=0);
    for(h=0,L-1,
      my(z=(h^2-c)%L);
      if(!z,tail++;next);
      my(s=valuation(z,l),unit=kronecker(z/l^s,l));
      tab[s+1,(3+unit)/2]++;tests++
    );
    my(roots=1+sign);
    if(tail!=roots,error("tail root count ",[l,k,q,R]));
    if(tab[1,1]!=(l-roots+1)/2*l^(R-1) || tab[1,2]!=(l-roots-1)/2*l^(R-1),error("unramified base"));
    for(s=1,R-1,
      my(n=roots*(l-1)/2*l^(R-s-1));
      if(tab[s+1,1]!=n || tab[s+1,2]!=n,error("unit digit ",[l,k,q,s]))
    );
    tests+=tail
  ));
  print("[ell, k, trace modulus, exact unit-trace comparisons] = ",[l,k,L,tests])
};

\\ Choose the least eligible q in (Y,2Y] separately in every field.
\\ Columns split/inert/ramified refer to K, rows to the sign of (q/ell).
prl_fields(Y,X,k,p,ells,direct=0) = {
  my(Q=primes([Y+1,2*Y]),seen=Map(),rows=vector(#ells,i,matrix(2,3)),joint=Map(),digits=vector(p^2),tests=0);
  for(a=1,#Q,
    my(q=Q[a],H=q^k,smaller=trace_field_set(q,k/p),atq=Map());
    if(q==p || vecmin(ells)<=0 || sum(i=1,#ells,q==ells[i]),error("remove the finitely many local primes first"));
    for(h=1,sqrtint(4*H),if(h%q,
      my(D=-quaddisc(h^2-4*H));
      if(D>X || mapisdefined(smaller,D),next);
      if(mapisdefined(atq,D),error("duplicate prime-field trace"));
      mapput(atq,D,1);
      if(mapisdefined(seen,D),next);
      mapput(seen,D,q);digits[q%p^2+1]++;
      my(code=vector(#ells),n=0);
      for(i=1,#ells,
        my(l=ells[i],sgn=kronecker(q,l),type=kronecker(-D,l),row=(sgn+3)/2,col=if(type==1,1,if(type==-1,2,3)));
        if(sgn==-1 && type==0,error("nonsquare norm above a ramified prime ",[q,l,D]));
        rows[i][row,col]++;code[i]=3*(row-1)+col
      );
      mapisdefined(joint,code,&n);mapput(joint,code,n+1)
    ));
    if(direct,for(D=3,X,if(isfundamental(-D),
      my(hit=0);if(kronecker(-D,q)==1,
        my(P=qfbprimeform(-D,q),unit=Qfb(1,D%2,(D+D%2)/4));
        hit=(qfbpow(P,k)==unit && qfbpow(P,k/p)!=unit)
      );
      if(hit!=mapisdefined(atq,D),error("direct field census ",[q,k,D]));tests++
    )))
  );
  print("[Y,X,p,k,distinct fields,direct tests] = ",[Y,X,p,k,#seen,tests]);
  for(i=1,#ells,print("ell = ",ells[i],", rows [nonsquare,square], columns [split,inert,ramified] = ",rows[i]));
  print("prime residues indexed from 0 through p^2-1 = ",digits,", observed joint local patterns = ",#joint);
};

prl_checks() = {
  foreach([3,5,7,11],l,foreach([3,5,9],k,prl_local(l,k,4)));
  prl_fields(24,40000,3,3,[3,5,7],1);
  prl_fields(500,30000000,3,3,[3,5,7,11]);
  print("PASS local prime and discriminant law")
};

prl_dickson(k,q) = {
  my(a=2,b=x);
  for(i=2,k,my(c=x*b-q*a);a=b;b=c);
  return(b)
};

prl_affine_degrees(k,q,shift) = {
  my(seen=vector(k),degrees=List());
  for(i=0,k-1,if(!seen[i+1],
    my(j=i,len=0);while(!seen[j+1],seen[j+1]=1;len++;j=(q*j+shift)%k);
    listput(degrees,len)
  ));
  return(vecsort(Vec(degrees)))
};

prl_mirror_fields(Y,X,p,k,sampleLimit) = {
  my(seen=Map(),stats=Map(),tested=Map(),comparisons=0,nfTests=0,pairs=0,tv=0.,sample=List());
  forprime(q=Y+1,2*Y,
    if(q==p || q==2,next);
    my(kq=q^k,low=trace_field_set(q,k/p),g=lift(znprimroot(q)),a=1,table=vector(q-1),counts=vector(q-1));
    for(v=0,q-2,
      my(aff=prl_affine_degrees(k,q,v),fac=factormod(x^k-a,q),degs=vecsort(apply(poldegree,Vec(fac[,1]))));
      if(aff!=degs || vecmin(Vec(fac[,2]))!=1 || vecmax(Vec(fac[,2]))!=1,error("affine Frobenius ",[q,k,a]));
      table[a]=degs;comparisons++;a=a*g%q
    );
    my(P=prl_dickson(k,q));
    for(h=1,sqrtint(4*kq),if(h%q,
      my(D=-quaddisc(h^2-4*kq));if(D>X || mapisdefined(low,D),next);
      counts[h%q]++;pairs++;
      if(mapisdefined(seen,D),next);
      mapput(seen,D,q);my(t=table[h%q],digit=(lift(Mod(q,p^2)^(p-1))-1)/p,ct=vector(p));
      mapisdefined(stats,t,&ct);ct[digit+1]++;mapput(stats,t,ct);
      my(z=0);mapisdefined(tested,t,&z);
      if(z<sampleLimit,
        my(pol=P-h);
        if(!polisirreducible(pol) || polsturm(pol)!=k,error("degree and real embeddings ",[q,h,D]));
        my(F=nfinit(pol),dec=idealprimedec(F,q));
        if(vecsort(apply(y->y.f,dec))!=t || vecmax(apply(y->y.e,dec))!=1,error("actual field splitting"));
        mapput(tested,t,z+1);nfTests++;
        if(z==0,listput(sample,[D,q,h,k,t]))
      )
    ));
    my(avg=vecsum(counts)/(q-1));tv+=sum(i=1,q-1,abs(counts[i]-avg))/2
  );
  print("[Y,X,p,k,prime-field pairs,distinct fields,binomial factorizations,field decompositions] = ",[Y,X,p,k,pairs,#seen,comparisons,nfTests]);
  print("rows [residue degrees, counts by Fermat digit] = ",Mat(stats));
  print("examples [D,q,trace,k,residue degrees] = ",Vec(sample));
  print("mean total variation from uniform trace on units at each prime, weighted by pair counts = ",precision(tv/pairs,8))
};

prl_mirror_checks() = {
  prl_mirror_fields(24,40000,3,3,6);
  prl_mirror_fields(10,30000,5,5,4);
  prl_mirror_fields(8,13000,7,7,3);
  prl_mirror_fields(6,20000,3,9,3);
  prl_mirror_fields(500,30000000,3,3,0);
  print("PASS representing prime in the trace fields")
};

prl_affine_masses() = {
  my(total=0);
  foreach([3,5,7],p,for(e=1,3,
    my(k=p^e,phi=eulerphi(k),m=vector(3),n=0);
    for(u=1,k,if(u%p,
      my(weight=if(kronecker(u,p)==1,p+2,p)/((p+1)*phi*k));
      for(b=0,k-1,
        my(v=prl_affine_degrees(k,u,b));
        m[1]+=weight*(#v==k);m[2]+=weight*(#v==1);m[3]+=weight*(v[1]==1);n++
      )
    ));
    my(A=(p+2)/(p^2-1),expected=[(p+2)/((p+1)*k*phi),(p+2)/(p*(p+1)),1-A*(p-p^(1-2*e))/(p+1)]);
    if(m!=expected,error("affine limiting masses ",[p,e,m,expected]));
    print("[p,e,permutations,split,inert,at least one degree-one prime] = ",concat([p,e,n],m));total+=n
  ));
  print("PASS exact affine probabilities, permutations = ",total)
};
