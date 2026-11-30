\\ Load check-trace-form-classes.gp, check-eisenstein-class-symbol.gp and
\\ check-simplest-cubic-characters.gp first. One modulus works at every depth.
sq_marks(D,J,structure) = {
  my(raw=quadclassunit(-D),a=raw[2],gens=raw[3],unit=Qfb(1,D%2,(D+(D%2)^2)/4));
  if(a!=structure,error("quadratic invariants ",D));
  my(m=apply(u->gcd(3^J,u),a),g=vector(#a,i,qfbpow(gens[i],a[i]/m[i])));
  my(marks=Map(),depth=List());
  forvec(v=vector(#a,i,[0,m[i]-1]),
    if(!vecsum(v),next);
    my(q=unit,order=1);
    for(i=1,#a,q=qfbcomp(q,qfbpow(g[i],v[i]));order=lcm(order,m[i]/gcd(m[i],v[i])));
    q=qfbred(q);my(z=Vec(q),key=[z[1],abs(z[2]),z[3]],level=valuation(order,3));
    if(mapisdefined(marks,key),next);
    if(qfbpow(q,order)!=unit || qfbpow(q,order/3)==unit,error("wrong exact class order"));
    listput(depth,level);mapput(marks,key,#depth)
  );
  for(j=1,J,if(2*sum(i=1,#depth,depth[i]<=j)+1!=prod(i=1,#a,gcd(a[i],3^j)),
    error("incomplete classes modulo inversion ",[D,j])));
  return([marks,Vec(depth)])
};

sq_census(bound,J) = {
  if(J<1,error("positive depth required"));
  my(rows=vector(bound,i,List()),polys=nflist("S3",[1,bound],1));
  for(i=1,#polys,
    my(E=nfinit(polys[i]),D=-E.disc);
    if(D>4 && isfundamental(-D),listput(rows[D],[E,sc_direction_forms(E)]))
  );
  my(stats=matrix(J,5),fields=0,eligible=0,decomp=0,maxq=0,worst=[],sample=List());
  for(D=3,bound,if(isfundamental(-D),
    my(K=bnfinit(quadpoly(-D)),n=#rows[D]);
    if(!bnfcertify(K),error("uncertified quadratic field ",D));
    fields++;my(T=vector(J+1,i,prod(k=1,#K.cyc,gcd(3^i,K.cyc[k]))));
    if(2*n+1!=T[1],error("unramified cubic character count ",D));
    if(!n,next);
    eligible++;my(z=sq_marks(D,J,K.cyc),marks=z[1],depth=z[2],m=#depth);
    my(found=matrix(n,m),left=n*m,q=3,localS=vector(J));
    while(left,
      q=nextprime(q+1);if(kronecker(-D,q)!=1,next);
      my(pr=Vec(qfbprimeform(-D,q)),b=pr[2],cl=Vec(qfbred(Qfb(pr[1],pr[2],pr[3]))));
      if(pr[1]!=q || (b^2+D)%(4*q),error("prime norm representative ",[D,q,pr]));
      my(key=[cl[1],abs(cl[2]),cl[3]],c=0);
      if(!mapisdefined(marks,key,&c),next);
      for(i=1,n,if(!found[i,c],
        my(row=rows[D][i],F=row[2],roots=sc_zero_directions(F,q,b)+sc_zero_directions(F,q,-b));
        my(split=(#idealprimedec(row[1],q)==3),principalResidue=(q%9==1 || q%9==8));
        my(expect=if(principalResidue,6*split,3*(!split)));
        if(roots!=expect,error("sextic roots and cubic splitting ",[D,q,i,roots,expect]));
        decomp++;if(!roots,next);
        found[i,c]=q;left--;
        if(q>maxq,maxq=q;worst=[D,i,depth[c]]);
        for(j=depth[c],J,
          stats[j,1]++;stats[j,2]+=principalResidue;localS[j]+=3*principalResidue-1)
      ))
    );
    for(j=1,J,
      my(cyclic=T[j+1]-T[j],first=T[1]-1);
      if(2*localS[j]!=cyclic-first,error("cyclic moment identity ",[D,j,localS[j],T]));
      stats[j,3]+=localS[j];stats[j,4]+=first;stats[j,5]+=cyclic
    );
    if(D==3299 || D==335 || D==671,listput(sample,[D,T,localS]))
  ));
  print("D <= ",bound,", certified fields = ",fields,", fields of positive 3-rank = ",eligible);
  print("independent prime decompositions = ",decomp,", largest first witness = ",maxq,", [D,row,exact depth] = ",worst);
  print("rows by depth [marked pairs, residues +/-1, signed sum, maps to C3, maps to next cyclic group] = ",stats);
  print("examples [D,successive torsion sizes,signed sums] = ",Vec(sample));
  print("PASS fixed-nine cyclic moments")
};

\\ For other odd primes construct the actual degree-2p field as a ray class
\\ field. This uses a class character and the norm of an ideal modulo p^2.
sq_ray_example(D,p,primeLimit=151,depth=1) = {
  my(K=bnfinit(quadpoly(-D,y),1),i=1);
  if(!isfundamental(-D) || !bnfcertify(K),error("quadratic base"));
  my(m=p^depth,scale=m/p);
  while(i<=#K.cyc && K.cyc[i]%m,i++);
  if(i>#K.cyc,error("missing class character ",[D,p]));
  my(R=bnrinit(K,p^2,1),g=znprimroot(p^2),v=vector(#R.cyc));
  for(j=1,#v,
    my(I=R.gen[j],coords=bnfisprincipal(K,I,0),n=idealnorm(K,I));
    v[j]=(coords[i]-scale*znlog(Mod(n,p^2),g))%m
  );
  my(H=select(h->v*h%m==0*v,subgrouplist(R.cyc,[m])));
  if(#H!=1,error("diagonal subgroup ",[p,D,v]));
  my(P=bnrclassfield(R,H[1],2),F=nfinit(P),disc=-D^m*(p^4/gcd(D,p^2))^(m-scale));
  if(poldegree(P)!=2*m || F.disc!=disc,error("relative twist discriminant ",[p,D,F.disc,disc]));
  my(target=vector(#K.cyc,j,if(j==i,K.cyc[i]/p,0))~,neg=vector(#K.cyc,j,(-target[j])%K.cyc[j])~);
  my(count=0,first=0,q=1,classes=vector(3));
  while(q<primeLimit || !first,
    q=nextprime(q+1);if((2*p*D)%q==0,next);
    my(expected=0,marked=0,a=scale*(znlog(Mod(q,p^2),g)%p),dec=idealprimedec(K,q));
    if(#dec==2,
      my(u=bnfisprincipal(K,dec[1],0));
      marked=(u==target || u==neg);
      expected=m*((u[i]%m==a)+((-u[i])%m==a))
    );
    my(degrees=apply(z->z.f,idealprimedec(F,q)),degreeOne=sum(j=1,#degrees,degrees[j]==1));
    if(degreeOne!=expected,error("ray field splitting ",[p,D,q,degreeOne,expected]));
    classes[1+degreeOne/m]++;count++;
    if(!first && marked && degreeOne,
      first=q;
      if((Mod(q,p^2)^(p-1)==1)!=(target[i]%m==0),error("fixed residue witness"))
    )
  );
  print("p = ",p,", D = ",D,", cyclic invariants = ",K.cyc,", degree = ",poldegree(P),", signed field discriminant = ",disc);
  print("prime decompositions = ",count,", counts with [0,",m,",",2*m,"] degree-one primes = ",classes,", first witness for marked order-p class = ",first);
};

sq_ray_checks() = {
  sq_ray_example(335,3);sq_ray_example(47,5);sq_ray_example(71,7);
  for(k=1,2,
    my(p=if(k==1,5,7),ram=0,higher=0);
    for(D=5,20000,if(isfundamental(-D),
      if(!ram && D%p==0 && qfbclassno(-D)%p==0,ram=D);
      if(!higher && qfbclassno(-D)%p^2==0,
        my(c=quadclassunit(-D)[2]);if(sum(j=1,#c,c[j]%p^2==0),higher=D));
      if(ram && higher,break)
    ));
    if(!ram || !higher,error("coverage of ramification and higher exponents"));
    sq_ray_example(ram,p);sq_ray_example(higher,p)
  );
  print("PASS odd-prime ray fields")
};

sq_deep_ray_checks() = {
  sq_ray_example(199,3,71,2);
  my(example=0);
  for(D=3,10000,if(isfundamental(-D) && qfbclassno(-D)%27==0,
    my(c=quadclassunit(-D)[2]);if(sum(i=1,#c,c[i]%27==0),example=D;break)));
  if(!example,error("missing depth-three example"));
  sq_ray_example(example,3,71,2);
  print("PASS deeper ray fields")
};

\\ Under the varying discriminant cutoff, the local trace density sees
\\ the residue at p but loses its next base-p digit. Verify that every
\\ Fermat quotient receives exactly the same weighted local mass.
sq_fermat_digit_checks(limit) = {
  my(cases=0,profiles=0);
  for(m=1,limit,
    my(modulus=4*m^2,roots=vector(modulus));
    for(h=0,modulus-1,roots[h^2%modulus+1]++);
    foreach([3,5,7],p,for(j=1,2,
      my(k=p^j,L=lcm(8*m,p^2),mass=vector(p));
      for(a=1,L,if(gcd(a,L)==1,
        my(s=lift(4*Mod(a,modulus)^k),digit=(lift(Mod(a,p^2)^(p-1))-1)/p);
        mass[digit+1]+=roots[s+1]+roots[(s+m^2)%modulus+1];cases++
      ));
      if(mass!=vector(p,t,eulerphi(L)*modulus/(p*m^2)),error("Fermat digit mass ",[m,p,k,mass]));
      profiles++
    ))
  );
  print("local moduli through ",limit,", [modulus,prime,exponent] profiles = ",profiles,", weighted unit residues = ",cases);
  print("PASS equal local Fermat digit masses")
};

\\ Count actual fields and mark them by the Fermat quotient of their
\\ least witness in the stated interval. Optionally compare every
\\ trace pair to direct composition of quadratic ideal classes.
sq_fermat_field_interval(Y,X,p,k,direct=0) = {
  my(qs=primes([Y+1,2*Y]),seen=Map(),pairs=vector(p),distinct=vector(p),freq=vector(p),tests=0);
  for(i=1,#qs,my(q=qs[i]);if(q==p,next);
    my(bin=(lift(Mod(q,p^2)^(p-1))-1)/p+1,M=q^k,small=trace_field_set(q,k/p),found=Map());freq[bin]++;
    for(h=1,sqrtint(4*M),if(h%q,
      my(D=-quaddisc(h^2-4*M));
      if(D<=X && !mapisdefined(small,D),
        if(mapisdefined(found,D),error("duplicate trace"));
        mapput(found,D,1);pairs[bin]++;
        if(!mapisdefined(seen,D),mapput(seen,D,q);distinct[bin]++)
      )
    ));
    if(direct,for(D=3,X,if(isfundamental(-D),
      my(hit=0);if(kronecker(-D,q)==1,
        my(Q=qfbprimeform(-D,q),unit=Qfb(1,D%2,(D+D%2)/4));
        hit=(qfbpow(Q,k)==unit && qfbpow(Q,k/p)!=unit)
      );
      if(hit!=mapisdefined(found,D),error("marked interval ",[p,k,D,q]));tests++
    )))
  );
  if(vecsum(distinct)!=#seen,error("distinct field count"));
  print("p = ",p,", k = ",k,", Y = ",Y,", X = ",X,", prime counts by digit = ",freq);
  print("prime-field pairs = ",pairs,", fields by least interval prime = ",distinct,", independent tests = ",tests);
};
