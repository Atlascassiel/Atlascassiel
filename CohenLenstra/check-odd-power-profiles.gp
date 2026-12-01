\\ Run with gp -qf check-odd-power-profiles.gp </dev/null.
\\ The first four routines implement the profile solely with integer operations.

reduced_inverse_pair(d,a,b,with_coordinate=0) = {
  my(i=0,j=1);
  while(1,
    my(center=(b+a)%(2*a)-a);
    j+=((center-b)/(2*a))*i; b=center;
    if((b^2+d)%(4*a),error("nonintegral form"));
    my(c=(b^2+d)/(4*a));
    if(c>=a,return(if(with_coordinate,[a,abs(b),abs(i)],[a,abs(b)])));
    my(old=i);i=j;j=-old;
    a=c; b=-b
  )
};

odd_power(d,label,k,with_coordinate=0) = {
  if(k<1 || k%2==0,error("expected positive odd power"));
  my(a=label[1],b=label[2], e=d%2, c0=(d+e^2)/4);
  my(t=(b-e)/2, r=gcd(a,d), s=a/r);
  if(!issquarefree(r) || gcd(r,s)!=1,error("ramified content ",[d,label]));
  if(s==1,return(reduced_inverse_pair(d,r,2*t+e,with_coordinate)));
  my(u=t%s, level=1, q=s);
  while(level<k,
    level=min(k,2*level); q=s^level;
    my(F=u^2+e*u+c0, deriv=2*u+e);
    if(gcd(deriv,q)!=1,error("singular split root ",[d,label]));
    u=(u-F*lift(1/Mod(deriv,q)))%q
  );
  my(T=t+r*lift(Mod(u-t,q)/Mod(r,q)), H=r*q);
  if((T^2+e*T+c0)%H,error("bad lifted root ",[d,label,k]));
  return(reduced_inverse_pair(d,H,2*T+e,with_coordinate))
};

inverse_orbits(d) = {
  my(L=List());
  for(a=1,sqrtint(d\3),for(b=0,a,
    if((b^2+d)%(4*a)==0 && b^2+d>=4*a^2,listput(L,[a,b]))
  ));
  return(Vec(L))
};

profile_from_powers(edges,root,levels) = {
  my(where=vector(#edges,i,i), T=vector(levels+1));
  T[1]=1;
  for(j=1,levels,
    where=vector(#edges,i,edges[where[i]]);
    T[j+1]=2*sum(i=1,#edges,where[i]==root)-1
  );
  return(T)
};

check_profile_field(d,primes,levels) = {
  my(nodes=inverse_orbits(d), index=Map(), root, cyc=quadclassunit(-d)[2]);
  my(report=vector(#primes,i,vector(6)), tested=0, ram=0, two=0);
  for(i=1,#nodes,mapput(index,nodes[i],i));
  root=mapget(index,[1,d%2]);
  for(h=1,#primes,
    my(p=primes[h], edges=vector(#nodes));
    for(i=1,#nodes,
      my(a=nodes[i][1],b=nodes[i][2], ours=odd_power(d,nodes[i],p));
      my(Q=qfbpow(Qfb(a,b,(b^2+d)/(4*a)),p));
      if(ours!=[component(Q,1),abs(component(Q,2))],error("power map differs ",[d,p,nodes[i]]));
      edges[i]=mapget(index,ours);
      tested++; if(gcd(a,d)>1,ram++); if(a%2==0,two++)
    );
    my(T=profile_from_powers(edges,root,levels));
    for(j=0,levels,if(T[j+1]!=prod(i=1,#cyc,gcd(cyc[i],p^j)),error("kernel size ",[d,p,j])));
    my(targets=[[],[1],[1,1],[2],[2,1],[3]], V=List());
    for(i=1,#cyc,my(w=valuation(cyc[i],p)); if(w,listput(V,w)));
    my(actual=vecsort(Vec(V),,4));
    for(i=1,#targets,
      my(g=targets[i], e=if(#g,g[1],0), match=1);
      for(j=1,e+1,if(T[j+1]!=p^sum(t=1,#g,min(j,g[t])),match=0));
      if(match!=(actual==g),error("bounded shape ",[d,p,g,actual,T]));
      report[h][i]=match
    )
  );
  return([tested,ram,two,report])
};

run_profiles() = {
  my(primes=[3,5,7,11], levels=4, report=vector(#primes,i,vector(6)));
  my(tests=0,ram=0,two=0,fields=0);
  for(d=5,4000,
    if(!isfundamental(-d),next);
    my(K=check_profile_field(d,primes,levels));
    tests+=K[1];ram+=K[2];two+=K[3];report+=K[4];fields++
  );
  print("all fields through 4000 ",[fields,tests,ram,two,report]);
  my(cases=[4027,9748,31271,45119,89923], deep=0);
  for(i=1,#cases,
    my(d=cases[i]);
    if(!isfundamental(-d),error("invalid example ",d));
    my(K=check_profile_field(d,[3,5,7,11,17],6));
    deep+=K[1]
  );
  print("additional deep fields ",[#cases,deep]);
  print("PASS elementary odd-power profiles")
};

coordinate_census(X,k) = {
  my(marks=0, primitive_one=0, raw_one=0, fields_one=0, small=0, ram=0, maxv=0);
  for(d=X+1,2*X,if(isfundamental(-d),
    my(nodes=inverse_orbits(d), hit=0);
    for(i=2,#nodes,
      my(a=nodes[i][1],b=nodes[i][2],r=gcd(a,d),P=odd_power(d,nodes[i],k,1),direct=0,x);
      if(issquare(4*a^k-d,&x) && x>0 && abs((x+a)%(2*a)-a)==b,direct=1);
      if(P[1]!=1,if(direct,error("missed norm-one conductor ",[d,a,k]));next);
      my(v=P[3], y=r^((k-1)/2)*v);
      if(!v || !issquare(4*a^k-d*y^2,&x) || !x,error("bad generator coordinate ",[d,a,k,v]));
      if((y==1)!=direct,error("conductor-one comparison ",[d,a,b,k]));
      marks++; maxv=max(maxv,v); if(v==1,primitive_one++);
      if(r>1,ram++); if(y==1,raw_one++;hit=1);
      if(v^8<=X,small++)
    );
    fields_one+=hit
  ));
  print("coordinate census ",[X,k,marks,primitive_one,raw_one,fields_one,small,ram,maxv])
};

\\ Test the local conditions from the pair-counting proof on actual classes.
\\ The entries of the report count pairs, common norms, ramification in
\\ either norm, cube ratios, overlapping moduli, and origin-only primes.
lattice_pair_census(X,k) = {
  my(rep=vector(6), sample=[], same=[], hist=vector(4));
  for(d=X+1,2*X,if(isfundamental(-d),
    my(cyc=quadclassunit(-d)[2],T=prod(i=1,#cyc,gcd(cyc[i],k)));
    if(T<=3,next);
    my(nodes=inverse_orbits(d), L=List());
    for(i=2,#nodes,
      my(a=nodes[i][1],P=odd_power(d,nodes[i],k,1));
      if(P[1]!=1,next);
      my(y=gcd(a,d)^((k-1)/2)*P[3],x);
      if(!issquare(4*a^k-d*y^2,&x) || !x || !y,error("bad power mark"));
      listput(L,[a,x,y])
    );
    if(2*#L+1!=T,error("missing orbit ",[d,k]));
    for(i=1,#L-1,for(j=i+1,#L,
      my(a=L[i][1],b=L[j][1],x=L[i][2],u=L[j][2],g=gcd(L[i][3],L[j][3]));
      my(m=L[i][3]/g,n=L[j][3]/g,f=n*x-m*u,overlap=0,origin=0);
      if(!f || (n*x+m*u)*f!=4*(n^2*a^k-m^2*b^k),error("degenerate pair"));
      if((f^2-4*n^2*a^k)%m || (f^2-4*m^2*b^k)%n,error("power residue"));
      my(factors=factor(m*n*abs(f))[,1]);
      for(l=1,#factors,
        my(q=factors[l]);
        if(q==2,next);
        if(f%q,next);
        if((n^2*a^k-m^2*b^k)%q,error("homogeneous residue"));
        if(m%q==0,if(a%q,error("first overlap"));overlap=1;next);
        if(n%q==0,if(b%q,error("second overlap"));overlap=1;next);
        my(slope=(Mod(n,q)/Mod(m,q))^2);
        if(slope^((q-1)/gcd(k,q-1))!=1,
          if(a%q || b%q,error("nonzero point with no slope"));
          origin=1;
          if(!#sample,sample=[d,k,a,b,m,n,f,q])
        )
      );
      rep[1]++; if(gcd(a,b)>1,rep[2]++); if(gcd(a*b,d)>1,rep[3]++);
      if(ispower(m,k) && ispower(n,k),rep[4]++);
      rep[5]+=overlap; rep[6]+=origin;
      if(a==b && !#same,same=[d,k,a,b,m,n,f]);
      if((a*b)^6<=X^5,hist[1]++);
      if((a*b)^5<=X^4,hist[2]++);
      if(k==3 && a^3<=X && b^9<=X^4,hist[3]++);
      if(!ispower(m,k) || !ispower(n,k),hist[4]++)
    ))
  ));
  print("actual lattice pairs ",[X,k,rep,hist,sample,same])
};

run_all_profiles() = {
  run_profiles();
  coordinate_census(4000,3);
  coordinate_census(12000,3);
  coordinate_census(4000,5);
  coordinate_census(1500,9);
  print("PASS marked conductor coordinates")
};
run_all_profiles();
lattice_pair_census(4000,3);
lattice_pair_census(12000,3);
lattice_pair_census(30000,3);
lattice_pair_census(65536,3);
lattice_pair_census(1800,5);
print("PASS lattice conditions on actual pairs");
