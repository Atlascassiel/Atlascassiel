\\ Verify proposed finite subgroups of four imaginary quadratic class groups by exact form composition.

certify_subgroup(d,orders,forms) = {
  if(!isfundamental(-d) || #orders!=#forms || !#forms,error("bad quadratic subgroup input"));
  my(fd=factor(d));
  if(d%4!=3 || factorback(fd)!=d || vecmax(Vec(fd[,2]))!=1,error("discriminant factorization"));
  for(j=1,matsize(fd)[1],if(!isprime(fd[j,1]),error("unproved discriminant prime")));
  my(one=qfbpow(forms[1],0),size=prod(i=1,#orders,orders[i]),primes=factor(size)[,1]);
  for(i=1,#forms,
    my(q=Vec(forms[i]));
    if(q[2]^2-4*q[1]*q[3]!=-d || gcd(q)!=1 || qfbred(forms[i])!=forms[i] ||
       qfbpow(forms[i],orders[i])!=one,error("invalid reduced form or order relation"))
  );
  for(j=1,#primes,
    my(p=primes[j],basis=List());
    for(i=1,#forms,if(orders[i]%p==0,listput(basis,qfbpow(forms[i],orders[i]/p))));
    if(#basis==1,
      if(basis[1]==one,error("prime component has too small an order")),
      my(group=[one]);
      for(i=1,#basis,
        my(new=List(),g=one);
        for(e=0,p-1,
          for(k=1,#group,listput(new,qfbcomp(g,group[k])));
          g=qfbcomp(g,basis[i])
        );
        group=Set(Vec(new));
        if(#group!=p^i,error("dependent prime components ",[d,p,i]))
      )
    )
  );
  return(size)
};

inspect_group(d,orders,forms) = {
  my(size=certify_subgroup(d,orders,forms),three=vector(#orders,i,valuation(orders[i],3)));
  print("certified subgroup [d,size,orders,3-valuations,forms] ",
        [d,size,orders,three,vector(#forms,i,Vec(forms[i]))])
};

cube_mark(K,d,label) = {
  my(a=label[1],b=label[2],r=gcd(a,d));
  my(I=idealhnf(K,a,'y+(b-1)/2),J=idealpow(K,I,3)/r,n=a^3/r^2);
  if(idealnorm(K,J)!=n || J[2,2]!=1 || denominator(J)!=1,error("primitive cube"));
  my(second=lift(nfbasistoalg(K,J[,2])),sign=polcoef(second,1));
  my(B=(2*sign*polcoef(second,0)+1)%(2*n),digits=contfrac(B/(2*n)));
  if(abs(sign)!=1 || (B^2+d)%(4*n),error("cube basis"));
  my(p0=0,p=1,q0=1,q=0);
  for(i=1,#digits-1,
    my(pn=digits[i]*p+p0,qn=digits[i]*q+q0,u=B*qn-2*n*pn);
    if(u^2+d*qn^2==4*n,
      my(h=digits[i+1],excess=2*n/(qn*abs(u))-h);
      if(excess<0 || excess>=2,error("continued fraction verification"));
      return([a,b,h,abs(u),qn])
    );
    p0=p;p=pn;q0=q;q=qn
  );
  error("missing principal cube generator")
};

pair_label(F) = [component(F,1),abs(component(F,2)),component(F,3)];

inspect_digits(d,orders,forms,T,s,v) = {
  if(d%4!=3,error("examples require discriminant 1 mod 4"));
  my(K=nfinit('y^2-'y+(1+d)/4),one=qfbpow(forms[1],0),basis=List());
  for(i=1,#forms,if(orders[i]%3==0,listput(basis,qfbpow(forms[i],orders[i]/3))));
  my(labels=List());
  for(k=1,3^#basis-1,
    my(F=one,code=k);
    for(i=1,#basis,F=qfbcomp(F,qfbpow(basis[i],code%3));code=code\3);
    if(F==one || qfbpow(F,3)!=one,error("wrong socle element"));
    listput(labels,pair_label(F))
  );
  labels=Set(Vec(labels));
  if(2*#labels+1!=3^#basis,error("inverse pairs"));
  my(a=4*s^2+4*s*v-v^2,b=6*s*v+5*v^2,
     z=20*s^3+18*s^2*v-11*s*v^2-39*v^3,u=-12*s^3+2*s^2*v+29*s*v^2+45*v^3);
  if(z^2+d!=4*a^3 || u^2+d!=4*b^3,error("wrong distinguished field"));
  my(f=qfbred(Qfb(a,z,a^2)),g=qfbred(Qfb(b,u,b^2)));
  my(plane=Set([pair_label(f),pair_label(g),pair_label(qfbcomp(f,g)),pair_label(qfbcomp(f,qfbpow(g,-1)))]));
  if(#plane!=4 || #setminus(plane,labels),error("distinguished plane absent"));
  my(visible=0);
  for(i=1,#labels,
    my(mark=cube_mark(K,d,labels[i]),in_plane=if(setsearch(plane,labels[i]),1,0));
    my(kept=if(mark[3]^2<=T^2*d,1,0));
    if(in_plane && kept,error("distinguished plane digit below threshold"));
    visible+=kept;
    print("pair [d,least norm,abs b,digit,abs x,v,in plane,visible] ",concat(concat([d],mark),[in_plane,kept]))
  );
  print("complete [d,T,rank,pairs,visible,hidden] ",[d,T,#basis,#labels,visible,#labels-visible])
};

run_groups() = {
  my(records=[
    [140595439162833203,[22530954,6],[Qfb(121964837,49225749,293155423),Qfb(139718229,-119059901,276933619)],8,986,307],
    [860811122179340923,[64200807,3],[Qfb(472869101,309634453,505787233),Qfb(6142133,-2230643,35037343621)],16,1616,503],
    [12452452498564624787,[164153706,6],[Qfb(1879,493,1656792509122521),Qfb(1634102407,-885132309,2024951381)],32,3242,1009],
    [527389215006478795627,[93596148,6,6],[Qfb(2621,509,50304198302792737),Qfb(8617274567,-2506351787,15482592847),Qfb(8396966957,-7707705025,17470532359)],64,7522,2341]
  ]);
  for(i=1,#records,my(t=records[i]);inspect_group(t[1],t[2],t[3]));
  print("PASS exact orders and independence of the supplied quadratic form generators");
  for(i=1,#records,my(t=records[i]);inspect_digits(t[1],t[2],t[3],t[4],t[5],t[6]));
  print("PASS all inverse pairs, their distinguished plane and their actual following digits")
};
iferr(run_groups(),err,print("FAILED ",err);quit(1));
quit(0);
