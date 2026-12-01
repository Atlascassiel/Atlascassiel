\\ One class with least norm j is counted for each reduced form, including its orientation.

least_norm(Q) = Vec(qfbred(Q))[1];

\\ Generate every reduced form up to conjugation. The second entry restores orientation.
reduced_rows(d) = {
  my(rows=List());
  forstep(b=d%2,sqrtint(d\3),2,
    my(t=(d+b^2)/4);
    fordiv(t,a,
      my(c=t/a);
      if(b<=a && a<=c,listput(rows,[Qfb(a,b,c),if(b==0 || b==a || a==c,1,2)]))
    )
  );
  return(Vec(rows))
};

\\ 1 and 2 are totally split and inert in the cubic, 3 ramified, 4 partially split.
cubic_types(poly,D,primes,J) = {
  my(types=vector(J),pd=poldisc(poly),K=0);
  for(i=1,#primes,
    my(p=primes[i], symbol=kronecker(D,p), inert);
    if(symbol==0,types[p]=3;next);
    if(symbol==-1,types[p]=4;next);
    if(pd%p,inert=polisirreducible(Mod(1,p)*poly),
       if(K==0,K=nfinit(poly));inert=(idealprimedec(K,p)[1].f==3));
    types[p]=if(inert,2,1)
  );
  return(types)
};

trace_value(types,powers) = {
  my(w=1);
  for(i=1,matsize(powers)[1],
    my(p=powers[i,1],e=powers[i,2]);
    w*=if(types[p]==1,2,if(types[p]==2,if(e%3,-1,2),if(types[p]==3 && e==1,1,0)));
    if(!w,break)
  );
  return(w)
};

cubic_sums(X,J,factors) = {
  my(vals=vector(X),ps=primes([2,J]),polys=nflist("S3",[X+1,2*X],1),n=0);
  for(i=1,#polys,
    my(D=nfdisc(polys[i]));
    if(!isfundamental(D),next);
    n++; my(t=cubic_types(polys[i],D,ps,J),idx=-D-X);
    if(!vals[idx],vals[idx]=vector(J));
    vals[idx]+=vector(J,j,2*trace_value(t,factors[j]))
  );
  return([vals,n])
};

ordinary_and_diagonal(d,ff) = {
  my(z=1,h=1);
  for(i=1,matsize(ff)[1],
    my(p=ff[i,1],e=ff[i,2],v=kronecker(-d,p));
    z*=if(v==1,2,if(v==0 && e==1,1,0));
    h*=if(v==1 && e%3==0,2,if(v==0 && e==1,1,0))
  );
  return([z,h])
};

compare_window(X,J) = {
  if(4*J^2>=X,error("targets must have unique small primitive ideals"));
  my(ff=vector(J,j,factor(j)),data=cubic_sums(X,J,ff),trace=data[1]);
  my(fields=0,classes=0,zero=0,ordinary=vector(J),powers=vector(J),diag=vector(J));
  for(d=X+1,2*X,
    if(!isfundamental(-d),next);
    fields++;
    my(id=vector(J),ret=vector(J),hor=vector(J),rows=reduced_rows(d));
    for(i=1,#rows,
      my(Q=rows[i][1],wt=rows[i][2],a=Vec(Q)[1],j=least_norm(qfbpow(Q,3)));
      my(r=gcd(a,d),norm=a^3/r^2);
      classes+=wt;
      if(a<=J,id[a]+=wt);
      if(j<=J,ret[j]+=wt);
      if(norm<=J,
        if(j!=norm,error("small primitive cube has different least norm ",[d,a,j,norm]));
        hor[norm]+=wt)
    );
    if(ret[1]==1,zero++;if(ret!=id,error("cubing permutation ",d)));
    my(frob=if(type(trace[d-X])=="t_VEC",trace[d-X],vector(J)));
    if(ret-id!=frob,error("class powers and cubic Frobenius disagree ",[d,ret-id,frob]));
    for(j=1,J,
      if(ordinary_and_diagonal(d,ff[j])!=[id[j],hor[j]],
         error("primitive ideals or rational directions ",[d,j,id[j],hor[j]]))
    );
    ordinary+=id; powers+=ret; diag+=hor
  );
  if(powers[1]-ordinary[1]!=2*data[2],error("Hasse mean check"));
  print("X=",X," J=",J," fields=",fields," classes=",classes," zeroThree=",zero," cubicFields=",data[2]);
  print("all j <= J [ordinary, cube, diagonal, returningCube-ordinary] ",
        [vecsum(ordinary),vecsum(powers),vecsum(diag),vecsum(powers-diag-ordinary)]);
  for(j=1,min(J,9),print("j=",j," [ordinary,cube,diagonal] ",[ordinary[j],powers[j],diag[j]]))
};

\\ Last regular convergent whose denominator is at most cap, including a terminal rational.
last_convergent(num,den,cap) = {
  my(pp=0,p=1,qq=1,q=0);
  while(den,
    my(a=num\den, pn=a*p+pp, qn=a*q+qq);
    if(qn>cap,break);
    my(rem=num%den); num=den; den=rem; pp=p;p=pn;qq=q;q=qn
  );
  return([p,q])
};

short_power(K,d,Q,k,J,with_basis=0) = {
  my(v=Vec(Q),a=v[1],b=v[2],e=d%2,r=gcd(a,d));
  my(I=idealhnf(K,a,'t+(b-e)/2),power=idealpow(K,I,k)/r^((k-1)/2),n=idealnorm(K,power));
  if(n!=r*(a/r)^k || power[1,1]!=n || power[2,2]!=1 || power[2,1],
     error("primitive ideal power ",[d,v,k]));
  if(n<=J,return([n,0,0,n]));
  my(cap=sqrtint((4*n*J)\d));
  if(!cap,return([0,0,0,n]));
  my(second=lift(nfbasistoalg(K,power[,2])),y=polcoef(second,1));
  if(abs(y)!=1,error("basis orientation ",[d,Q,power,second]));
  my(B=(2*y*polcoef(second,0)+e)%(2*n));
  if((B^2+d)%(4*n),error("lifted root ",[d,a,k,n,B]));
  my(pq=last_convergent(B,2*n,cap), m=pq[1],q=pq[2],u=B*q-2*n*m);
  my(h=(u^2+d*q^2)/(4*n));
  if(denominator(h)!=1 || gcd(m,q)!=1,error("integral primitive represented value ",[d,a,k,n,B,m,q,h]));
  if(with_basis,return([if(h<=J,h,0),u,q,n,B,m]));
  return([if(h<=J,h,0),u,q,n])
};

check_convergents() = {
  my(ds=[23,47,87,6583,27156,62527,521039],levels=[3,5,9],nc=0,nonreal=0,ram=0,rect=0,best=[]);
  for(l=1,#levels,for(i=1,#ds,
    my(k=levels[l],d=ds[i],e=d%2,K=nfinit('t^2-e*'t+(d+e)/4));
    my(J=max(1,sqrtint(d-1)\4),rows=reduced_rows(d));
    if(16*J^2>=d,error("convergent threshold ",d));
    for(j=1,#rows,forstep(sgn=-1,1,2,
      my(v=Vec(rows[j][1]), Q=Qfb(v[1],sgn*v[2],v[3]), ref=least_norm(qfbpow(Q,k)));
      if(sgn==-1 && rows[j][2]==1,next);
      my(test=short_power(K,d,Q,k,J),one=short_power(K,d,Q,k,1));
      if(test[1]!=if(ref<=J,ref,0) || one[1]!=(ref==1),error("last convergent ",[d,v,k,J,ref,test,one]));
      if(one[4]>1 && one[3]>0,
        if((one[2]^2<=4*one[4])!=(ref==1),error("rectangle criterion ",[d,v,k,one]));
        rect++
      );
      nc++; if(test[1] && test[3],nonreal++;if(gcd(v[1],d)>1,ram++));
      if(k==3 && d==6583 && v[1]==28 && v[2]==5 && sgn==1,best=[d,v,k,J,ref,test,one])
    ))
  ));
  print("continued-fraction comparisons=",nc," nonhorizontal short returns=",nonreal,
        " ramified inputs among returns=",ram," principal rectangle comparisons=",rect);
  print("example [d, form, k, J, least norm, J test, principal test] ",best)
};

cutoff_failure(d,T,expected) = {
  my(e=d%2,K=bnfinit('t^2-e*'t+(d+e)/4),cyc=K.cyc);
  if(!isfundamental(-d) || !bnfcertify(K) || prod(i=1,#cyc,gcd(3,cyc[i]))!=9,
     error("certified quadratic class group ",d));
  my(rows=reduced_rows(d),marks=List(),kept=0);
  for(i=1,#rows,
    my(Q=rows[i][1],qf=Vec(Q));
    if(qf[1]==1 || least_norm(qfbpow(Q,3))!=1,next);
    if(rows[i][2]!=2,error("nontrivial cubic class on boundary"));
    my(z=short_power(K,d,Q,3,1,1),u=z[2],v=z[3],n=z[4],B=z[5],m=z[6],h=0);
    if(z[1]!=1 || gcd(v,n)!=1,error("primitive principal ideal generator"));
    my(cf=contfrac(B/(2*n)),p0=0,p=1,q0=1,q=0);
    for(l=1,#cf,
      my(pn=cf[l]*p+p0,qn=cf[l]*q+q0);
      if(pn==m && qn==v,
        if(l==#cf,error("terminal principal convergent"));
        h=cf[l+1];break);
      p0=p;p=pn;q0=q;q=qn
    );
    if(!h || 2*n/(v*abs(u))-h<0 || 2*n/(v*abs(u))-h>=2,error("next digit ",[d,Q,h]));
    kept+=(h^2<=T^2*d);
    listput(marks,[qf[1],qf[2],h,abs(u),v])
  );
  if(kept!=1 || vecsort(Vec(marks))!=expected,error("rank-two cutoff witness ",[d,kept,marks]));
  print("certified cutoff witness [d,T,class group,kept,forms with digit and generator] ",
        [d,T,cyc,kept,expected])
};

run_checks() = {
  compare_window(4096,13);
  compare_window(16384,28);
  compare_window(65536,48);
  check_convergents();
  cutoff_failure(787355,8,[[121,83,168719,7,3],[171,161,3551,563,5],[429,269,8895,17749,1],[429,347,8452,934,20]]);
  cutoff_failure(12966639,16,[[148,23,281894,23,1],[235,129,61215,212,2],[373,271,76767,338,4],[1680,1239,3922,5481,1]])
};
iferr(run_checks(),err,print("FAILED ",err);quit(1));
print("PASS reduced class powers, primitive ideals, cubic field splitting and continued fractions");
quit(0);
