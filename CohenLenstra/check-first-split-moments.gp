\\ Exact renewal calculation for actual prime pools. No random trials.

list_moment(table, powers) = {
  my(n=#powers,full=sum(i=1,n,if(powers[i],2^(i-1),0)));
  my(values=vector(full+1));values[1]=1;
  for(mask=1,full,
    if(bitand(full,mask)!=mask,next);
    my(total=0,mass=0);
    for(j=1,matsize(table)[1],
      my(row=table[j,1],weight=table[j,2],hit=0,factor=1);
      for(i=1,n,if(bittest(mask,i-1) && row[i]!=0,
        hit+=2^(i-1);factor*=row[i]^powers[i]));
      if(hit,mass+=weight;total+=weight*factor*values[1+mask-hit]));
    if(!mass,error("no prime covers outstanding fields ",mask));
    values[1+mask]=total/mass);
  return(values[full+1])
}

interval_moments(lo,hi) = {
  my(ds=[-116,-327,-87,-436,-4027],n=#ds);
  my(polys=nflist("S3",[1,4027],1),selected=List(),counts=vector(n));
  for(j=1,#polys,
    my(f=polys[j],D=nfdisc(f));
    for(i=1,n,if(ds[i]==D,listput(selected,[i,f,poldisc(f)]);counts[i]++)));
  if(counts!=[1,1,1,1,4],error("wrong cubic sample"));
  my(freq=Map(),nq=0,ordinary=vector(3),split=vector(n));
  forprime(q=lo+1,hi,
    my(row=vector(n));nq++;
    for(j=1,#selected,
      my(t=selected[j],f=t[2],rho);
      if(t[3]%q,rho=#polrootsmod(f,q),rho=#select(P->P.f==1,idealprimedec(nfinit(f),q)));
      row[t[1]]+=rho-1);
    for(i=1,n,
      if((row[i]!=0)!=(kronecker(ds[i],q)==1),error("split marker"));
      split[i]+=(row[i]!=0));
    my(old=0);mapisdefined(freq,row,&old);mapput(freq,row,old+1);
    for(k=1,3,ordinary[k]+=vecsum(row)^k));
  if(4*vecmin(split)<nq,error("this example requires a restricted pool"));
  my(table=Mat(freq),raw=vector(3),v=vector(n));
  if(vecsum(table[,2])!=nq,error("frequency table mismatch"));
  for(i=1,n,
    v[i]++;raw[1]+=list_moment(table,v);
    for(j=1,n,
      v[j]++;raw[2]+=list_moment(table,v);
      for(k=1,n,v[k]++;raw[3]+=list_moment(table,v);v[k]--);
      v[j]--);
    v[i]--);
  my(cumulants=[raw[1],raw[2]-raw[1]^2,raw[3]-3*raw[2]*raw[1]+2*raw[1]^3]);
  print("pool ",[lo,hi],", primes ",nq,", split counts ",split);
  print("ordinary raw moments ",apply(a->Strprintf("%.5f",1.*a/nq),ordinary));
  print("first-split cumulants ",apply(a->Strprintf("%.5f",1.*a),cumulants))
}

interval_moments(5000,10000);
interval_moments(50000,100000);
interval_moments(500000,1000000);
