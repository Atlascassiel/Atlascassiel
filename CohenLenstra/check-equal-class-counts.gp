\\ Search for quadratic fields with identical scalar certificates and different 3-Sylow types.

form_class_numbers(limit) = {
  my(h=vector(limit));
  for(a=1,sqrtint(limit\3),for(b=1-a,a,
    my(first=4*a*(a+if(b<0,1,0))-b^2);
    forstep(d=first,limit,4*a,h[d]++)
  ));
  return(h)
};

ideal_tallies(d,A,B,Y) = {
  my(P=vector(B,i,1),U=vector(B,i,1),V=vector(B,i,1));
  forprime(q=2,B,
    my(w=1+kronecker(-d,q),up=if(q>Y,2,w),lo=if(q>Y,0,w));
    forstep(n=q,B,q,P[n]*=w;U[n]*=up;V[n]*=lo);
    if(w==1,forstep(n=q^2,B,q^2,P[n]=0;if(up==1,U[n]=0);if(lo==1,V[n]=0)))
  );
  return([sum(n=1,A,P[n]),vecsum(P),sum(n=1,A,V[n]),vecsum(U)])
};

direct_group_counts(d) = {
  my(h=0,n3=0,n9=0);
  for(a=1,sqrtint(d\3),for(b=1-a,a,
    if((b^2+d)%(4*a),next);
    my(c=(b^2+d)/(4*a));
    if(c<a || (a==c && b<0),next);
    my(f=Qfb(a,b,c));h++;
    n3+=(component(qfbpow(f,3),1)==1);
    n9+=(component(qfbpow(f,9),1)==1)
  ));
  return([h,n3,n9])
};

small_prime_orders(d,h,Y) = {
  my(data=List(),ps=primes([2,Y]),div=divisors(h));
  for(i=1,#ps,
    my(p=ps[i]);
    if(kronecker(-d,p)==-1,next);
    my(f=qfbred(qfbprimeform(-d,p)),one=qfbpow(f,0),o=0);
    for(j=1,#div,if(qfbpow(f,div[j])==one,o=div[j];break));
    if(!o,error("could not certify prime-ideal order"));
    listput(data,[p,Vec(f),o,3^valuation(o,3)])
  );
  return(Vec(data))
};

primitive_witnesses(d,q,k) = {
  my(u=d/4,n=q^k,hits=List());
  if(denominator(u)!=1 || kronecker(-d,q)!=1,error("quadratic order or splitting"));
  for(y=1,sqrtint(n\u),
    my(x);
    if(issquare(n-u*y^2,&x) && (x%q || y%q),listput(hits,[x,y]))
  );
  return(Vec(hits))
};

check_slice(h_all) = {
  my(stats=matrix(3,6));
  for(d=5,#h_all,
    if(!isfundamental(-d),next);
    my(h=h_all[d]);
    if(valuation(h,3)!=2,next);
    my(A=sqrtint(d\4),B=sqrtint(d\3),Y=sqrtnint(B^2,3),bin=if(d<=50000,1,if(d<=100000,2,3)));
    if(Y^3>B^2 || (Y+1)^3<=B^2,error("incorrect prime cutoff"));
    my(counts=ideal_tallies(d,A,B,Y),covered=counts[4]<3*counts[3],detected=0);
    forprime(q=2,Y,
      if(kronecker(-d,q)==-1,next);
      my(f=qfbred(qfbprimeform(-d,q)));
      if(qfbpow(f,h/3)!=qfbpow(f,0),detected=1;break)
    );
    my(group=direct_group_counts(d),cyclic=group[2]==3);
    if(group[1]!=h || group[3]!=9 || (group[2]!=3 && group[2]!=9),error("class enumeration failed"));
    if((detected && !cyclic) || (covered && detected!=cyclic),error("prime-ideal criterion failed"));
    stats[bin,1]++;stats[bin,2]+=covered;stats[bin,3]+=cyclic;stats[bin,4]+=!cyclic;
    stats[bin,5]+=detected;stats[bin,6]+=cyclic && !detected
  );
  for(i=1,3,print("window [upper d,slice fields,certified,cyclic,elementary,detected cyclic,missed cyclic] ",
    concat([[50000,100000,200000][i]],Vec(stats[i,]))));
  print("PASS the small-prime order test against every reduced form in the valuation-two slice")
};

find_pair(h_all) = {
  my(limit=#h_all);
  my(seen=Map(),ranks=Map(),found=vector(4),eligible=0);
  for(d=5,limit,
    if(!isfundamental(-d),next);
    my(h=h_all[d]);
    if(valuation(h,3)!=2,next);
    my(A=sqrtint(d\4),B=sqrtint(d\3),Y=sqrtint(B),counts=ideal_tallies(d,A,B,Y));
    if(counts[4]>=2*h,next);
    my(ps=primes([2,Y]),symbols=vector(#ps,j,kronecker(-d,ps[j])));
    eligible++;
    my(keys=vector(4));
    keys[1]=[B,Y,h,symbols];
    keys[2]=concat(keys[1],[A]);keys[3]=concat(keys[2],[counts[2]]);keys[4]=concat(keys[3],[counts[1]]);
    for(level=1,4,
      if(found[level],next);
      my(old,first,second);
      if(mapisdefined(seen,keys[level],&old),
        if(!mapisdefined(ranks,old,&first),first=direct_group_counts(old);mapput(ranks,old,first));
        if(!mapisdefined(ranks,d,&second),second=direct_group_counts(d);mapput(ranks,d,second));
        if(first[1]!=h || second[1]!=h || first[3]!=9 || second[3]!=9,error("bad full enumeration"));
        if(first[2]!=second[2],found[level]=[old,d]),
        mapput(seen,keys[level],d)
      )
    );
    if(found[4],break)
  );
  my(best=0);
  for(i=1,4,if(found[i],best=i));
  if(!best,error("no qualifying pair among ",eligible," selected fields"));
  print("search limit, eligible fields inspected, matching levels ",[limit,eligible,found]);
  my(pair=found[best],d0=pair[1],B=sqrtint(d0\3),Y=sqrtint(B),ps=primes([2,Y]));
  print("common norm bound, prime cutoff, primes and splitting signs ",[B,Y,ps,vector(#ps,i,kronecker(-d0,ps[i]))]);
  for(i=1,2,
    my(d=pair[i],A=sqrtint(d\4),t=ideal_tallies(d,A,B,Y),group=direct_group_counts(d));
    print("field [d,A,P(A),P(B),V(A),U(B),h,killed by 3,killed by 9] ",concat(concat([d,A],t),group));
    print("prime, reduced form, class order and 3-primary order ",small_prime_orders(d,group[1],Y));
    if(d==3896 || d==3956,print("primitive norm witnesses [d,q=3,q=5] ",
      [d,primitive_witnesses(d,3,12),primitive_witnesses(d,5,12)]))
  );
  print("PASS identical ideal counts at the certified upper bound and class number, different 3-Sylow groups")
};

run_tests() = {
  my(h_all=form_class_numbers(200000));
  find_pair(h_all);
  check_slice(h_all)
};
iferr(run_tests(),err,print("FAILED ",err);quit(1));
quit(0);
