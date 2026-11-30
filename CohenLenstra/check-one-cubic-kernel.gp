\\ A single split prime with exactly one factor of three in q-1.
\\ Compare actual ray groups, finite extension matrices and closed formulas.

three_part(v) = Vec(select(x->x>1,apply(x->3^valuation(x,3),v)));

sur_c9(v) = prod(i=1,#v,gcd(9,v[i]))-prod(i=1,#v,gcd(3,v[i]));

rank_two(v) = {
  my(T=3^#v);return((T-1)*(T-3))
}

next_value(v,j) = {
  my(w=vector(#v));
  for(i=1,#v,w[i]=j%v[i];j=j\v[i]);
  return(w)
}

model(v) = {
  my(r=#v,N=vecprod(v),t=valuation(N,3),rowchoices=3^r,count=vector(t+2),
    ord=vector(t+2),group=Map(),c9=0,elem=0);
  for(j=0,N-1,
    my(x=next_value(v,j),o=1);for(i=1,r,o=lcm(o,v[i]/gcd(v[i],x[i])));
    my(k=t-valuation(o,3));ord[k+1]+=2;ord[k+2]++);
  for(i=0,rowchoices-1,
    my(y=next_value(vector(r,j,3),i),M=matdiagonal(concat(v,[3])));
    for(k=1,r,M[r+1,k]=-y[k]);
    for(j=0,N-1,my(x=next_value(v,j));
      for(z=0,2,
        my(B=Vec(select(x->x>1,matsnf(matconcat([M,Col(concat(x,[z]))])))),hit=0);
        mapisdefined(group,B,&hit);mapput(group,B,1+hit);
        count[1+valuation(vecprod(B),3)]++;c9+=sur_c9(B);elem+=rank_two(B)))
  );
  my(den=3*rowchoices*N);
  if(count!=rowchoices*ord,error("order law"));
  if(9*c9!=den*(sur_c9(v)+2*(3^r-1)),error("nonic surjection mean"));
  if(9*elem!=den*(rank_two(v)+8*(3^r-1)),error("elementary surjection mean"));
  return([count/den,group,den])
}

ray_shape(K,P) = {
  my(R=bnrinit(K,P[1],1),r=#R.cyc);if(!r,return([]));
  my(v=bnrisprincipal(R,P[2],0));
  return(three_part(matsnf(matconcat([matdiagonal(R.cyc),v]))))
}

field_sample(D,Y) = {
  my(K=bnfinit(quadpoly(D),1));if(!bnfcertify(K),error("quadratic certificate"));
  my(A=three_part(K.cyc),t=valuation(K.no,3),exact=model(A),count=vector(t+2),classes=matrix(t+1,2),Q=0,c9=0);
  forprime(q=7,Y,
    if((q%9!=4 && q%9!=7) || kronecker(D,q)!=1,next);
    my(P=idealprimedec(K,q),v=bnfisprincipal(K,P[2],0),n=1);
    for(i=1,#v,n=lcm(n,K.cyc[i]/gcd(K.cyc[i],v[i])));
    my(s=valuation(n,3),B=ray_shape(K,P),b=valuation(vecprod(B),3),z=b-(t-s));
    if(z!=0 && z!=1,error("prime-class order and one-sided order"));
    if(!mapisdefined(exact[2],B),error("group outside predicted support ",[D,q,B]));
    classes[s+1,z+1]++;count[b+1]++;c9+=sur_c9(B);Q++
  );
  print("D=",D," group=",A," primes=",Q," observed order valuations=",count,
    " exact model=",exact[1]," order-conditioned bits=",classes," observed nonic surjections=",c9);
  return(Q)
}

aut_order(v) = {
  my(a=apply(x->valuation(x,3),v),t=if(#a,vecmax(a),0),N=1);
  for(k=1,t,my(c=sum(i=1,#a,a[i]>=k),m=sum(i=1,#a,a[i]==k));
    N*=3^(c^2)*prod(j=1,m,1-3^(-j)));
  return(N)
}

cutoff_mass(M) = {
  my(masses=Map(),ng=0);
  for(t=0,M,forpart(lambda=t,
    my(A=Vecrev(apply(x->3^x,Vec(lambda))),L=model(A),keys=Vec(L[2]));
    foreach(keys,B,my(prev=0);mapisdefined(masses,B,&prev);
      mapput(masses,B,prev+mapget(L[2],B)/(L[3]*aut_order(A))));
    ng++));
  my(keys=Vec(masses));
  foreach(keys,B,
    my(n=M+1-valuation(vecprod(B),3),T=3^#B,
      rhs=((T-1)+(T+1)*sum(j=1,n,3^(-j)))/(vecprod(B)*aut_order(B)));
    if(mapget(masses,B)!=rhs,error("finite Cohen-Lenstra mass ",[M,B,mapget(masses,B),rhs])));
  print("Finite mass identity through source order ",3^M,": source types=",ng," target types=",#keys);
  return(#keys)
}

main() = {
  my(n=0);foreach([-7,-23,-47,-87,-419,-983,-4027,-547,-3299],D,
    n+=field_sample(D,20000));
  print("Quadratic field-prime comparisons=",n);
  for(M=0,5,cutoff_mass(M));
  print("All small-kernel order, group, moment and mass checks passed")
}

default(parisizemax,768000000);
main();
quit
