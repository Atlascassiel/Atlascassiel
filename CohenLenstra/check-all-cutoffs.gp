\\ Test the two-prime exclusion and the exception in the Chebotarev argument.
all_cutoff_checks(limit, qmax) = {
  my(single=Map(), catalog=0, exclusions=0, maxsingle=0, flips=0);
  for(D=3,limit,
    if(!isfundamental(-D),next);
    catalog++;
    my(v=select(l->l!=2,Vec(factor(D)[,1])));
    if(!#v,if(D!=4 && D!=8,error("empty odd support",D));next);
    if(#v==1,
      my(l=v[1],cnt=1);
      if(mapisdefined(single,l),cnt=mapget(single,l)+1);
      mapput(single,l,cnt);maxsingle=max(maxsingle,cnt);
      if(!setsearch(Set([l,4*l,8*l]),D) || cnt>2,error("single odd prime",D))
    );
    my(selected=vecextract(v,Str("1..",min(2,#v))));
    foreach(concat([0],v),changed,
      my(escaped=sum(i=1,#selected,selected[i]!=changed)==0);
      if(escaped!=(#v==1 && v[1]==changed),error("two-prime exclusion",D,changed));
      exclusions++
    )
  );
  for(m=1,9,for(mask=1,2^m-1,forstep(fixed=-1,1,2,
    my(s=vector(m,i,-1),chi=fixed*prod(i=1,m,if(bittest(mask,i-1),s[i],1)));
    if(chi==1,s[valuation(mask,2)+1]=1);
    if(sum(i=1,m,s[i]==1)>1 || fixed*prod(i=1,m,if(bittest(mask,i-1),s[i],1))!=-1,error("exceptional sign"));
    flips++
  )));
  my(traces=0,orders=0,primechecks=0,nbases=0,example=[]);
  forprime(q=5,qmax,
    if(q%9!=2 && q%9!=5,next);
    my(Q=q^3,fields=Map(),witnesses=0);nbases++;
    forstep(t=1,sqrtint(4*Q),2,
      if(t%q==0,next);
      my(D=-coredisc(t^2-4*Q));
      if(D%8!=3 || D%3==0 || kronecker(-D,q)!=1,error("odd-trace field",q,D));
      traces++;
      if(mapisdefined(fields,D),next);mapput(fields,D,1);
      my(a=qfbprimeform(-D,q));
      if(qfbpow(a,3)!=qfbpow(a,0) || qfbred(a)==qfbpow(a,0),error("mark order",D,q));
      orders++;
      my(v=Vec(factor(D)[,1]));
      foreach(v,l,if(kronecker(q,l)!=1,error("ramified square",q,l,D));primechecks++);
      if(valuation(qfbclassno(-D),3)==1,
        witnesses++;
        if(!#example && #v>=2,example=[q,D,vecextract(v,"1..2")])
      )
    );
    if(!witnesses,error("no exact cyclic witness",q))
  );
  if(!#example,error("missing composite example"));
  print("fundamental fields=",catalog," tested single flips=",exclusions," maximum single-prime fiber=",maxsingle);
  print("exceptional-character sign tests=",flips);
  print("base primes=",nbases," ordinary traces=",traces," independent ideal-order tests=",orders," divisor Legendre tests=",primechecks);
  print("two-prime example [q,D,prime pair]=",example)
};
