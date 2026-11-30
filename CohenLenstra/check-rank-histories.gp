\\ Count rank histories of the actual quadratic fields without assuming a random matrix law.
\\ A reduced form represents one ideal class. Project it onto the p-Sylow group.

count_rank_histories(bound) = {
  my(fund=vector(bound,t,isfundamental(-t)),classes=vector(bound),fields=0);
  for(a=1,sqrtint(bound\3),for(b=1-a,a,for(c=a+(b<0),(bound+b^2)\(4*a),
    my(t=4*a*c-b^2);if(fund[t],classes[t]++)
  )));
  for(t=1,bound,if(fund[t],
    if(classes[t]!=qfbclassno(-t),error("class number mismatch ",-t));
    fields++
  ));
  foreach([3,5,7,11],p,
    my(orders=vector(bound,t,if(classes[t] && classes[t]%p^2==0,vector(valuation(classes[t],p)+1),0)));
    my(history=Map(),first=Map(),checked=0,example=Map());
    for(a=1,sqrtint(bound\3),for(b=1-a,a,for(c=a+(b<0),(bound+b^2)\(4*a),
      my(t=4*a*c-b^2);
      if(type(orders[t])!="t_VEC",next);
      my(Q=Qfb(a,b,c),id=Qfb(1,t%4!=0,(t+(t%4!=0))\4),v=#orders[t]-1);
      my(z=qfbpow(Q,classes[t]/p^v),e=0);
      while(z!=id,
        if(e==v,error("projection failed at ",[-t,p,Q]));
        z=qfbpow(z,p);e++
      );
      orders[t][e+1]++
    )));
    for(t=1,bound,
      if(!fund[t],next);
      my(v=valuation(classes[t],p),ranks=List(),total=1,prev=1);
      if(v==0,listput(ranks,0),
        if(v==1,listput(ranks,1);listput(ranks,0),
          my(fiber=classes[t]/p^v);
          if(orders[t][1]!=fiber || vecsum(orders[t])!=classes[t],error("incorrect projection fibers"));
          for(j=1,v,
            total+=orders[t][j+1]/fiber;
            my(rank=valuation(total/prev,p));
            if(total/prev!=p^rank,error("rank not integral"));
            listput(ranks,rank);prev=total;
            if(total==p^v,break)
          );
          listput(ranks,0);
          my(ind=quadclassunit(-t)[2]);
          for(j=1,#ranks,
            if(sum(i=1,#ind,ind[i]%p^j==0)!=ranks[j],error("invariant factor comparison ",[-t,p,j]))
          );
          checked++
        )
      );
      my(path=Vec(ranks),val=0);mapisdefined(first,path[1],&val);mapput(first,path[1],val+1);
      if(!mapisdefined(example,path),mapput(example,path,-t));
      for(j=1,#path-1,
        my(key=path[1..j],counts=vector(path[j]+1));
        mapisdefined(history,key,&counts);counts[path[j+1]+1]++;mapput(history,key,counts)
      )
    );
    print("bound=",bound," p=",p," fields=",fields," independent full shapes=",checked,
      " initial rank counts=",Mat(first));
    foreach([[1],[1,1],[2],[2,1],[2,2],[1,1,1]],key,
      my(counts);if(mapisdefined(history,key,&counts),print("  prefix=",key," next counts=",counts))
    );
    foreach([[2,1,0],[2,1,1,0],[2,2,0],[3,0]],key,
      my(D);if(mapisdefined(example,key,&D),print("  first exact history=",key," D=",D))
    )
  );
  print("all exact rank-history checks passed")
}

default(parisizemax,512000000);
count_rank_histories(100000);
quit
