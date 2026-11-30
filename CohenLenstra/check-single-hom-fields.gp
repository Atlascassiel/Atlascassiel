\\ Validate the tested Sylow types against certified imaginary quadratic class groups.

hom_score(v,w) = sum(j=1,#w,w[j]*sum(i=1,#v,min(v[i],j)))

check_fields(X) = {
  my(ps=[3,5,7], W=[[0,1],[2,0,1],[1,1,1,1],[2,1,1,0,2],[2,1,2,2,0,2]]);
  my(targets=List([[]]), tables=vector(#W,t,vector(1+t*vecsum(W[t]))));
  for(n=1,#W,forpart(v=n,listput(targets,vecsort(Vec(v)))));
  for(t=1,#W,for(i=1,#targets,
    my(v=targets[i]);if(vecsum(v)>t,next);
    my(k=1+hom_score(v,W[t]));if(tables[t][k],error("target collision"));
    tables[t][k]=i
  ));
  my(N=0,certs=0,hits=matrix(#ps,#W),outside=matrix(#ps,#W),ranks=matrix(#ps,12));
  my(tests=[1,2,4],sums=matrix(#ps,#tests));
  for(m=3,X,
    my(D=-m);if(!isfundamental(D),next);
    my(h=qfbclassno(D),cyc=[]);N++;
    if(gcd(h,105)>1,
      my(K=bnfinit(quadpoly(D),1));if(!bnfcertify(K)||K.no!=h,error("class group ",D));
      cyc=K.cyc;certs++
    );
    for(i=1,#ps,
      my(p=ps[i],v=vecsort(select(x->x>0,vector(#cyc,j,valuation(cyc[j],p)))));
      if(vecsum(v)!=valuation(h,p),error("order ",D));
      ranks[i,1+#v]++;
      for(k=1,#tests,sums[i,k]+=1/p^(tests[k]*#v));
      for(t=1,#W,
        my(n=1+hom_score(v,W[t]),entry=if(n<=#tables[t],tables[t][n],0));
        if(vecsum(v)<=t,
          if(!entry||targets[entry]!=v,error("miss ",[D,p,t,v,entry]));
          hits[i,t]++,
          if(entry,error("false positive ",[D,p,t,v,entry]));
          outside[i,t]++
        )
      )
    )
  );
  print("fields=",N," certified decompositions for h divisible by 3,5 or 7=",certs);
  for(i=1,#ps,
    print("p=",ps[i]," hits by t=",Vec(hits[i,])," outside=",Vec(outside[i,]));
    print("  first-rank counts=",Vec(ranks[i,])," mean reciprocal orders at powers 1,2,4=",Vec(sums[i,])/N)
  );
  print("all group types and all larger groups matched their required classifications")
}

check_fields(30000)
