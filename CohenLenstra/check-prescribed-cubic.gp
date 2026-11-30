\\ Compare cubic-field splitting with independently certified ideal class coordinates.
\\ A mask selects the primes at which the cubic field is inert. All other
\\ primes in the same list must split completely.

cubic_counts(X,sets) = {
  my(tables=vector(#sets,j,matrix(X,2^#sets[j])),polys=nflist("S3",[1,X],1));
  for(i=1,#polys,
    my(f=polys[i],D=nfdisc(f),pd=poldisc(f),nf=0);
    if(!isfundamental(D),next);
    for(j=1,#sets,
      my(qs=sets[j],mask=0,valid=1);
      for(k=1,#qs,
        my(q=qs[k]);
        if(kronecker(D,q)!=1,valid=0;break);
        my(inert);
        if(pd%q,inert=polisirreducible(Mod(1,q)*f),
          if(!nf,nf=nfinit(f));inert=(idealprimedec(nf,q)[1].f==3));
        if(inert,mask+=2^(k-1))
      );
      if(valid,tables[j][-D,1+mask]++)
    )
  );
  return(tables)
}

check_prescribed(X) = {
  my(sets=[[2],[3],[5],[5,7],[5,7,13]],tables=cubic_counts(X,sets));
  my(stats=vector(#sets,j,matrix(2^#sets[j]-1,8)),examples=Map(),cert=0);
  for(m=3,X,
    my(D=-m);if(!isfundamental(D),next);
    my(h=qfbclassno(D),K=0,r=0);
    for(j=1,#sets,
      my(qs=sets[j],s=#qs);
      if(!prod(i=1,s,kronecker(D,qs[i])==1),next);
      if(!K && h%3==0,
        K=bnfinit(quadpoly(D),1);
        if(!bnfcertify(K) || K.no!=h,error("class group certificate ",D));
        r=sum(i=1,#K.cyc,K.cyc[i]%3==0);cert++
      );
      my(loc=vector(s),orders=vector(s),total=3^r);
      for(i=1,s,
        loc[i]=vector(r);orders[i]=1;
        if(K,
          my(coords=bnfisprincipal(K,idealprimedec(K,qs[i])[1],0),k=0);
          for(t=1,#K.cyc,
            orders[i]=lcm(orders[i],K.cyc[t]/gcd(K.cyc[t],coords[t]));
            if(K.cyc[t]%3==0,k++;loc[i][k]=coords[t]%3)
          )
        )
      );
      my(eval=vector(3^s),maskcounts=vector(2^s));
      for(a=0,total-1,
        my(v=vector(r,t,(a\3^(t-1))%3),y=0,mask=0);
        for(i=1,s,
          my(c=sum(t=1,r,v[t]*loc[i][t])%3);
          y+=c*3^(i-1);if(c,mask+=2^(i-1))
        );
        eval[y+1]++;maskcounts[mask+1]++
      );
      my(fiber=eval[1],n0=tables[j][m,1]);
      if(fiber!=2*n0+1,error("zero character fiber ",[D,qs]));
      for(t=1,#eval,if(eval[t] && eval[t]!=fiber,error("unequal fibers ",[D,qs])));
      for(mask=1,2^s-1,
        my(k=hammingweight(mask),lines=2^(k-1),n=tables[j][m,mask+1]);
        if(maskcounts[mask+1]!=2*n,error("local cubic witnesses ",[D,qs,mask]));
        my(allaxes=1);
        for(i=1,s,if(bittest(mask,i-1) && !eval[3^(i-1)+1],allaxes=0));
        my(generates=fiber==1 && n>0,score=n-2*lines*n0);
        if(!allaxes && 2*n>lines*fiber,error("missing hyperplane bound ",[D,qs,mask]));
        if(score>lines*(allaxes || generates),error("field minorant ",[D,qs,mask,score]));
        if(k==1 && score!=if(allaxes,1,1-fiber),error("one marked prime ",[D,qs,mask]));
        if(s==1 && allaxes,
          if(orders[1]%3 || 4*qs[1]^orders[1]<m,error("order bound ",[D,qs]))
        );
        stats[j][mask,1]++;stats[j][mask,2]+=n0;stats[j][mask,3]+=n;
        stats[j][mask,4]+=score;stats[j][mask,5]+=allaxes;
        stats[j][mask,6]+=generates && !allaxes;
        stats[j][mask,7]+=(n>0);stats[j][mask,8]+=(m>X/2)*score;
        if(s==2 && mask==3 && (allaxes || generates),
          my(key=if(allaxes,1,2));if(!mapisdefined(examples,key),
            mapput(examples,key,[D,K.cyc,orders,loc,n0,n])
          )
        )
      )
    )
  );
  print("X=",X," certified distinct fields with 3 dividing h and at least one eligible list=",cert);
  print("columns: eligible fields, all-split cubics, pattern cubics, scaled score, independent block, generating-only, any witness, dyadic scaled score");
  for(j=1,#sets,for(mask=1,2^#sets[j]-1,
    print("primes=",sets[j]," mask=",mask," scale=",2^(hammingweight(mask)-1)," counts=",stats[j][mask,])
  ));
  print("example with independent primes above 5 and 7: ",mapget(examples,1));
  print("example with both primes generating a cyclic 3-part: ",mapget(examples,2))
}
check_prescribed(100000)
