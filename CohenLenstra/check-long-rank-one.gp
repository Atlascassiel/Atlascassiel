\\ Independently select rank one by Hasse's cubic-field correspondence.
\\ Example: read("check-long-rank-one.gp"); long_rank_one(120000)

long_rank_one(bound) = {
  my(fund=vector(bound,t,isfundamental(-t)), cubic=vector(bound), fields=nflist("S3",[1,bound],1));
  my(long=vector(bound), short3=vector(bound), short9=vector(bound), all3=vector(bound));
  for(i=1,#fields,
    my(t=-nfdisc(fields[i]));
    if(t<=0 || t>bound,error("cubic field outside requested range"));
    if(fund[t],cubic[t]++)
  );
  \\ Interior positive middle coefficient selects one of each inverse pair.
  for(a=2,sqrtint(bound\3),
    for(b=1,a-1,
      for(c=a+1,(bound+b^2)\(4*a),
        my(t=4*a*c-b^2);
        if(cubic[t]!=1,next);
        my(Q=Qfb(a,b,c), I=Qfb(1,t%2,(t+t%2)/4), cube=qfbpow(Q,3));
        if(cube==I,all3[t]++);
        if(qfbpow(cube,3)!=I,next);
        if(a^4>t,long[t]++,if(cube==I,short3[t]++,short9[t]++))
      )
    )
  );
  my(n=0,unique=0,lift=0,L=0,S3=0,S9=0);
  print("D <= X | all fields | unique cubic | cyclic 3-part of order >=9 | long pairs | short order 3 | short order 9 | L-2U | 3V-U");
  for(t=3,bound,
    if(fund[t],n++);
    if(cubic[t]==1,
      my(v=(qfbclassno(-t)%9==0));
      if(all3[t]!=1 || long[t]+short3[t]+short9[t]!=1+3*v,error("per-field mismatch ",-t));
      unique++;lift+=v;L+=long[t];S3+=short3[t];S9+=short9[t]
    );
    if(t==bound\4 || t==bound\2 || t==bound,
      if(L-2*unique!=3*lift-unique-S3-S9,error("long-pair discrepancy"));
      print(t," | ",n," | ",unique," | ",lift," | ",L," | ",S3," | ",S9,
            " | ",L-2*unique," | ",3*lift-unique)
    )
  )
};
