\\ Compare all the local matching kernels against independently certified class groups.
demand(ok,msg)=if(!ok,error(msg));

\\ The independent class-number column comes from primitive reduced forms.
reduced_counts(bound)={
  my(fund=vector(bound,j,isfundamental(-j)),counts=vector(bound));
  for(a=1,sqrtint(bound\3),for(b=-a+1,a,
    for(c=a+(b<0),(bound+b^2)\(4*a),
      my(n=4*a*c-b^2);
      if(fund[n] && gcd(gcd(a,b),c)==1,counts[n]++)
    )
  ));
  counts
};

\\ Each entry is the exponent of 2 in the nonzero unit residue, modulo five.
residue_coordinate(K,prime,alpha)={
  my(v=idealval(K,alpha,prime));
  demand(v%5==0,"principal relation valuation");
  my(u=nfmodpr(K,alpha/11^v,prime));
  for(i=0,9,if(u==Mod(2,11)^i,return(i%5)));
  error("local unit residue missing")
};

\\ At a split prime the matching equation is one row. Its rank is independent
\\ of which of the four possible nonzero scalars represents the Tate line.
lift_flag(K,D)={
  my(split=kronecker(D,11)==1,prime,artin,unit=vector(#K.cyc));
  if(split,
    prime=idealprimedec(K,11)[1];artin=bnfisprincipal(K,prime,0);
    for(i=1,#K.cyc,
      if(K.cyc[i]%5,next);
      my(rel=bnfisprincipal(K,idealpow(K,K.gen[i],K.cyc[i]),3));
      demand(rel[1]==0*rel[1],"cyclic generator relation");
      unit[i]=residue_coordinate(K,prime,rel[2])
    )
  );
  my(out=List(),last=2*#K.cyc+1,power=5);
  while(1,
    my(indices=select(j->K.cyc[j]%power==0,vector(#K.cyc,j,j)),r=#indices);
    if(!r,listput(out,0);break);
    my(dim=2*r);
    if(split,
      for(scalar=1,4,
        my(row=concat(vector(r,i,artin[indices[i]]),vector(r,i,-scalar*unit[indices[i]])));
        my(kernel=matker(Mod(Mat(row),5)),value=matsize(kernel)[2]);
        demand(row*kernel==0*row*kernel,"local equation on every kernel vector");
        if(scalar==1,dim=value,demand(dim==value,"change of Tate scalar"))
      )
    );
    demand(dim<=last && (dim+1)\2==r,"recover the layer by rounding");
    listput(out,dim);last=dim;power*=5
  );
  Vec(out)
};

\\ Invariant factors read from the flag alone, by subtracting consecutive ranks.
read_group(flag)={
  my(answer=List());
  forstep(k=#flag-1,1,-1,
    my(mult=(flag[k]+1)\2-(flag[k+1]+1)\2);
    for(i=1,mult,listput(answer,5^k))
  );
  Vec(answer)
};
five_part(cyc)=select(n->n>1,apply(n->5^valuation(n,5),cyc));

\\ Independently count forms killed by 5^k under binary quadratic form
\\ composition. This check uses neither ideal generators nor class-group invariants.
check_by_form_powers(bound,h,flags)={
  my(depth=1,checked=0,forms=0);
  for(n=3,bound,if(h[n] && h[n]%5==0,depth=max(depth,1+valuation(h[n],5))));
  my(killed=matrix(depth,bound),identity=vector(bound));
  for(n=3,bound,if(h[n] && h[n]%5==0,
    my(b=n%2);identity[n]=Qfb(1,b,(n+b^2)/4)
  ));
  for(a=1,sqrtint(bound\3),for(b=-a+1,a,
    for(c=a+(b<0),(bound+b^2)\(4*a),
      my(n=4*a*c-b^2);
      if(!h[n] || h[n]%5 || gcd(gcd(a,b),c)!=1,next);
      my(f=Qfb(a,b,c));forms++;
      for(k=1,depth,
        f=f^5;
        if(f==identity[n],for(j=k,depth,killed[j,n]++);break)
      )
    )
  ));
  for(n=3,bound,
    if(!h[n] || h[n]%5,next);
    my(flag=flags[n],previous=1);
    for(k=1,depth,
      my(dimension=if(k<=#flag,flag[k],0));
      demand(killed[k,n]==previous*5^((dimension+1)\2),"independent counts of form powers versus the local kernels");
      previous=killed[k,n]
    );
    checked++
  );
  print("Independent form composition: ",forms," forms in ",checked," fields, checked through level ",depth,".")
};

\\ Count distinct kernels with quotients C_p^2, C_p^3 and C_(p^2) x C_p.
\\ The first two are subspace counts. For the last count choose an element of
\\ order p^2 in the dual, then an order-p element outside its order-p line.
plane_quotients(p,r,s)={
  my(n=p^r,aut2=(p^2-1)*(p^2-p),aut3=(p^3-1)*(p^3-p)*(p^3-p^2));
  my(a=if(r>=2,(n-1)*(n-p)/aut2,0));
  my(b=if(r>=3,(n-1)*(n-p)*(n-p^2)/aut3,0));
  my(m=if(r>=2 && s,(p^(r+s)-n)*(n-p)/(p^3*(p-1)^2),0));
  [a,b,m]
};

check_plane_bounds()={
  my(count=0);
  foreach([3,5,7,11,13],p,
    my(lines=p^2+p+1,aut2=(p^2-1)*(p^2-p),aut3=(p^3-1)*(p^3-p)*(p^3-p^2));
    my(lower=1/aut2-lines/aut3-1/(p^3*(p-1)^2));
    demand(lower==(p-2)/(p*(p-1)^3*(p+1)) && lower>0,"three moment bound");
    demand(plane_quotients(p,3,0)==[lines,1,0] && plane_quotients(p,2,1)==[1,0,1],"necessary coefficients");
    for(r=0,7,for(s=0,r,
      my(row=plane_quotients(p,r,s),indicator=(r==2 && s==0));
      demand(denominator(row)==1 && row[1]-lines*row[2]-row[3]<=indicator && indicator<=row[1],"two-sided indicator bound");
      count++
    ))
  );
  print("Three quotient counts bound the exact elementary event in ",count," rank pairs across five odd primes.")
};

all_fields(bound)={
  my(h=reduced_counts(bound),total=0,certified=0,classes=Map(),shapes=Map(),examples=Map());
  my(elementary=0,above25=0,split=0,zero=0,flags=vector(bound),quotients=[0,0,0]);
  for(n=3,bound,
    if(!h[n],next);
    total++;
    if(h[n]%5,zero++;next);
    my(D=-n,K=bnfinit(quadpoly(D),1));certified++;
    demand(bnfcertify(K)==1 && K.no==h[n],"independent class-number and group certificate");
    my(flag=lift_flag(K,D),found=read_group(flag),actual=five_part(K.cyc));
    flags[n]=flag;
    demand(found==actual,"all invariant factors from local kernels");
    my(d1=flag[1],d2=flag[2],hit=(d1>=3 && d1<=4 && !d2));
    quotients+=plane_quotients(5,(d1+1)\2,(d2+1)\2);
    demand(hit==(actual==[5,5]),"exact elementary event without selecting by class number");
    elementary+=hit;
    if(h[n]%125==0,above25++);
    if(kronecker(D,11)==1,split++);
    my(key=Str(flag),shape=Str(actual));
    mapput(classes,key,if(mapisdefined(classes,key),mapget(classes,key),0)+1);
    mapput(shapes,shape,if(mapisdefined(shapes,shape),mapget(shapes,shape),0)+1);
    if(!mapisdefined(examples,key),mapput(examples,key,[D,K.cyc]));
    if(D==-25747 || D==-12451 || D==-33531 || D==-724,
      print("FIELD ",[D,K.cyc,flag,found])
    )
  );
  print("All fields, coprime to five, certified nontrivial fields, split nontrivial fields, class number divisible by 125, exact C5^2: ",[total,zero,certified,split,above25,elementary]);
  print("Nontrivial 5-primary groups: ",Mat(shapes));
  print("Local matching flags and their counts: ",Mat(classes));
  print("First local examples: ",Mat(examples));
  check_by_form_powers(bound,h,flags);
  print("Unramified quotient counts [C5^2,C5^3,C25 x C5]: ",quotients);
  if(bound==100000,demand(quotients==[39,0,2] && quotients[1]-31*quotients[2]-quotients[3]==elementary,"unrestricted field count reaches the lower bound"));
  if(bound==100000,demand(total==30392 && elementary==37 && above25>0 && total==zero+certified,"unrestricted totals"))
};

worked_rank_zero()={
  my(E=ellinit([0,-1,1,-10,-20]),ds=[-724,-5204,-174164]);
  for(k=1,#ds,
    my(D=ds[k],K=bnfinit(quadpoly(D),1),T=ellminimalmodel(elltwist(E,D)));
    setrand(-D);
    my(r=ellrank(T),flag=lift_flag(K,D));
    demand(bnfcertify(K) && K.cyc==[2*5^k] && kronecker(D,11)==-1 && r[1]==0 && r[2]==0,"rank-zero cyclic example");
    demand(flag==concat(vector(k,j,2),[0]),"depth of unramified lifts in the same abstract Sha[5]");
    print("Rank-zero twist ",D," has class group ",K.cyc,", Sha[5] dimension 2 and lift flag ",flag,".")
  )
};

iferr(check_plane_bounds();all_fields(100000);worked_rank_zero(),err,print("FAIL ",err);quit(1));
print("All unramified lift checks passed.");
quit;
