\\ Kernel enumeration is independent of the coordinate weights. The empty
\\ list represents the trivial target, with exactly one quotient map.
qr_onto(A,B,p,cache) = {
  if(!#B,return(1));
  my(key=[A,B],n=0);
  if(mapisdefined(cache,key,&n),return(n));
  my(index=vecprod(B));
  if(vecprod(A)%index==0,
    my(kernels=subgrouplist(A,[index],1));
    my(count=sum(i=1,#kernels,select(j->j>1,Vec(matsnf(kernels[i])))==B));
    my(depth=valuation(B[1],p),r=vector(depth+1,j,sum(i=1,#B,valuation(B[i],p)>=j)));
    my(aut=p^sum(j=1,depth,r[j]^2)*prod(j=1,depth,prod(k=1,r[j]-r[j+1],1-1/p^k)));
    n=count*aut
  );
  return(n)
};

qr_signed_census(bound) = {
  my(params=[[3,[3]],[3,[9]],[3,[3,3]],[3,[9,3]],[3,[9,9]],[3,[27]],[3,[9,3,3]],
             [5,[5]],[5,[25]],[5,[5,5]],[7,[7]]]);
  my(totals=matrix(#params,3),cache=Map(),fields=0,tests=0);
  for(D=3,bound,if(isfundamental(-D),
    my(K=bnfinit(quadpoly(-D)));
    if(!bnfcertify(K),error("uncertified field ",D));
    fields++;
    for(t=1,#params,
      my(p=params[t][1],B=params[t][2],k=#B,A=select(u->u>1,apply(u->p^valuation(u,p),K.cyc)));
      my(prior=if(k==1,[],B[1..k-1]),prev=1,signed=0);
      for(i=1,k,
        my(a=B[i],hi=prod(j=1,#A,gcd(A[j],a)),lo=prod(j=1,#A,gcd(A[j],a/p)));
        my(next=max(0,hi-p^(i-1)*lo));
        if(i==k,signed=prev*(next-1),prev*=next)
      );
      my(prefix=qr_onto(A,prior,p,cache),full=qr_onto(A,B,p,cache));
      mapput(cache,[A,prior],prefix);mapput(cache,[A,B],full);
      if(prev!=prefix || signed!=full-prefix,error("signed identity ",[D,p,A,B,prev,signed,prefix,full]));
      totals[t,1]+=prefix;totals[t,2]+=full;totals[t,3]+=signed;tests++
    )
  ));
  print("exact field sample including D=3,4, D <= ",bound,", certified fields = ",fields,", field-target tests = ",tests);
  for(i=1,#params,print("p, target = ",params[i],", [prior maps, full maps, signed sum] = ",Vec(totals[i,])));
  print("PASS signed quotient rows")
};

\\ Test one cyclic-coordinate lift in a general product. Enumerate each
\\ surjection to the smaller target, then evaluate its chosen character on
\\ every line of order p. Count maps to the larger target by its kernels.
qr_mixed_lift(A,B,p,i,cache) = {
  my(r=#A,k=#B,m=B[i],larger=B);larger[i]*=p;
  larger=Vecrev(vecsort(larger));
  my(prior=qr_onto(A,Vecrev(vecsort(B)),p,cache),lifted=qr_onto(A,larger,p,cache));
  if(r<k,if(prior || lifted,error("rank bound"));return([0,0,0,0]));
  my(lines=List());
  forvec(v=vector(r,j,[0,p-1]),
    my(z=1);while(z<=r && !v[z],z++);
    if(z<=r && v[z]==1,listput(lines,v))
  );
  my(bounds=vector(k*r,j,[0,gcd(B[(j-1)\r+1],A[(j-1)%r+1])-1]));
  my(maps=0,marked=0,positive=0,signed=0);
  forvec(u=bounds,
    my(M=matrix(k,r,a,b,u[(a-1)*r+b]*B[a]/gcd(A[b],B[a])));
    if(matrank(Mod(M,p))!=k,next());
    maps++;my(hits=0);
    for(h=1,#lines,
      my(v=lines[h],zero=(sum(j=1,r,M[i,j]*(A[j]/p)*v[j])%m==0));
      hits+=zero
    );
    my(weight=p*hits-#lines,allKilled=(hits==#lines));
    if(weight!=p^r*allKilled-1,error("one marked quotient lift ",[A,B,i,u]));
    marked+=#lines;positive+=hits;signed+=weight
  );
  if(maps!=prior || signed!=lifted-prior,error("mixed lift count ",[p,A,B,i,maps,signed,prior,lifted]));
  return([maps,marked,positive,signed])
};

qr_mixed_checks(bound) = {
  my(targets=[[3,[3],1],[3,[9],1],[3,[27],1],[3,[3,3],1],[3,[9,3],1],
              [3,[9,3],2],[3,[3,3,3],2],[5,[5],1],[5,[5,5],2],[7,[7],1]]);
  my(answers=Map(),kernels=Map(),total=vector(#targets,i,[0,0,0,0]),fields=0);
  for(D=3,bound,if(isfundamental(-D),
    my(K=bnfinit(quadpoly(-D)));if(!bnfcertify(K),error("uncertified field ",D));
    my(C=K.cyc);fields++;
    for(t=1,#targets,
      my(p=targets[t][1],A=select(n->n>1,apply(n->p^valuation(n,p),C)));
      my(key=[A,targets[t]],out);
      if(!mapisdefined(answers,key,&out),
        out=qr_mixed_lift(A,targets[t][2],p,targets[t][3],kernels);
        mapput(answers,key,out)
      );
      total[t]+=out
    )
  ));
  print("D <= ",bound,", fields = ",fields,", mixed field-target tests = ",fields*#targets);
  for(t=1,#targets,print("[p,target,coordinate] = ",targets[t],", [maps, marked lines, zero evaluations, signed sum] = ",total[t]));
  for(t=1,3,
    my(A=if(t==3,[25,5],[27,9,3]),p=if(t==3,5,3),B=if(t==3,[5,5],if(t==2,[9,3],[3,3,3])));
    print("finite mixed test ",[A,B,p,2]," = ",qr_mixed_lift(A,B,p,2,kernels))
  );
  print("PASS order-p lines for mixed quotient lifts")
};
