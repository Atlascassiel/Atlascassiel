\\ Read check-mirror-trace-powers.gp first for trace_lattice.
\\ Run trace_class_census(120000). All orientation and rank checks are exact.

\\ Fix the basis orientation once per complex cubic. The index must keep its sign.
cubic_orientation_data(E) = {
  my(B=matid(3), theta=B[,2], square=nfeltmul(E,theta,theta));
  if(nfalgtobasis(E,1)!=B[,1],error("first basis element is not one"));
  my(s1=nfelttrace(E,theta), s2=(s1^2-nfelttrace(E,square))/2, s3=nfeltnorm(E,theta));
  my(index=matdet(matconcat([B[,1],theta,square])), P=x^3-s1*x^2+s2*x-s3);
  if(poldisc(P)!=index^2*E.disc,error("signed power-basis index"));
  return([P,s1,s2,s1*s2-3*s3,index])
};

\\ The norm-a ideal is (a,(-b+sqrt(-D))/2). Its character takes values in Z/3.
\\ Return +1 or -1 for the two rotations, and zero for the identity.
cubic_prime_sign(data,D,b,q) = {
  if(D%q==0,return(0));
  if(kronecker(-D,q)!=1,error("factor of primitive norm is not split"));
  my(P=data[1],s1=data[2],s2=data[3],S=data[4],idx=data[5]);
  if(idx%q==0,return(0));
  my(t=Mod(Mod(1,q)*x,Mod(1,q)*P), frob=t^q);
  if(frob==t,return(0));
  my(v=lift(t^2*frob));
  my(tr=3*polcoef(v,0)+s1*polcoef(v,1)+(s1^2-2*s2)*polcoef(v,2));
  my(plus=(S-idx*b)/2, minus=(S+idx*b)/2);
  if(denominator(plus)!=1 || denominator(minus)!=1 || (plus-minus)%q==0,error("orientation residues"));
  if(Mod(plus,q)==tr,return(1));
  if(Mod(minus,q)==tr,return(-1));
  error("cyclic Frobenius trace outside its two allowed residues")
};

cubic_form_reading(data,D,a,b) = {
  my(fac=factor(a), localterms=vector(matsize(fac)[1],i,
    [fac[i,1],fac[i,2],cubic_prime_sign(data,D,b,fac[i,1])]));
  return([sum(i=1,#localterms,localterms[i][2]*localterms[i][3])%3,localterms])
};

trace_line_key(Q) = {
  my(v=Vec(qfbred(Q)));
  return([v[1],abs(v[2]),v[3]])
};

\\ Independently recover the Bhargava--Varma cubic from I and a generator of I^3.
ideal_binary_cubic(K,D,Q) = {
  my(v=Vec(Q),n=v[1],w=Mod(x,K.pol),beta=(v[2]-D%2)/2+w);
  my(I=idealhnf(K,n,beta),J=idealpow(K,I,3),h=n^3,z=J[,1],t=J[,2]);
  my(A=nfeltnorm(K,z)/h,C=nfeltnorm(K,t)/h,B=nfeltnorm(K,z+t)/h-A-C);
  my(red=qfbredsl2(Qfb(A,B,C)));
  if(Vec(red[1])[1]!=1,error("corrected cube ideal is not principal"));
  my(alpha=nfbasistoalg(K,J*red[2][,1]));
  if(idealhnf(K,alpha)!=J,error("cube generator"));
  my(co=vector(4,k,polcoef(lift(n^(4-k)*beta^(k-1)/alpha),1)));
  my(a=co[1],b=co[2],c=co[3],d=co[4]);
  if(denominator(co)!=1 || [b^2-a*c,b*c-a*d,c^2-b*d]!=v,error("reconstructed Hessian ",[D,v,co]));
  if(!a,error("reducible cubic over nontrivial class"));
  return(co)
};

trace_class_census(bound) = {
  my(fund=vector(bound,D,isfundamental(-D)), real=vector(bound,D,List()), neg=vector(bound,D,List()));
  my(shelves=vector(3),zeroCols=0,rankOne=0,rankOneLift=0,fields=0,pairs=0,maxPrime=0);
  my(ramTests=0,twoTests=0,indexTests=0,degreeThree2=0,cancellations=0,reinforcements=0);
  my(cuts=[1,5,13,31],selected=matrix(#cuts,2),signTable=matrix(3,3),cubicCount=0);
  my(mirrorTypes=vector(3),matchedTypes=matrix(3,2),selectedTypes=matrix(3,2));
  my(primePairBalance=matrix(3,3));
  my(exCancel=[],exReinforce=[],exMixed=[],realpol=nflist("S3",[1,27*bound],0));
  my(negpol=nflist("S3",[1,bound],1));
  for(i=1,#negpol,
    my(d=-nfdisc(negpol[i]));
    if(d>4 && fund[d],listput(neg[d],negpol[i]))
  );
  for(i=1,#realpol,
    my(P=realpol[i],d=nfdisc(P),D=0,shelf=0);
    if(d%27==0 && d/27<=bound && fund[d/27],D=d/27;shelf=3,
      if(d%3==0 && d/3<=bound && (d/3)%3 && fund[d/3],D=d/3;shelf=2,
        if(d%3 && 3*d<=bound && fund[3*d],D=3*d;shelf=1)
      )
    );
    if(D<=4,next);
    my(K=nfinit(P),L=trace_lattice(K),Q=qfbred(L[3]),v=Vec(Q));
    if(L[2]!=if(shelf==1,1,3) || v[2]^2-4*v[1]*v[3]!=-D || 3*v[1]^2>D,
      error("trace content, discriminant or reduction ",[D,d,Q]));
    listput(real[D],[P,Q,shelf]); shelves[shelf]++
  );
  for(D=5,bound,
    if(!fund[D],next);
    fields++;
    my(n=#real[D], M=matrix(n,n), zeros=0,keys=List());
    if(n!=#neg[D],error("real and complex cubic counts differ ",D));
    my(r=valuation(2*n+1,3));
    if(3^r!=2*n+1,error("cubic count is not a projective space ",D));
    my(rows=vector(n,i,cubic_orientation_data(nfinit(neg[D][i]))));
    my(quadratic=if(n,nfinit(quadpoly(-D)),0));
    for(j=1,n,
      my(col=real[D][j],v=Vec(col[2]),a=v[1],b=v[2],c=v[3]);
      \\ Composition yields the order-three class used in the least-norm test.
      \\ The matrix M itself uses the original primitive trace form.
      my(line=qfbpow(col[2],2),unit=Qfb(1,D%2,(D+D%2)/4));
      if(line==unit || qfbpow(line,3)!=unit,error("wrong order of trace line ",[D,col]));
      listput(keys,trace_line_key(line));
      my(least=Vec(line),co=ideal_binary_cubic(quadratic,D,line),normfac=factor(least[1]));
      my(mon=x^3+3*co[2]*x^2+3*co[1]*co[3]*x+co[1]^2*co[4]);
      if(!nfisisom(mon,col[1]),error("binary cubic belongs to another mirror field ",[D,co,col]));
      my(mirror=nfinit(col[1]),topType=vector(3),factorType=Map());
      cubicCount++;
      for(k=1,matsize(normfac)[1],
        my(q=normfac[k,1], localGood=(co[1]%q!=0 && (co[2]^2-co[1]*co[3])%(q^2)!=0 && (co[2]*co[3]-co[1]*co[4])%q!=0));
        if(localGood!=(D%q!=0 && normfac[k,2]==1),error("local squarefree-split predicate"));
        if(localGood && q>3,
          my(typ=if(q%3==2,2,if(Mod(co[1]*least[2],q)^((q-1)/3)==1,1,3)));
          my(deg=vecsort(apply(P->P.f,idealprimedec(mirror,q))));
          if(deg!=[[1,1,1],[1,2],[3]][typ],error("mirror splitting ",[D,q,deg,typ]));
          mirrorTypes[typ]++;
          topType[typ]=q;
          mapput(factorType,q,typ);
          if(n==1,matchedTypes[typ,1+(cubic_prime_sign(rows[1],D,least[2],q)!=0)]++)
        )
      );
      for(i=1,n,
        my(z=cubic_form_reading(rows[i],D,a,b),u=z[1],terms=z[2]);
        M[i,j]=u; pairs++;
        my(zline=cubic_form_reading(rows[i],D,least[1],least[2]));
        if(zline[1]!=(2*u)%3,error("oriented squared class"));
        if(n==1,
          my(top=0,actual=0);
          for(k=1,#zline[2],
            my(term=zline[2][k],typ);
            if(term[2]==1 && D%term[1]!=0,top=term[1];actual=term[3]%3);
            if(mapisdefined(factorType,term[1],&typ),
              my(rest=sum(h=1,#zline[2],if(h==k,0,zline[2][h][2]*zline[2][h][3])));
              my(match=((term[3]+rest)%3==0));
              if(match!=(u==0),error("leave-one-prime balance ",[D,term,rest,u]));
              primePairBalance[typ,1]++;primePairBalance[typ,2]+=match;
              primePairBalance[typ,3]+=3*match-1
            )
          );
          if(top,
            my(wanted=(actual-zline[1])%3);
            signTable[wanted+1,actual+1]++;
            if((actual==wanted)!=(u==0),error("selected local test"))
          );
          for(k=1,#cuts,if(top>cuts[k],selected[k,1]++;selected[k,2]+=(u==0)));
          for(k=1,3,if(topType[k],
            my(val=cubic_prime_sign(rows[i],D,least[2],topType[k])%3,want);
            want=(val-zline[1])%3;
            selectedTypes[k,1]++;selectedTypes[k,2]+=(val==want)
          ))
        );
        \\ Properly equivalent form, with a different norm and factorization.
        if(cubic_form_reading(rows[i],D,c,-b)[1]!=u,error("basis dependence ",[D,i,j,v]));
        if(cubic_form_reading(rows[i],D,a,-b)[1]!=(-u)%3,error("conjugation ",[D,i,j,v]));
        my(nonzero=0);
        for(k=1,#terms,
          my(q=terms[k][1],s=terms[k][3]);
          maxPrime=max(maxPrime,q);
          if(D%q==0,ramTests++,if(rows[i][5]%q==0,indexTests++));
          if(q==2,twoTests++;if(s,degreeThree2++));
          if((terms[k][2]*s)%3,nonzero++)
        );
        if(nonzero>=2,
          if(u==0,cancellations++;if(!#exCancel,exCancel=[D,neg[D][i],col[1],v,terms,u]),
            reinforcements++;if(!#exReinforce,exReinforce=[D,neg[D][i],col[1],v,terms,u]))
        )
      );
      if(M[,j]==vector(n)~,zeros++)
    );
    if(#Set(Vec(keys))!=n,error("duplicated squared trace line ",D));
    my(r2=valuation(2*zeros+1,3),mr=if(n,matrank(Mod(1,3)*M),0));
    if(3^r2!=2*zeros+1 || mr!=r-r2,error("column count and matrix rank ",[D,M]));
    if(n==1,rankOne++;rankOneLift+=zeros);
    if(n>1 && zeros && zeros<n && !#exMixed,exMixed=[D,Mat(M),mr,zeros]);
    zeroCols+=zeros;
    \\ Independent comparison after every entry and both ranks are fixed.
    my(check=bnfinit(quadpoly(-D)));
    if(!bnfcertify(check),error("quadratic class group not certified ",D));
    if([r,r2]!=vector(2,k,sum(j=1,#check.cyc,check.cyc[j]%3^k==0)),
      error("certified ranks differ ",[D,r,r2,check.cyc]))
  );
  print("D <= ",bound,", certified fields D>4 = ",fields,", real cubics [D/3,3D,27D] = ",shelves);
  print("real/complex pairs = ",pairs,", zero columns = ",zeroCols,", largest prime in reduced norms = ",maxPrime);
  print("rank-one fields = ",rankOne,", rank-one with order nine = ",rankOneLift,", signed count = ",3*rankOneLift-rankOne);
  print("ramified factors = ",ramTests,", unramified factors dividing signed index = ",indexTests,
    ", factors at 2 = ",twoTests,", degree-three factors at 2 = ",degreeThree2);
  print("at least two nonzero local terms: zero/nonzero total = ",[cancellations,reinforcements]);
  print("first cancellation [D, complex cubic, real cubic, reduced trace form, [q,exponent,sign], total mod 3] = ",exCancel);
  print("first nonzero total from multiple terms = ",exReinforce);
  print("first mixed field [D, matrix, rank, zero columns] = ",exMixed);
  print("binary cubics reconstructed and checked against their reduced Hessians = ",cubicCount);
  print("largest unramified prime of exponent one above ",cuts,", rank-one [eligible,matches] = ",selected);
  print("required versus observed selected-prime readings (rows and columns 0,1,2) = ",signTable);
  print("mirror types [split,mixed,inert] at unramified exponent-one primes q>3 = ",mirrorTypes);
  print("rank-one prime factors: mirror type versus complex cubic [split,inert] = ",matchedTypes);
  print("rank-one selecting the largest q>3 of each mirror type [eligible,matches] = ",selectedTypes);
  print("rank-one counting every eligible prime q>3 [pairs,matches,signed sum] = ",primePairBalance);
  print("PASS trace class census")
};
