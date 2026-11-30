\\ Cubic fields of negative fundamental discriminant and their normal closures.
\\ PARI/GP. Each class group used in the comparisons is certified.

three_part(c) = select(t->t>1,apply(t->3^valuation(t,3),Vec(c)));
frame(t,k) = prod(i=0,k-1,t-3^i);
torsion(c,j) = prod(i=1,#c,gcd(c[i],3^j));

verify_marked_closure(f,D,wanted,showcase) = {
  my(P=polredbest(nfsplitting(f)),L=bnfinit(P,1),n=#L.cyc);
  if(!bnfcertify(L),error("sextic class group certification failed"));
  if(L.disc!=D^3,error("unexpected sextic discriminant"));
  my(K=L.nf,auts=nfgaloisconj(K),rot=List());
  for(i=1,#auts,
    my(a=auts[i]);
    if(a!=x && lift(nfgaloisapply(K,a,nfgaloisapply(K,a,a)))==x,listput(rot,a))
  );
  if(#rot!=2,error("expected two rotations"));
  my(prs=List());
  forprime(q=2,2000,
    my(v=idealprimedec(K,q));
    if(#v==2 && v[1].e==1 && v[1].f==3,
      listput(prs,[q,v]);if(#prs==2,break))
  );
  if(#prs!=2,error("need two unramified rotation primes"));
  my(Bcase=[],heightcase=0,qcase=0);
  for(i=1,2,
    my(a=rot[i],A=matrix(n,n),R);
    for(j=1,n,A[,j]=bnfisprincipal(L,nfgaloisapply(K,a,L.gen[j]),0));
    R=if(n,mathnf(matconcat([matdiagonal(L.cyc),A-matid(n)])),matrix(0,0));
    my(B=if(n,three_part(matsnf(R)),[]),top=if(#B,valuation(B[1],3),0));
    for(j=1,2,for(t=1,2,
      my(v=bnfisprincipal(L,prs[j][2][t],0));
      my(M=if(n,matconcat([R,-v;matrix(1,n),Mat(3)]),Mat(3)));
      if(three_part(matsnf(M))!=wanted,error("marked reconstruction failed at ",D));
      my(ht=-1);
      for(level=1,top+2,
        my(H=if(n,mathnf(matconcat([R,3^level*matid(n)])),matrix(0,0)));
        my(hit=if(n,denominator(H^-1*(3^(level-1)*v))==1,1));
        if(hit && ht<0,ht=level-1);
        if(hit!=(ht>=0) || torsion(wanted,level)!=torsion(B,level)*(1+2*hit),
          error("marked torsion formula failed"))
      );
      if(i==1 && j==1 && t==1,
        Bcase=B;qcase=prs[j][1];heightcase=ht,
        if(B!=Bcase || ht!=heightcase,error("choices changed the index or height")))
    ))
  );
  if(#wanted==1 && three_part(L.cyc)!=if(wanted[1]==3,[],[wanted[1]/3]),
    error("cyclic tower criterion failed"));
  if(showcase,print("D=",D," f=",f," sextic=",three_part(L.cyc)," coinvariants=",Bcase,
    " q=",qcase," mark height=",heightcase," reconstructed=",wanted));
  [Bcase,heightcase]
}

cubic_descent(bound,sextic_bound) = {
  my(cubics=nflist("S3",[1,bound],1),counts=vector(bound),ground=vector(bound));
  my(quadratic=vector(4),cubic=vector(4),Q=0,F=0,sextics=0,Ur=0,hist=Map(),seen=Map());
  my(fibers=vector(bound,i,vector(6)),marks=Map(),joint=Map(),ordinary=Map(),complete=0);
  for(t=1,bound,
    my(D=-t);if(!isfundamental(D),next);
    my(K=bnfinit(quadpoly(D),1));if(!bnfcertify(K),error("quadratic certification"));
    ground[t]=three_part(K.cyc);
    my(T=3^#ground[t]);Q++;
    my(type=Str(ground[t]));
    mapput(ordinary,type,if(mapisdefined(ordinary,type),mapget(ordinary,type),0)+1);
    for(k=0,3,quadratic[k+1]+=frame(T,k+1))
  );
  for(i=1,#cubics,
    my(f=cubics[i],D=nfdisc(f));if(!isfundamental(D),next);
    my(t=-D,C=bnfinit(f,1));if(!bnfcertify(C),error("cubic certification"));
    my(wanted=ground[t],u=three_part(C.cyc),U=3^#u);
    if(#wanted!=1+#u,error("Gerth rank failed at ",D));
    counts[t]++;F++;Ur+=U;
    for(k=0,3,cubic[k+1]+=frame(U,k));
    my(s=Str(wanted));
    mapput(hist,s,if(mapisdefined(hist,s),mapget(hist,s),0)+1);
    if(t<=sextic_bound || t==3299 || t==4027,
      my(showcase=(#wanted>1 || wanted==[9]) && !mapisdefined(seen,s));
      my(b=verify_marked_closure(f,D,wanted,showcase));sextics++;
      for(j=0,5,fibers[t][j+1]+=torsion(b[1],j));
      my(key=Str(b));mapput(marks,key,if(mapisdefined(marks,key),mapget(marks,key),0)+1);
      my(pair=Str([b[1],#u]));mapput(joint,pair,if(mapisdefined(joint,pair),mapget(joint,pair),0)+1);
      if(showcase,mapput(seen,s,1))
    )
  );
  for(t=1,bound,
    if(!isfundamental(-t),next);
    if(2*counts[t]!=3^#ground[t]-1,error("Hasse fiber failed at ",-t));
    if(counts[t] && (t<=sextic_bound || t==3299 || t==4027),
      complete++;
      my(r=#ground[t],v=1);
      for(j=0,5,
        v=3*fibers[t][j+1]-3*(3^(r-1)-1)/2*v;
        if(v!=torsion(ground[t],j+1),error("unmarked reconstruction failed")))
    )
  );
  for(k=0,3,if(quadratic[k+1]!=2*3^k*cubic[k+1],error("frame identity")));
  print("quadratic fields=",Q," cubic fields=",F," certified sextics=",sextics,
    " marked reconstructions=",8*sextics);
  print("quadratic frame sums k=1..4 ",quadratic," cubic frame sums k=0..3 ",cubic);
  print("unmarked six-level reconstructions=",complete," cubic counts by [kernel, mark height]=",Mat(marks));
  print("cubic sum of 3-torsion=",Ur," mean=",Ur/F," type counts by quadratic group=",Mat(hist));
  if(sextic_bound==bound,
    my(qrows=Mat(ordinary),frows=Mat(joint));
    for(i=1,matsize(qrows)[1],print("QDATA ",qrows[i,1]," ",qrows[i,2]));
    for(i=1,matsize(frows)[1],print("FDATA ",frows[i,1]," ",frows[i,2]))
  );
  print("all cubic descent checks passed")
}

default(parisizemax,750000000);
cubic_descent(10000,10000);
quit
