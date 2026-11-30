\\ Independent quartic descent for the ordinary and p-inverted mirror groups.

module_type(rel,p,k) = {
  my(rows=matsize(rel)[1]);
  if(rows==0,return([]));
  return(Vec(select(x->x>1,matsnf(matconcat([rel,p^k*matid(rows)])))))
}

mirror_groups(D,p,depths,verbose) = {
  my(pd=(-1)^((p-1)/2)*p,F=quaddisc(pd*D));
  if(D>=-4 || !isfundamental(D) || D==pd || !isprime(p) || p==2,error("invalid quadratic pair"));
  my(K=bnfinit(quadpoly(D,'y),1),E=bnfinit(polredabs(polcompositum(quadpoly(D,'y),quadpoly(pd,'y))[1]),1));
  if(!bnfcertify(K) || !bnfcertify(E) || poldegree(E.pol)!=4,error("quadratic or quartic certificate"));
  my(froot=nfroots(E,'x^2-F)[1],droot=nfroots(E,'x^2-D)[1]);
  my(sigs=select(s->nfgaloisapply(E,s,froot)==froot && nfgaloisapply(E,s,droot)==-droot,nfgaloisconj(E)));
  if(#sigs!=1,error("quadratic involution"));
  my(sigma=sigs[1],r=#E.cyc,relations=matdiagonal(E.cyc),identity=matid(r));
  for(j=1,r,
    my(moved=nfgaloisapply(E,sigma,E.gen[j]),v=bnfisprincipal(E,moved,0)+identity[,j]);
    relations=matconcat([relations,v])
  );
  my(away=relations,Ps=idealprimedec(E,p),pairs=0);
  for(j=1,#Ps,
    away=matconcat([away,bnfisprincipal(E,Ps[j],0)]);
    if(idealhnf(E,nfgaloisapply(E,sigma,Ps[j]))!=idealhnf(E,Ps[j]),pairs++)
  );
  if(pairs!=2*(kronecker(D,p)==1),error("Brauer correction ",[D,p,pairs]));
  my(P=idealprimedec(K,p)[1],old=matdiagonal(K.cyc),localized=matconcat([old,bnfisprincipal(K,P,0)]));
  for(j=1,#depths,
    my(k=depths[j],ordinary=module_type(old,p,k),strict=module_type(relations,p,k));
    my(sclass=module_type(away,p,k),known=module_type(localized,p,k));
    if(strict!=ordinary || sclass!=known,error("quartic eigenspace ",[D,p,k,ordinary,strict,sclass,known]));
    my(evenK=if(pairs,concat([p^k],sclass),sclass));
    if(verbose,print("D=",D," p=",p," k=",k," mirror=",F," strict=",strict," even K mod p^k=",evenK));
    if(!pairs && evenK!=ordinary,error("nonsplit recovery"))
  );
  return(#depths)
}

mirror_all() = {
  my(tests=0);
  for(i=1,7,tests+=mirror_groups([-23,-39,-87,-419,-1423,-4027,-3299][i],3,[1,2,3],1));
  tests+=mirror_groups(-11199,5,[1,2],1);
  tests+=mirror_groups(-1591,7,[1,2],1);
  for(t=5,300,if(isfundamental(-t),
    for(j=1,3,my(p=[3,5,7][j]);if(-t!=(-1)^((p-1)/2)*p,
      tests+=mirror_groups(-t,p,[1,2],0)))));
  print("Independent quartic truncation checks=",tests);
  print("All ordinary and p-inverted mirror eigenspaces passed")
}

real_mirror_mean(Y) = {
  my(all=Map(),split=Map(),separate=0,N=0,ordinary=0,even=0,eligible=0,cubeweight=0);
  foreach(nflist("S3",[1,3*Y],1),f,
    my(D=nfdisc(f));
    if(!isfundamental(D) || D==-3,next);
    my(F=if(D%3,-3*D,-D/3),a=0,b=0);if(F>Y,next);
    mapisdefined(all,D,&a);mapput(all,D,a+1);
    if(kronecker(D,3)==1 && #idealprimedec(nfinit(f),3)==3,
      mapisdefined(split,D,&b);mapput(split,D,b+1))
  );
  for(F=2,Y,
    if(!isfundamental(F),next);
    my(D=if(F%3,-3*F,-F/3),c=0,s=0);
    mapisdefined(all,D,&c);mapisdefined(split,D,&s);
    my(A=quadclassunit(D)[2],T=prod(i=1,#A,gcd(3,A[i])),E=T);
    if(T!=1+2*c,error("ordinary cubic count ",[D,T,c]));
    if(kronecker(D,3)==1,
      eligible++;
      my(cube=1);
      if(T>1,
        my(K=bnfinit(quadpoly(D),1),v=bnfisprincipal(K,idealprimedec(K,3)[1],0));
        if(!bnfcertify(K),error("split prime certificate"));
        cube=prod(i=1,#K.cyc,if(K.cyc[i]%3,1,v[i]%3==0));separate++
      );
      E=if(cube,3*T,T);cubeweight+=cube*T;
      if(E!=3*(1+2*s),error("localized cubic count ",[D,E,s]))
    );
    N++;ordinary+=T;even+=E
  );
  if(even-ordinary!=2*cubeweight,error("strict and localized difference"));
  print("Real mirror X=",Y," fields=",N," strict total=",ordinary," even K total=",even,
    " eligible split=",eligible," ordinary cube weight=",cubeweight,
    " independent nontrivial prime coordinates=",separate);
  my(z=3.^(-1/3),a=(1+z)^3/6,b=(1+z)*(1+z^2)/2,u=(1+z)*(1+z^2),r=z^3*(1+z)^2);
  print("Secondary multipliers strict, even and excess = ",
    [(3^(-5/6)*u+3^(5/6)*r)/(u+r),(3^(-5/6)*(3*a+b)+3^(5/6)*r)/(u+r),
     3^(-5/6)*z*(1+z)/(u+r)]);
  print("All real mirror cubic comparisons passed")
}

default(parisizemax,768000000);
mirror_all();
real_mirror_mean(100000);
quit
