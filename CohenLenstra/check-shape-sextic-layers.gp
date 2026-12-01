\\ Certify three pairs and compute the ideal-class action for both generators of the first layer.
prime_valuations(K,ideal,mult) = {
  my(f=idealfactor(K,ideal));
  vector(matsize(f)[1],j,[Str(idealhnf(K,f[j,1])),mult*f[j,2]])
};

check_action(K,D,base_expected) = {
  my(f=K.pol,root=Mod(x,f),autos=select(s->Mod(s,f)!=root &&
    subst(s,x,subst(s,x,Mod(s,f)))==root,nfgaloisconj(K)));
  if(#autos!=2,error("expected two generators of order three ",D));
  my(t=#K.cyc,ids=select(i->K.cyc[i]%3==0,[1..t]),r=#ids,answer);
  foreach(autos,s,
    my(action=matrix(t,t));
    for(j=1,t,
      my(ideal=nfgaloisapply(K,s,K.gen[j]),rel=bnfisprincipal(K,ideal,4),v=prime_valuations(K,ideal,1));
      for(i=1,t,if(rel[1][i],v=concat(v,prime_valuations(K,K.gen[i],-rel[1][i]))));
      my(a=rel[2],sums=Map());
      for(i=1,matsize(a)[1],v=concat(v,prime_valuations(K,a[i,1],-a[i,2])));
      foreach(v,z,my(old=0);mapisdefined(sums,z[1],&old);mapput(sums,z[1],old+z[2]));
      foreach(Vec(sums),key,if(mapget(sums,key),error("Galois action ideal relation ",[D,j])));
      action[,j]=rel[1]);
    my(N=matrix(r,r,i,j,Mod(action[ids[i],ids[j]]-(i==j),3)));
    my(inv=Vec(matsnf(matconcat([matdiagonal(K.cyc),action-matid(t)]))));
    my(co=apply(k->3^valuation(k,3),select(k->k%3==0,inv)));
    if(kronecker(D,3)!=1 && co!=base_expected,error("coinvariant group ",[D,co]));
    if(kronecker(D,3)==1 && prod(i=1,#co,co[i])!=3*prod(i=1,#base_expected,base_expected[i]),
       error("split inertia class index ",[D,co]));
    my(ranks=[matrank(N),matrank(N^2),matrank(N^3)]);
    if(!answer,answer=[co,ranks,lift(N)],if(answer[1..2]!=[co,ranks],error("generator choice ",D))));
  print("Coinvariants, ranks of N,N^2,N^3, sample matrix ",[D,answer]);answer
};

tower_case(D,base_expected,first_expected,h_expected) = {
  my(B=bnfinit(quadpoly(D),1));
  if(!bnfcertify(B),error("base-field certification ",D));
  if(B.no!=h_expected,error("ordinary base class number ",[D,B.no,h_expected]));
  my(base=apply(j->3^valuation(j,3),select(j->j%3==0,Vec(B.cyc))));
  if(base!=base_expected,error("base type ",[D,base]));
  my(f=polredbest(polcompositum(quadpoly(D),x^3-3*x+1)[1]),K=bnfinit(f,1));
  my(three=apply(j->3^valuation(j,3),select(j->j%3==0,Vec(K.cyc))));
  if(three!=first_expected,error("first-layer class group ",[D,three]));
  my(G=subcycloiwasawa(quadpoly(D),3),e1=if(#G[3]>=2,G[3][2],G[1]+G[2]));
  if(G[1]!=#three || e1!=valuation(K.no,3),error("independent tower order ",[D,G,three]));
  if(!bnfcertify(K,1),error("first-layer quotient certification ",D));
  check_action(K,D,base_expected);
  print("Certified base/first layer and quadratic Iwasawa data ",[D,B.no,base,three,G]);
  print("First-layer defining polynomial ",f)
};
check_layers() = {
  default(realprecision,256);
  tower_case(-2199,[9],[9,9,9],36);
  tower_case(-6583,[3,3],[9,9,9],36);
  foreach([-19348,-48472],D,if(apply(q->kronecker(D,q),[2,3,5])!=[0,-1,-1],error("local splitting ",D)));
  tower_case(-19348,[9],[9,9,9],36);
  tower_case(-48472,[3,3],[9,9,9],36);
  tower_case(-23439,[9],[27,3,3],144);
  tower_case(-46551,[3,3],[9,9,3],144);
  foreach([[-23,[3],[9]],[-59,[3],[9]],[-1967,[9],[9,3]],[-3896,[3,3],[9,3]]],row,
    my(D=row[1],B=bnfinit(quadpoly(D),1));
    my(K=bnfinit(polredbest(polcompositum(quadpoly(D),x^3-3*x+1)[1]),1));
    if(!bnfcertify(K) || !bnfcertify(B),error("split control certification ",D));
    my(base=apply(j->3^valuation(j,3),select(j->j%3==0,Vec(B.cyc))));
    if(base!=row[2] || check_action(K,D,base)[1]!=row[3],error("split ring comparison ",D)));
  print("PASS first cyclotomic layers")
};
iferr(check_layers(),err,print("FAIL ",err);quit(1));
