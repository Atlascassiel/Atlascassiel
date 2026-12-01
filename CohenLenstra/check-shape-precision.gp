\\ Shape-dependent precision for imaginary quadratic p-class groups.
value_at(F,i) = {
  my(f=abs(F),n=i+1,bern=sum(j=0,n,binomial(n,j)*bernfrac(j)*f^j*'x^(n-j)));
  if(F==1 || !isfundamental(F) || kronecker(F,-1)!=(-1)^n,error("mirror character"));
  -2*sum(a=1,(f-1)\2,kronecker(F,a)*subst(bern,'x,a))/(f*n)
};

class_shape(D,h,p) = {
  my(G=quadclassunit(D),one=Qfb(1,D%2,((D%2)^2-D)/4),bases=List(),exps=List());
  if(G[1]!=h || prod(j=1,#G[2],G[2][j])!=h,error("group order ",D));
  for(j=1,#G[2],my(o=G[2][j],e=valuation(o,p));
    if(qfbred(qfbpow(G[3][j],o))!=one,error("generator relation ",D));
    if(e>0,listput(exps,e);listput(bases,qfbpow(G[3][j],o/p))));
  for(k=1,p^#bases-1,my(t=k,c=one);
    for(j=1,#bases,c=qfbcomp(c,qfbpow(bases[j],t%p));t=t\p);
    if(qfbred(c)==one,error("dependent torsion ",[D,p,k])));
  vecsort(Vec(exps),,4)
};

node_check(D,p) = {
  my(pd=(-1)^((p-1)/2)*p,F=quaddisc(pd*D),h=qfbclassno(D),e=class_shape(D,h,p));
  my(exps=Set(apply(j->(p-1)*j/2,[1,3,5,p])),n=#exps);
  my(t=apply(j->(1+p)^(-j)-1,exps));
  my(y=apply(j->(1-kronecker(F,p)*p^j)*value_at(F,j),exps),z=(1-kronecker(D,p))*h);
  my(checked=0,gained=0,tight=0);
  for(mask=1,2^n-1,
    my(ids=select(j->bittest(mask,j-1),[1..n]),N=#ids,ks=apply(j->valuation(t[j],p),ids));
    my(H=vecsum(ks),m=vecmin(ks),gain=sum(j=N+1,#e,min(e[j],m)),v=0);
    foreach(ids,j,v+=y[j]*prod(a=1,N,if(ids[a]==j,1,-t[ids[a]]/(t[j]-t[ids[a]]))));
    if(valuation(v-z,p)<H+gain,error("interpolation precision ",[D,p,e,ids,z,v,H,gain]));
    checked++;if(gain,gained++;if(valuation(v-z,p)==H+gain,tight++)));
  [checked,gained,tight]
};

general_tests() = {
  my(rows=0,tests=[0,0,0],by=vector(3),extras=List());
  forstep(D=-350,-5,1,if(!isfundamental(D),next);
    foreach([3,5,7],p,if(D==(-1)^((p-1)/2)*p,next);
      tests+=node_check(D,p);rows++;by[2+kronecker(D,p)]++));
  foreach([[-3299,3],[-4027,3],[-1957*3,3],[-12451,5],[-11199,5],[-3896,3],[-3956,3]],a,
    if(!isfundamental(a[1]),error("selected field ",a));
    my(v=node_check(a[1],a[2]));tests+=v;rows++;by[2+kronecker(a[1],a[2])]++;
    listput(extras,[a[1],a[2],v]));
  print("General fields [field-prime pairs, inert/ramified/split, checks/gains/tight gains] ",[rows,by,tests]);
  print("Selected general-field checks ",Vec(extras))
};

rational_digit(x) = if(valuation(x,3)<0,error("nonintegral interpolation digit ",x),lift(Mod(x,3)));

progression(bound) = {
  my(n=bound\4,lin=vector(n),cube=vector(n),norms=vector(n));
  for(t=1,n,my(c=kronecker(-3,t));
    forstep(j=t,n,t,lin[j]+=t;cube[j]+=t^3;norms[j]+=c));
  my(total=0,by=matrix(6,4),slice=matrix(2,4),high=0,cert=0,full=0,first=Map(),coll=0,gold=0);
  forstep(d=13,bound,24,if(!issquarefree(d),next);
    my(S=0,A=0,B=0,D=-3*d);
    forstep(b=1,sqrtint(d-1),2,my(m=(d-b^2)/4);S+=norms[m];A+=lin[m];B+=cube[m]);
    if(qfbclassno(D)!=2*S,error("independent class number ",d));
    my(e=class_shape(D,2*S,3),r=#e,k=2+sum(j=2,r,min(e[j],2)));
    if(valuation(B-S,3)<k,error("shape precision ",[d,e,S,B,k]));
    my(u=4*(5*S-2*A)/15,v=64*(26*B+S)/63,w=(v-u)/(-15/64));
    my(a=[rational_digit(S),rational_digit(u),rational_digit(w)]);
    my(lam=if(a[1],0,if(a[2],1,if(a[3],2,3))));
    if(lam<min(3,r),error("Iwasawa rank ",[d,e,a]));
    if(d<=12000 || r>=2,
      my(tower=subcycloiwasawa(quadpoly(D),3));
      if(min(tower[1],3)!=lam,error("independent Iwasawa invariant ",[d,tower,a]));gold++);
    total++;by[r+1,lam+1]++;
    if(r>=2,high++;if(valuation(B-S,3)==3,
      if(r!=2 || e[2]!=1,error("fourth-digit certificate ",d));cert++);
      if(lam==2,full++));
    if(valuation(S,3)==2,
      slice[r,lam+1]++;
      my(key=[S%81,A%81,B%81],old);
      if(mapisdefined(first,key,&old),
        if(!coll && old[2]!=r,coll=[old,[d,r],key,a]),
        mapput(first,key,[d,r]))));
  print("Progression [d bound, fields, rank rows vs lambda columns 0/1/2/>=3] ",[bound,total,by]);
  print("Exact order-nine slice rows cyclic/elementary ",slice);
  print("Rank >=2 [all,fourth-digit full shape,lambda=2 exact rank] ",[high,cert,full]);
  print("Opposite type with equal (S,A,B) modulo 81 ",coll);
  print("Direct Iwasawa invariant checks ",gold);
  foreach([7813,15517,91837],d,print("Gold calculation d=",d," ",subcycloiwasawa(quadpoly(-3*d),3)));
  foreach([12,16,20,24,28,32],w,
    print("T3 cusp polynomial weight ",w," ",charpoly(mfheckemat(mfinit([1,w],1),3))))
};

test_all() = { general_tests();progression(120000);print("PASS shape-dependent mirror precision") };
iferr(test_all(),err,print("FAIL ",err);quit(1));
