\\ Direct count of the integral parameters for the C3^2 moment at 3.
\\ Run with PARI/GP and galdata. Every decision in the direct count uses exact arithmetic.
\\ Real embeddings propose a rounded Gram matrix. Norm signs certify it before use.

real_sign(F, t) = sign(nfeltnorm(F,t));
complex_abs2(F, t) = if(t==0, 0, nfeltnorm(F,t)/t);
minkowski_length2(F, t) = t^2+2*complex_abs2(F,t);

lower_gram(F) = {
  my(basis=vector(3,i,nfbasistoalg(F,matid(3)[,i])), scale=256);
  my(Q=matrix(3,3));
  for(i=1,3,for(j=i,3,
    my(u=basis[i],v=basis[j]);
    my(g=(minkowski_length2(F,u+v)-minkowski_length2(F,u)-minkowski_length2(F,v))/2);
    my(nearest=round(scale*nfeltembed(F,g)[1]),diff=scale*g-nearest);
    if(real_sign(F,1-diff)<0 || real_sign(F,1+diff)<0,error("Gram rounding is not certified"));
    Q[i,j]=nearest;Q[j,i]=nearest
  ));
  Q-=3*matid(3);
  for(i=1,3,if(matdet(Q[1..i,1..i])<=0,error("lower Gram matrix is not positive definite")));
  Q
}

\\ One vector from each pair v,-v in the rational ellipsoid.
ellipsoid_pairs(Q, bound) = {
  my(inv=Q^-1,lim=vector(3,i,sqrtint(floor(bound*inv[i,i]))),points=List());
  for(i=0,lim[1],for(j=if(i==0,0,-lim[2]),lim[2],
    my(base=Q[1,1]*i^2+2*Q[1,2]*i*j+Q[2,2]*j^2,lin=2*(Q[1,3]*i+Q[2,3]*j));
    for(k=if(i==0 && j==0,1,-lim[3]),lim[3],
      if(base+k*(lin+Q[3,3]*k)<=bound,listput(points,[i,j,k]~))
    )
  ));
  Vec(points)
}

small_places(F) = {
  my(places=List());
  forprime(q=5,127,
    if(poldisc(F.pol)%q,
      my(roots=polrootsmod(F.pol,q));
      if(#roots,listput(places,[q,roots[1]]);if(#places==4,break))
    )
  );
  Vec(places)
}

residues(w,places) = vector(#places,k,lift(Mod(subst(lift(w),y,places[k][2]),places[k][1])));

\\ For x,y positive and t >= 0, x+y <= t iff t^3-3xy*t-x^3-y^3 >= 0.
star_in_ball(F,a,b,d,H) = {
  my(t=H/2-a);
  if(real_sign(F,t)<0,return(0));
  my(p=2*(t^3-3*complex_abs2(F,a)*t)-27*complex_abs2(F,b));
  real_sign(F,p)>=0 && real_sign(F,p^2-complex_abs2(F,d))>=0
}

coefficient_boxes(F,H,Q,places) = {
  my(A=List(),B=List(),x,H3=H/3);
  my(va=ellipsoid_pairs(Q,256*(H/2)^2));
  for(i=1,#va,
    x=nfbasistoalg(F,va[i]);if(real_sign(F,x)<0,x=-x);
    my(t=H/2-x);
    if(real_sign(F,t)<0 || real_sign(F,t^2-4*complex_abs2(F,x))<0,next);
    my(rr=residues(x,places));
    listput(A,[x,4*x^3,vector(#places,k,(4*rr[k]^3)%places[k][1])])
  );
  my(vb=ellipsoid_pairs(Q,256*H3^3));
  for(i=1,#vb,
    x=nfbasistoalg(F,vb[i]);
    my(u=x^2,v=8*complex_abs2(F,x),d=H3^3-u-v);
    if(real_sign(F,d)<0 || real_sign(F,d^3-27*u*v*H3^3)<0,next);
    my(rr=residues(x,places));
    listput(B,[x,27*x^2,vector(#places,k,(27*rr[k]^2)%places[k][1])])
  );
  [Vec(A),Vec(B)]
}

count_parameters(F,Hs) = {
  my(H=Hs[#Hs],places=small_places(F),ab=coefficient_boxes(F,H,lower_gram(F),places));
  my(A=ab[1],B=ab[2],sq=vector(#places,k,vector(places[k][1],j,issquare(Mod(j-1,places[k][1])))));
  my(counts=vector(#Hs),C=0,M=0,s=0);
  for(i=1,#A,for(j=1,#B,
    my(a=A[i][1],b=B[j][1],pass=1);
    if(poldegree(lift(a))<=0 && poldegree(lift(b))<=0,next);
    for(k=1,#places,
      if(!sq[k][1+(A[i][3][k]-B[j][3][k])%places[k][1]],pass=0;break)
    );
    if(!pass,next);
    my(d=A[i][2]-B[j][2],c);
    if(d==0 || !nfeltissquare(F,d,&c),next);
    c=nfbasistoalg(F,c);
    if(!star_in_ball(F,a,b,d,H),next);
    my(poly=x^3-a*x-b);
    if(#nfroots(F,poly),next);
    if(C==0,C=polcompositum(F.pol,y^2+y+1,1)[1];M=nfinit(C[1]);s=1+2*C[3]);
    my(z=(subst(lift(c),y,C[2])+3*s*subst(lift(b),y,C[2]))/2);
    if(denominator(nfalgtobasis(M,z))!=1 || #nfroots(M,x^3-z),error("resolvent degree or integrality"));
    my(good=idealnorm(F,rnfdisc(F,poly)[1])==1);
    if(good!=(idealnorm(M,rnfdisc(M,x^3-z)[1])==1),error("local descent"));
    if(good,for(k=1,#Hs,if(star_in_ball(F,a,b,d,Hs[k]),counts[k]+=4)))
  ));
  [counts,#A*#B]
}

\\ This comparison constructs the target fields separately and counts vectors numerically.
trace_ball_counts(L,Hs) = {
  my(E=matid(9),sig=select(t->t!=x,nfgaloisconj(L))[1]);
  my(S=matconcat(vector(9,j,nfgaloisapply(L,sig,E[,j]))),K=matkerint(E+S+S^2));
  my(emb=vector(6,j,nfeltembed(L,K[,j])),sigL=L.sign);
  my(G=matrix(6,6,i,j,sum(k=1,sigL[1]+sigL[2],if(k<=sigL[1],1,2)*real(emb[i][k]*conj(emb[j][k])))));
  vector(#Hs,j,qfminim(G,Hs[j],0,2)[1])
}

worked_height() = {
  my(F=nfinit(y^3+10*y-1),r=Mod(y,F.pol),a=4-3*r,b=1+2*r,c=11+18*r,d=c^2);
  if(vector(3,i,nfeltnorm(F,[a,b,c][i]))!=[397,49,42803],error("worked norms"));
  if(star_in_ball(F,a,b,d,48) || !star_in_ball(F,a,b,d,49),error("worked cutoff"));
  my(t=15/2-a,p=2*(t^3-3*complex_abs2(F,a)*t)-27*complex_abs2(F,b));
  if([real_sign(F,t),real_sign(F,p),real_sign(F,p^2-complex_abs2(F,d))]!=[1,-1,1],error("sign control"));
  if(star_in_ball(F,a,b,d,15),error("false positive from squaring"))
}

run_census() = {
  worked_height();
  my(bounds=[2500,5000,7500,10000],Hs=[41/2,61/2],byD=Map(),N=vector(4),fc=vector(4),nc=vector(4),pairs=0);
  my(cubics=nflist("S3",[1,bounds[4]],1));
  for(i=1,#cubics,
    my(D=nfdisc(cubics[i]));if(!isfundamental(D),next);
    my(F=nfinit(subst(cubics[i],x,y)),result=count_parameters(F,Hs));pairs+=result[2];
    for(j=1,4,if(-D<=bounds[j],fc[j]++));
    mapput(byD,D,if(mapisdefined(byD,D),mapget(byD,D),vector(#Hs))+result[1])
  );
  my(tot=vector(4,j,vector(#Hs)),wt=vector(4,j,vector(#Hs)),support=List());
  for(d=3,bounds[4],
    my(D=-d);if(!isfundamental(D),next);
    my(cl=bnfinit(quadpoly(D,y),1));if(!bnfcertify(cl),error("quadratic class group certificate"));
    my(r=sum(i=1,#cl.cyc,cl.cyc[i]%3==0),z=if(mapisdefined(byD,D),mapget(byD,D),vector(#Hs)));
    for(j=1,4,if(d<=bounds[j],N[j]++;tot[j]+=z;wt[j]+=d*z));
    if(r<2,if(z!=vector(#Hs),error("unexpected field at ",D));next);
    my(c=nflist("S3",d,1),ct=0,external=vector(#Hs));
    for(i=1,#c,
      my(base=bnfinit(subst(c[i],x,y),1));if(!bnfcertify(base),error("cubic class group certificate"));
      my(ray=bnrinit(base,1),subgroups=subgrouplist(ray,[3]));
      for(k=1,#subgroups,
        my(L=nfinit(polredabs(bnrclassfield(ray,subgroups[k],2))));
        external+=trace_ball_counts(L,Hs);ct++
      )
    );
    if(ct!=(3^r-1)*(3^r-3)/12 || 3*z!=2*external,error("independent field census at ",D));
    for(j=1,4,if(d<=bounds[j],nc[j]+=ct));
    listput(support,[D,z,external])
  );
  if(N!=[763,1524,2277,3043] || fc!=[231,508,782,1062] || nc!=[0,12,20,28],error("family sizes"));
  if(tot!=[[0,0],[12,40],[16,68],[16,76]] || wt!=[[0,0],[44888,144424],[71220,311148],[71220,385144]],error("parameter counts"));
  if(pairs!=4120093,error("coefficient pair counts ",pairs));
  print("Quadratics, cubics, nonics: ",[N,fc,nc]);
  print("Integral parameter counts: ",tot);
  print("Weighted integer numerators: ",wt);
  print("Candidate coefficient pairs up to the sign of b: ",pairs);
  print("Rank-two discriminants, direct counts, independent trace counts: ",Vec(support))
}

default(realprecision,70);
default(parisizemax,600000000);
iferr(run_census(),err,print("FAILED: ",err);quit(1));
quit(0);
