\\ Exact rational interpolation on reciprocal p-power torsion sizes.

node_poly(p,a,h) = {
  my(c=1/p^a,P=x/c);
  for(k=0,a+h,if(k!=a,P*=((x-1/p^k)/(c-1/p^k))));
  return(P)
}

check_nodes() = {
  my(nd=0,shapes=0);
  forprime(p=3,11,for(a=0,9,forstep(h=2,6,2,
    my(P=node_poly(p,a,h),d=h+1,bound=1/prod(j=1,d,p^j-1));
    my(peak=p^(-d*(d+1)/2)*prod(j=1,a,(1-p^(-d-j))/(1-p^(-j))));
    if(subst(P,x,p^(-a-d))!=peak || peak>bound,error("exact peak"));
    for(n=0,25,my(y=subst(P,x,1/p^n));nd++;
      if(n==a,if(y!=1,error("marked node")),
        if(n<=a+h,if(y,error("other node")),
          if(y<0 || y>peak || subst(P,x,p^(-n-1))>y/(p-1),error("tail bound ",[p,a,h,n,y]))
        )
      )
    )
  )));
  print("exact interpolation values=",nd," trivial 3-target at first omitted rank=",
    subst(node_poly(3,0,2),x,1/27)," uniform error bound=",1/416,
    " rank-three tail bound using the limiting first moment=",1/18954)
}

profile_size(p,cyc,j) = prod(i=1,#cyc,gcd(cyc[i],p^j));

census_nodes(X) = {
  my(fam=Map(),N=0,cert=0);
  for(m=3,X,my(D=-m);if(!isfundamental(D),next);
    my(h=qfbclassno(D),cyc=[]);N++;
    if(h%3==0,my(K=bnfinit(quadpoly(D),1));
      if(!bnfcertify(K) || K.no!=h,error("uncertified group"));
      cyc=select(n->n>1,apply(n->3^valuation(n,3),K.cyc));cert++
    );
    my(z=0);mapisdefined(fam,cyc,&z);mapput(fam,cyc,z+1)
  );
  my(keys=Vec(fam),goals=[[],[3],[9],[3,3],[9,3]]);
  for(w=1,#goals,my(G=goals[w],e=if(#G,valuation(G[1],3),0),J=e+1);
    my(P=vector(J,j,node_poly(3,valuation(profile_size(3,G,j),3),2)));
    my(exact=0,score=0);
    for(i=1,#keys,my(A=keys[i],count=mapget(fam,A));
      exact+=count*(A==G);
      score+=count*prod(j=1,J,subst(P[j],x,1/profile_size(3,A,j)))
    );
    if(score<exact || score-exact>N/416,error("full profile approximation"));
    print("3-target=",G," actual count=",exact," h=2 polynomial total=",score)
  );
  print("X=",X," fields=",N," certified nontrivial 3-parts=",cert)
}

model_first(p) = {
  my(R=6,m=30,E=prod(i=1,m,1-1/p^i),series=0);
  for(r=0,R,my(eta=prod(i=1,r,1-1/p^i));series+=p^(-r*(r+1))/eta^2);
  my(L=E*(1-p^(-m)/(p-1))*series);
  my(U=E*series+4*p^(-(R+1)^2)/(1-p^(-(2*R+3))));
  print("p=",p," model split p-power probability in rational interval [",
    floor(L*10^10/2)/10^10,", ",ceil(U*10^10/2)/10^10,"]")
}
matched_moments(p,k) = {
  my(m=k+2,pts=vector(m+1,j,p^(-(j-1))));
  my(weights=vector(m+1,i,pts[i]/prod(j=1,m+1,if(i==j,1,pts[i]-pts[j]))));
  for(t=-1,k,if(sum(i=1,m+1,weights[i]*pts[i]^t)!=0,error("moment mismatch ",t)));
  my(S=sum(i=1,m+1,max(weights[i],0)),E=sum(i=1,m+1,max(weights[i],0)/pts[i])/S);
  my(mix=1/(E-1),gap=mix*weights[1]/S);
  if(gap!=p/((p^(k+2)-1)*prod(i=1,k,1+p^i)),error("gap formula"));
  print("p=",p," mixed moments through degree ",k," and mean torsion 2: rank-zero gap=",gap);
}
matched_moments(3,3)
check_nodes()
census_nodes(30000)
model_first(3)
model_first(5)
