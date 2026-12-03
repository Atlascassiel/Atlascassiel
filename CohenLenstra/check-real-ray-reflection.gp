\\ Run with gp -q -s 384M check-real-ray-reflection.gp.
\\ REAL_RAY_MODE=full also runs the census through 100000 and a larger degree-20 example.
\\ REAL_RAY_MODE=library loads the functions only.
ensure(ok,message)=if(!ok,error(message));
truncated(cyc,m)=select(t->t>1,apply(t->gcd(t,m),cyc));
smith_type(M)=Vec(select(t->t>1,matsnf(M)));

\\ C_j(z+1/z)=z^j+z^-j and U_j(z+1/z)=(z^(j+1)-z^(-j-1))/(z-1/z).
cosine_poly(s,j)={
  my(a=2,b=s);
  if(!j,return(a));
  for(i=2,j,my(c=s*b-a);a=b;b=c);
  b
};
sine_ratio(s,j)={
  my(a=0,b=1);
  for(i=2,j,my(c=s*b-a);a=b;b=c);
  b
};

\\ Compute the exponent of the p-adic Hilbert symbol from all tame places.
\\ The inputs in this verifier have coprime ideals, and y is a unit above p.
local_exponent(C,z,p,m,a,y)={
  ensure(gcd(a,abs(norm(y)))==1 && norm(y)%p,"coprime local-symbol inputs");
  my(total=0,fac=idealfactor(C,a*y));
  for(i=1,matsize(fac)[1],
    my(P=fac[i,1]);
    if(P.p==p,next);
    my(va=idealval(C,a,P),vy=idealval(C,y,P),R=nfmodprinit(C,P));
    my(one=nfmodpr(C,1,R),u=one);
    if(vy,u*=nfmodpr(C,a,R)^vy);
    if(va,u/=nfmodpr(C,y,R)^va);
    u=u^((P.p^P.f-1)/m);
    my(root=nfmodpr(C,z,R),v=one,j=0);
    while(v!=u && j<m,v*=root;j++);
    ensure(j<m,"residue is an m-th root of unity");
    total-=j
  );
  total%m
};

\\ A local unit which detects the valuation of a rational Kummer radical.
\\ In the checked cases y=f(zeta)*zeta^c; the Hilbert tests certify each choice.
split_row(p,k)={
  my(m=p^k,C=nfinit(polcyclo(m)),z=Mod(x,C.pol));
  my(anchor=local_exponent(C,z,p,m,1+p,z));
  ensure(gcd(anchor,m)==1 && !local_exponent(C,z,p,m,p,z),"cyclotomic calibration");
  my(choices=concat(vector(5,b,b+1-x),concat(vector(10,j,1+(x-1)^j),vector(10,j,1+2*(x-1)^j))));
  choices=concat(choices,concat(vector(9,j,vector(7,i,1+(i-4)*x+(j-5)*x^2))));
  foreach(choices,f,
    my(y=subst(f,x,z),N=abs(norm(y)));
    if(gcd(N,p*(1+p))>1,next);
    my(value=local_exponent(C,z,p,m,p,y));
    if(gcd(value,m)!=1,next);
    my(c=lift(-Mod(local_exponent(C,z,p,m,1+p,y),m)/anchor),u=y*z^c);
    ensure(local_exponent(C,z,p,m,p,u)==value && !local_exponent(C,z,p,m,1+p,u),"split-prime valuation line");
    return([f,c,value])
  );
  error("No split row found in this finite search for ",[p,k])
};

mirror_model(d,p,k)={
  my(m=p^k,h=eulerphi(m)/2,g=lift(znprimroot(m)),z=Mod('z,polcyclo(m,'z)));
  my(P=d^h*subst(minpoly(z^2+z^-2,x),x,2+x^2/d));
  ensure(polisirreducible(P) && poldegree(P)==2*h,"degree of real mirror");
  my(change=polredbest(P,1),Q=change[1],t=change[2]);
  ensure(subst(P,x,t)==0,"original generator in reduced model");
  my(s=cosine_poly(2+t^2/d,(m+1)/2),next=t*sine_ratio(s,g));
  my(inverse=modreverse(t),aut=lift(subst(lift(inverse),x,next)));
  ensure(subst(lift(t),x,Mod(aut,Q))==next,"cyclotomic orientation");
  [Q,t,s,aut,g]
};

\\ Globalize the single local unit in the real field using either p-adic root of d.
local_representative(model,d,p,k,row,branch)={
  my(M=p^(k+1),root=lift(sqrt(Mod(d,p))));
  for(i=1,k,root+=lift(Mod((d-root^2)/p^i,p)/Mod(2*root,p))*p^i);
  ensure((root^2-d)%M==0,"Hensel lift");
  root*=branch;
  my(z=(model[3]+model[2]/root)/2);
  subst(row[1],x,z)*z^row[2]
};

\\ The order of the chosen split prime in Cl(K)/m determines the missing local index.
\\ The S-unit exact sequence also predicts the abstract uncorrected group.
check_split_index(K,p,m,raw,fixed)={
  my(v=bnfisprincipal(K,idealprimedec(K,p)[1],0),r=1);
  for(i=1,#v,my(t=gcd(K.cyc[i],m));r=lcm(r,t/gcd(t,v[i])));
  my(hraw=prod(i=1,#raw,raw[i]),hfixed=prod(i=1,#fixed,fixed[i]));
  ensure(hraw*r==hfixed*m,"split-prime class order and correction index");
  my(S=if(#v,smith_type(matconcat([matdiagonal(K.cyc),v])),[]));
  ensure(raw==concat([m],truncated(S,m)),"S-unit prediction of the raw group");
  r
};

\\ The predicted group is computed from the real field before the quadratic check.
reflect_case(D,p,k,row,verbose=0)={
  my(d=core(D),m=p^k,model=mirror_model(d,p,k),F=bnfinit(model[1],1));
  ensure(F.sign[1]==eulerphi(m) && bnfcertify(F)==1,"certified totally real field");
  my(R=bnrinit(F,p^(k+1),1),n=#R.cyc,A=bnrgaloismatrix(R,model[4]));
  my(rel=matconcat([matdiagonal(R.cyc),m*matid(n),A-model[5]*matid(n)]));
  my(raw=if(n,smith_type(rel),[]),fixed=raw);
  if(kronecker(D,p)==1,
    my(v=bnrisprincipal(R,local_representative(model,d,p,k,row,1),0));
    my(w=bnrisprincipal(R,local_representative(model,d,p,k,row,-1),0));
    fixed=if(n,smith_type(matconcat([rel,v])),[]);
    ensure(fixed==if(n,smith_type(matconcat([rel,w])),[]),"both p-adic orientations")
  );
  my(K=bnfinit(quadpoly(D),1));
  ensure(isfundamental(D) && bnfcertify(K)==1 && truncated(K.cyc,m)==fixed,Str("quadratic check ",[D,p,k,raw,fixed,K.cyc]));
  if(kronecker(D,p)==1,check_split_index(K,p,m,raw,fixed));
  if(verbose,print("D,p,k,real degree,raw,corrected: ",[D,p,k,poldegree(F.pol),raw,fixed]));
  [raw,fixed]
};

ray_character_rank(F,model,modulus,p=5)={
  my(R=bnrinit(F,modulus,1),n=#R.cyc);
  if(!n,return(0));
  my(A=bnrgaloismatrix(R,model[4]));
  n-matrank(Mod(matconcat([matdiagonal(R.cyc),A-model[5]*matid(n)]),p))
};

\\ The tame first layer, including ramified p=3 mod 4 and more than one place above p.
sharp_prime(D,p,verbose=0,check_quadratic=1)={
  ensure(isfundamental(D) && isprime(p) && p>2 && D!=(-1)^((p-1)/2)*p,"first-layer inputs");
  my(model=mirror_model(core(D),p,1),F=bnfinit(model[1],1));
  ensure(bnfcertify(F)==1,"certified real tame mirror");
  my(pr=idealprimedec(F,p),delta=if(D%p || p%4==1,1,2),s=if(D%p,1,(p+1)/(2*delta)));
  my(J=idealhnf(F,1));
  foreach(pr,P,ensure(P.e==(p-1)/delta,"mirror inertia index");J=idealmul(F,J,P));
  my(a=ray_character_rank(F,model,1,p),low=ray_character_rank(F,model,idealpow(F,J,s),p));
  my(r=ray_character_rank(F,model,idealpow(F,J,s+1),p));
  if(check_quadratic,my(K=bnfinit(quadpoly(D),1));
    ensure(bnfcertify(K)==1 && #truncated(K.cyc,p)==r,"quadratic rank at the tame cutoff"));
  ensure(low==a && a<=r && r<=a+1,"one eligible residue line at the tame cutoff");
  if(verbose,print("Tame mirror [D,p,places,e,cutoff,ordinary,ray]: ",[D,p,#pr,pr[1].e,s+1,a,r]));
  [a,r]
};

\\ Certify p-saturation of supplied global units by independent pth-power residue tests.
\\ Full rank proves that their index in the full unit group is prime to p.
unit_independence(F,units,p)={
  my(r=#units,columns=matrix(r,0),witness=List());
  foreach(units,u,ensure(denominator(nfalgtobasis(F,u))==1 && abs(norm(u))==1,"integral global unit"));
  forprime(q=2,20000,
    if(q%p!=1 || F.disc%q==0,next);
    my(primes=idealprimedec(F,q));
    if(primes[1].f!=1,next);
    my(resgen=lift(znprimroot(q)^((q-1)/p)));
    for(i=1,#primes,
      my(R=nfmodprinit(F,primes[i]),z=nfmodpr(F,resgen,R));
      my(v=vector(r,j,my(t=nfmodpr(F,units[j],R)^((q-1)/p),e=0);while(e<p && z^e!=t,e++);ensure(e<p,"residue logarithm");e)~);
      my(candidate=matconcat([columns,v]));
      if(matrank(Mod(candidate,p))>matsize(columns)[2],
        columns=candidate; listput(witness,[q,i]);
        if(matsize(columns)[2]==r,return(Vec(witness)))
      )
    )
  );
  error("Could not certify the unit index by the selected primes")
};

\\ One totally ramified prime and the ambiguous class number formula prove that
\\ the level-25 mirror is 5-class-free when its real quartic base is 5-class-free.
unit_only_25(D,verbose=0)={
  my(d=core(D),M1=mirror_model(d,5,1),F1=bnfinit(M1[1],1));
  ensure(bnfcertify(F1)==1 && F1.no%5,"quartic base has no 5-classes");
  my(model=mirror_model(d,5,2),F=bnfinit(model[1],1),P=idealprimedec(F,5));
  ensure(F.sign==[20,0] && #P==1 && P[1].e==20 && P[1].f==1,"real degree twenty, total ramification at five");
  my(units=apply(u->nfbasistoalg(F,u),F.fu));
  ensure(#units==19,"full unit rank");
  my(witness=unit_independence(F,units,5));
  my(B=idealstar(F,125,2,25),n=#B.cyc,A=matrix(n,n),U=matrix(n,#units));
  for(j=1,n,A[,j]=ideallog(F,nfgaloisapply(F,model[4],B.gen[j]),B));
  for(j=1,#units,U[,j]=ideallog(F,units[j],B));
  my(rel=matconcat([matdiagonal(B.cyc),25*matid(n),A-model[5]*matid(n),U]));
  my(raw=smith_type(rel),fixed=raw);
  if(kronecker(D,5)==1,
    my(row=split_row(5,2),y=local_representative(model,d,5,2,row,1));
    fixed=smith_type(matconcat([rel,ideallog(F,y,B)]));
    my(yy=local_representative(model,d,5,2,row,-1));
    ensure(fixed==smith_type(matconcat([rel,ideallog(F,yy,B)])),"opposite local root")
  );
  my(K=bnfinit(quadpoly(D),1));
  ensure(bnfcertify(K)==1 && fixed==truncated(K.cyc,25),"independent level-25 quadratic group");
  if(kronecker(D,5)==1,check_split_index(K,5,25,raw,fixed));
  if(D%5,
    my(comp=smith_type(matconcat([matdiagonal(B.cyc),25*matid(n),A+model[5]*matid(n),U])));
    my(K2=bnfinit(quadpoly(5*D),1));
    ensure(isfundamental(5*D) && bnfcertify(K2)==1 && comp==truncated(K2.cyc,25),"companion scalar on the same real field");
    if(verbose,print("Companion [D,group] on the same degree-20 matrix: ",[5*D,comp]))
  );
  if(verbose,print("Unit-only level 25 [D,raw,corrected,independent unit rows,largest test prime]: ",[D,raw,fixed,#witness,witness[#witness][1]]));
  [raw,fixed]
};

\\ Count primitive reduced positive binary quadratic forms, including their boundary convention.
quadratic_orders(bound)={
  my(fund=vector(bound,j,isfundamental(-j)),h=vector(bound));
  for(a=1,sqrtint(bound\3),for(b=-a+1,a,
    for(c=a+(b<0),(bound+b^2)\(4*a),
      my(n=4*a*c-b^2);
      if(fund[n] && gcd(gcd(a,b),c)==1,h[n]++)
    )
  ));
  h
};

quintic_census(bound)={
  my(h=quadratic_orders(bound),cases=0,fields=0,ordinary=matrix(3,3),split=matrix(3,2),first=Map());
  for(n=3,bound,
    if(!h[n],next);fields++;
    if(h[n]%25 || h[n]%125==0,next);
    my(D=-n,test=sharp_prime(D,5,0,0),a=test[1],r=test[2]);
    my(K=bnfinit(quadpoly(D),1));
    ensure(bnfcertify(K)==1 && K.no==h[n] && #truncated(K.cyc,5)==r,"certified quadratic rank and order");
    ensure(truncated(K.cyc,25)==if(r==2,[5,5],[25]),"whole order-25 group");
    ordinary[a+1,r+1]++;split[2+kronecker(D,5),r]++;cases++;
    if(!mapisdefined(first,[a,r]),mapput(first,[a,r],D))
  );
  print("All fields / exact order-25 slice / ordinary-to-ray ranks / inert,ramified,split counts / first examples: ",[fields,cases,ordinary,split,Mat(first)]);
  [fields,cases,ordinary,split]
};

\\ Compare the infinite-tower criterion with actual certified sextic class groups.
ternary_towers(bound,sextic_bound)={
  my(h=quadratic_orders(bound),counts=matrix(2,3),first=Map(),deep=0,cubics=vector(3),extra=0);
  for(n=4,bound,
    if(!h[n],next);
    my(D=-n,disc=if(n%3,3*n,n/3),F=bnfinit(quadpoly(disc),1),pr=idealprimedec(F,3));
    ensure(isfundamental(disc) && bnfcertify(F)==1,"certified real quadratic mirror");
    my(basefree=!!(F.no%3),imagfree=!!(h[n]%3),allfree=if(#pr==1,basefree,imagfree));
    if(#pr==2 && basefree,
      my(eps=nfbasistoalg(F,F.fu[1]),v=vector(2,j,idealval(F,eps^2-1,pr[j])));
      ensure((v[1]==1)==(v[2]==1) && (v[1]==1)==imagfree,"unit modulo nine and imaginary class number")
    );
    if(allfree && !imagfree,
      my(K=bnfinit(quadpoly(D),1),size=3^valuation(h[n],3));
      ensure(bnfcertify(K)==1 && truncated(K.cyc,size)==[size],"cyclicity on the unit-only family")
    );
    my(rank=#truncated(F.cyc,3));
    if(#pr==2,
      rank=0;
      if(!imagfree,my(K=bnfinit(quadpoly(D),1));ensure(bnfcertify(K)==1,"quadratic Hasse count");rank=#truncated(K.cyc,3))
    );
    my(hc=(3^rank-1)/2,part=if(n%3,1,if(#pr==1,2,3)));
    cubics[part]+=hc;extra+=max(0,hc-1);
    if(n<=sextic_bound,
      my(F2=bnfinit(mirror_model(core(D),3,2)[1],1));
      ensure(bnfcertify(F2)==1 && (basefree && !!(F2.no%3))==allfree,"certified first two mirror class numbers");
      deep++
    );
    counts[#pr,1]++;counts[#pr,2]+=allfree;counts[#pr,3]+=imagfree;
    if(!mapisdefined(first,[#pr,basefree,allfree]),mapput(first,[#pr,basefree,allfree],D))
  );
  my(lower=vecsum(counts[,1])-vecsum(cubics));
  ensure(lower+extra==vecsum(counts[,2]),"three cubic counts and the tower-free total");
  print("3-towers [rows=one,two places; columns=total,tower-free,imaginary-free; sextics certified; first cases]: ",[counts,deep,Mat(first)]);
  print("Hasse cubic counts / lower bound / high-rank excess: ",[cubics,lower,extra]);
  [counts,deep]
};

run_reflection_checks(full)={
  my(r32=split_row(3,2),r51=split_row(5,1));
  foreach([[3,1],[3,2],[5,1],[5,2]],pk,print("Split Hilbert row [p,k,f,c,value]: ",concat(pk,split_row(pk[1],pk[2]))));
  foreach([-4,-20,-23,-39,-87,-419,-1423,-3299,-4027],D,reflect_case(D,3,2,r32,1));
  foreach([-3,-4,-15,-20,-47,-11199,-12451],D,reflect_case(D,5,1,r51,1));
  foreach([[-47,[0,1]],[-415,[0,1]],[-11199,[1,2]],[-12451,[1,2]]],v,
    ensure(sharp_prime(v[1],5,1)==v[2],"sharp cutoff example"));
  foreach([[3,[-20,-23,-39,-87]],[7,[-4,-35,-56,-71,-91]],[11,[-4,-55]]],block,
    foreach(block[2],D,sharp_prime(D,block[1],1)));
  foreach([-3,-4,-47,-79],D,unit_only_25(D,1));
  if(full,unit_only_25(-599,1));
  quintic_census(if(full,100000,20000));
  ternary_towers(if(full,10000,1000),if(full,500,100));
  print("All real ray checks passed.")
};

if(getenv("REAL_RAY_MODE")!="library",run_reflection_checks(getenv("REAL_RAY_MODE")=="full"));
