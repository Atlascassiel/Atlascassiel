\\ PARI/GP with galdata. Work in the rational coordinate on the torus.
base(a,b) = b*x^3+(a-3)*x^2+3*b*x+3*(a+1);
lift9(a,b) = {
  my(u=x*(x^2-9),v=3*(x^2-1));
  b*u^3+(a-3)*u^2*v+3*b*u*v^2+3*(a+1)*v^3
}
cube_point(t) = t*(t^2-9)/(3*(t^2-1));
product_point(t,u) = (t*u-3)/(t+u);

torus_norm(t) = {
  my(s=Mod('z,'z^2+3),h=charpoly(t,'y));
  subst(h,'y,-s)/subst(h,'y,s)
}

trace_pair(t) = {
  my(h=minpoly(t,'y));
  h=h/pollead(h);
  if(poldegree(h)!=3 || polcoef(h,1)!=3 || torus_norm(t)!=1,
    error("not a cubic generator of torus norm one"));
  my(b=12/(polcoef(h,0)-3*polcoef(h,2)));
  [3+b*polcoef(h,2),b]
}

plane_direction(xcoord,f) = {
  my(t=lift(xcoord-1),coeffs=vector(3,j,polcoef(t,j-1)),den=lcm(apply(denominator,coeffs)));
  coeffs=coeffs*den; coeffs=coeffs/gcd(coeffs);
  for(i=1,3,if(coeffs[i],if(coeffs[i]<0,coeffs=-coeffs);break));
  my(dir=Mod(sum(j=1,3,coeffs[j]*x^(j-1)),f),h=charpoly(dir,'y));
  my(trace=-polcoef(h,2),e2=polcoef(h,1));
  if(!trace || !e2 || 1-2*trace*dir/e2!=xcoord,error("plane direction did not recover its coordinate"));
  coeffs
}

cube_equivalence(K,x1,x2,T) = {
  if(x1==x2,return([1,1]));
  my(h=(x2-x1)*T*(T^2-9)+3*(x1*x2+3)*(T^2-1));
  my(roots=nfroots(K,h));
  [#roots>0,sum(i=1,#roots,torus_norm(Mod(lift(roots[i]),K.pol))==1)>0]
}

trivial_character() = {
  my(f=x^3+2*x+1,t=Mod(x,f),s=Mod('z,'z^2+3));
  if(torus_norm(t)!=(-1+s)/2,error("unexpected norm of the cube root"));
  my(ab=trace_pair(cube_point(t)),K=bnfinit(f,1));
  if(K.disc!=-59 || !bnfcertify(K) || #K.cyc || ab!=[543,324],error("trivial character mismatch"));
  my(H=factor(lift9(ab[1],ab[2])));
  if(matsize(H)[1]!=3,error("expected three cubic factors"));
  for(j=1,3,if(H[j,2]!=1 || !nfisisom(H[j,1],f),error("a factor was not the original cubic")));
  print("D=-59: trace pair ",ab," gives three cubics isomorphic to ",f);
  print("factors=",Vec(H[,1]))
}

nontrivial_character() = {
  my(f=x^3-x^2+19*x+66,t=Mod(x,f),s=Mod('z,'z^2+3),D=-18555);
  my(C=bnfinit(subst(f,x,y),1),original=lift9(-17,12));
  if(!bnfcertify(C) || C.disc!=D || C.cyc!=[6],error("wrong base cubic"));
  my(ray=bnrinit(C,1),sub=subgrouplist(ray,[3]));
  if(#sub!=1,error("wrong number of cyclic cubic class fields"));
  my(known=bnrclassfield(ray,sub[1],2),G=polgalois(original));
  if(!nfisisom(known,original) || G[1]!=54 || G[3]!=12,error("class field mismatch"));
  my(z=(2-t)/3,correction=(-5-2*t)/3,delta=cube_point(correction));
  if(torus_norm(correction)!=(-1+s)/2 || torus_norm(delta)!=1 ||
     trace_pair(z)!=[-17,12],error("incorrect norm correction"));
  my(rows=List(),coords=List(),signs=List(),dirs=List());
  for(j=-1,1,
    my(u=if(j==0,z,product_point(z,j*delta)));
    forstep(sign=-1,1,2,
      my(ab=trace_pair(sign*u),h=lift9(ab[1],ab[2]));
      if(nfdisc(h)!=D^3 || !nfisisom(known,h),error("a marked trace gave the wrong field"));
      listput(rows,ab);listput(coords,sign*u);listput(signs,sign);listput(dirs,plane_direction(sign*u,f))
    )
  );
  if(#Set(Vec(rows))!=6,error("duplicate trace pair"));
  my(q=0,field=nfinit(known));
  forprime(p=2,250,if(kronecker(D,p)==-1 && vecsort(Vec(apply(v->v.f,idealprimedec(field,p))))==[3,6],q=p;break));
  my(P=select(v->v.f==1,idealprimedec(C,q)));
  if(!q || #P!=1 || bnfisprincipal(C,P[1],0)[1]%3==0,error("local class did not match"));
  print("D=",D," cubic class group=",C.cyc," normal group=9T12, nonic discriminant=",field.disc);
  print("six trace pairs=",Vec(rows),"; first inert prime with type (3,6)=",q);
  my(basefield=nfinit(f),T=varhigher("torusroot",x));
  for(i=1,6,for(j=1,6,
    if(cube_equivalence(basefield,coords[i],coords[j],T)!=[signs[i]==signs[j],i==j],
      error("ordinary or normalized cube relation failed"))
  ));
  print("primitive directions in basis (1,t,t^2)=",Vec(dirs),"; verified all 36 pairs of orbit tests");
  my(A=-17+12*s,B=-17-12*s,A4=lift(A^4-4*A^2*B+2*B^2+4*A));
  my(ab4=[polcoef(A4,0,'z),polcoef(A4,1,'z)]);
  my(z4=product_point(z,cube_point(z)));
  if(trace_pair(z4)!=ab4 || cube_equivalence(basefield,z,z4,T)!=[1,1] || !nfisisom(known,lift9(ab4[1],ab4[2])),
    error("fourth-power change did not preserve the character"));
  print("another trace pair in the same normalized class=",ab4)
}

degrees_in_algebra(f,q) = {
  my(facs=factor(f),out=List());
  for(i=1,matsize(facs)[1],
    if(facs[i,2]!=1,error("expected a separable polynomial"));
    if(poldegree(facs[i,1])==1,listput(out,[1,1]),
      my(K=nfinit(facs[i,1]));
      foreach(idealprimedec(K,q),P,listput(out,[P.e,P.f]))
    )
  );
  vecsort(Vec(out))
}

wild_three() = {
  my(count=0);
  for(j=-4,4,
    for(k=1,2,
      my(t=k*3^j,h=x*(x^2-9)-t*3*(x^2-1));
      my(expected=if(j==0||j==1,[[3,1]],if(j==-1||j==2,[[1,3]],[[1,1],[1,1],[1,1]])));
      if(degrees_in_algebra(h,3)!=expected,error("wild criterion failed at ",t));
      count++
    )
  );
  print("prime 3: ",count," rational coordinates checked, valuations -4 through 4")
}

prime_two() = {
  my(count=0);
  for(j=-4,4,forstep(k=1,5,2,
    my(t=k*2^j,h=x*(x^2-9)-t*3*(x^2-1));
    if(degrees_in_algebra(h,2)!=if(j==0,[[1,3]],[[1,1],[1,1],[1,1]]),
      error("2-adic criterion failed at ",t));
    count++
  ));
  print("prime 2: ",count," rational coordinates checked, valuations -4 through 4")
}

small_prime_center() = {
  my(s=Mod('z,'z^2+3),u=(-13+3*s)/14,A=lift(u^(-2)-7*u/64));
  my(a=polcoef(A,0,'z),b=polcoef(A,1,'z),h=lift9(a,b),fac=factor(h)[,1]);
  if([a,b]!=[5181/6272,2349/6272] || Vec(apply(poldegree,fac))!=[3,6],
    error("incorrect two-prime center"));
  forprime(q=2,3,if(degrees_in_algebra(h,q)!=[[1,3],[1,6]],error("bad local center at ",q)));
  print("trace center ",[a,b],": global factor discriminants ",Vec(apply(nfdisc,fac)),
    "; at 2 and 3 both (e,f) lists are [[1,3],[1,6]]");
  my(D=-4027,fs=nflist("S3",abs(D),1),count=0);
  if(#fs!=4,error("incomplete cubic fiber"));
  for(i=1,4,
    my(C=bnfinit(subst(fs[i],x,y),1));
    if(!bnfcertify(C) || C.disc!=D,error("incorrect cubic at -4027"));
    my(ray=bnrinit(C,1),subs=subgrouplist(ray,[3]));
    if(#subs!=1,error("incorrect number of cyclic class fields"));
    my(L=nfinit(bnrclassfield(ray,subs[1],2)));
    if(L.disc!=D^3,error("incorrect nonic discriminant"));
    forprime(q=2,3,my(P=select(v->v.f==1,idealprimedec(C,q)));
      if(kronecker(D,q)!=-1 || #P!=1,error("wrong cubic splitting"));
      my(logs=bnfisprincipal(C,P[1],0));
      if(!sum(j=1,#C.cyc,C.cyc[j]%3==0 && logs[j]%3!=0) ||
        vecsort(Vec(apply(v->[v.e,v.f],idealprimedec(L,q))))!=[[1,3],[1,6]],
        error("noncube or nonic splitting failed at ",q));
      count++
    )
  );
  print("D=-4027: ",count," certified noncube classes and nonic splittings in four cubics at 2 and 3")
}

strip_primes(n,m) = {
  foreach(factor(abs(m))[,1],q,n/=q^valuation(n,q));
  n
}

index_data(K,h) = {
  my(cp=charpoly(h,'y),S=-polcoef(cp,2),e2=polcoef(cp,1));
  my(I=abs(norm(S^2-e2-S*h)),disc=poldisc(cp));
  if(poldisc(charpoly(h^3,'y))!=disc*I^2,error("order index disagrees with discriminants"));
  my(cols=vector(3,j,nfalgtobasis(K,h*nfbasistoalg(K,vector(3,k,k==j)~))));
  my(smith=matsnf(Mat(cols)),B=smith[3]^2*smith[2]);
  [I,B,strip_primes(I/B^2,3*K.disc),disc,S,e2]
}

trace_obstructions(E,a,b) = {
  my(z=Mod(variable(E.pol),E.pol),A=(a+b)+2*b*z,Ac=(a-b)-2*b*z);
  my(h=lcm(denominator(a+b),denominator(2*b)),bad=List());
  foreach(factor(h)[,1],q,
    foreach(idealprimedec(E,q),P,
      my(m=max(0,-idealval(E,A,P)),n=max(0,-idealval(E,Ac,P)));
      if(max(2*m,n)%3,listput(bad,q);break)
    )
  );
  Vec(bad)
}

check_index_forms() = {
  my(f=x^3-x^2+19*x+66,t=Mod(x,f),K=nfinit(f),D=K.disc,E=nfinit('z^2+'z+1));
  my(minimal=[[9,1,1],[45,1,1],[5,-1,0],[1,1,0],[659,-161,31],[49,21,-13]],roots=List());
  foreach(minimal,d,
    my(h=d[1]+d[2]*t+d[3]*t^2,row=index_data(K,h),r=0);
    if(!ispower(row[3],3,&r),error("a known unramified character failed the corrected cube test"));
    listput(roots,r)
  );
  print("corrected index cube roots away from 3D at six minimum directions=",Vec(roots));
  my(checked=0,ramified=0);
  for(a=0,2,for(b=-2,2,for(c=-2,2,
    if((!b && !c) || (!a && (b<0 || (!b && c<0))) || gcd([a,b,c])!=1,next);
    my(h=a+b*t+c*t^2,row=index_data(K,h),I=row[1],delta=row[4],S=row[5],e2=row[6]);
    if(!S || !e2,next);
    my(coord=1-2*S*h/e2,ab=trace_pair(coord),fac=factor(lift9(ab[1],ab[2])));
    my(rel=abs(prod(j=1,matsize(fac)[1],nfdisc(fac[j,1]))/D^3),facI=factor(I),pred=1);
    if(denominator(rel)!=1,error("incorrect discriminant tower"));
    my(bad=trace_obstructions(E,ab[1],ab[2]));
    if(setminus(bad,[3])!=setminus(Vec(factor(rel)[,1]),[3]) || (setsearch(bad,3) && rel%3),
      error("Eisenstein denominator test disagrees with the actual ramified primes"));
    for(j=1,matsize(facI)[1],my(q=facI[j,1],e=facI[j,2]);
      if((3*delta)%q!=0 && e%3,pred*=q^4);
      if((3*D)%q!=0 && e==1 && valuation(rel,q)!=4,error("exponent-one index prime disagrees"))
    );
    if(strip_primes(rel,3*delta)!=pred,error("prime-to-order-discriminant prediction failed for ",[a,b,c]));
    if(rel==1 && !ispower(row[3],3),error("globally unramified class failed the corrected cube test"));
    if(pred!=1,ramified++);
    checked++
  )));
  print("order indices and relative degree-nine discriminants agree on ",checked,
        " primitive directions; ",ramified," have ramification outside 3 disc(h)");
  print("trace denominator ideal agrees with all tame ramification on ",checked," directions");
  my(h=9-8*t-2*t^2,row=index_data(K,h),coord=1-2*row[5]*h/row[6],ab=trace_pair(coord));
  my(P=lift9(ab[1],ab[2]));
  if(!polisirreducible(P) || row[3]!=31^3 || nfdisc(P)/D^3!=3^10,
    error("the ramified negative control failed"));
  print("negative control [9,-8,-2]: corrected cube 31^3 and relative discriminant norm 3^10")
}

two_parameter_field() = {
  my(h=8000,m=48273,n=9153,b=n/(2*h),a=m/h-b,E=nfinit('z^2+'z+1));
  my(g=base(a,b),P=lift9(a,b),D=nfdisc(g));
  if(gcd([h,m,n])!=1 || D!=-62920144938667 || !isfundamental(D) ||
     trace_obstructions(E,a,b)!=[] || nfdisc(P)!=D^3,error("trace family or discriminant failed"));
  my(K=nfinit(polredbest(P)),G=polgalois(K.pol));
  if(G[1]!=54 || G[3]!=12,error("trace did not give 9T12"));
  forprime(q=2,3,if(vecsort(Vec(apply(v->[v.e,v.f],idealprimedec(K,q))))!=[[1,3],[1,6]],
    error("wrong two-prime splitting in the trace family")));
  print("trace family [h,m,n]=[8000,48273,9153], D=",D,", degree-nine discr=",D^3,", group=9T12, (3,6) at 2 and 3")
}

trace_pair_density() = {
  my(cases=0,good=0,results=List());
  forprime(q=5,61,my(n=0);
    for(b=1,q-1,for(a=0,q-1,
      my(fac=factormod(lift9(a,b),q));
      if(matsize(fac)[1]==2 && fac[1,2]==1 && fac[2,2]==1 &&
         vecsort(Vec(apply(poldegree,fac[,1])))==[3,6],n++)
    ));
    if(n!=(q^2-q+kronecker(-3,q)-1)/3,error("wrong two-parameter density at ",q));
    listput(results,[q,n]);cases+=q^2;good+=n
  );
  print("finite-plane splitting counts=",Vec(results),": ",good," good trace pairs among ",cases)
}

iferr(trivial_character();nontrivial_character();wild_three();prime_two();small_prime_center();check_index_forms();two_parameter_field();trace_pair_density(),E,print("FAILED: ",E);quit(1));
quit(0);
