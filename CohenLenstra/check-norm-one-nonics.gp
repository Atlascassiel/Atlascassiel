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
  my(rows=List());
  for(j=-1,1,
    my(u=if(j==0,z,product_point(z,j*delta)));
    forstep(sign=-1,1,2,
      my(ab=trace_pair(sign*u),h=lift9(ab[1],ab[2]));
      if(nfdisc(h)!=D^3 || !nfisisom(known,h),error("a marked trace gave the wrong field"));
      listput(rows,ab)
    )
  );
  if(#Set(Vec(rows))!=6,error("duplicate trace pair"));
  my(q=0,field=nfinit(known));
  forprime(p=2,250,if(kronecker(D,p)==-1 && vecsort(Vec(apply(v->v.f,idealprimedec(field,p))))==[3,6],q=p;break));
  my(P=select(v->v.f==1,idealprimedec(C,q)));
  if(!q || #P!=1 || bnfisprincipal(C,P[1],0)[1]%3==0,error("local class did not match"));
  print("D=",D," cubic class group=",C.cyc," normal group=9T12, nonic discriminant=",field.disc);
  print("six trace pairs=",Vec(rows),"; first inert prime with type (3,6)=",q);
  my(A=-17+12*s,B=-17-12*s,A4=lift(A^4-4*A^2*B+2*B^2+4*A));
  my(ab4=[polcoef(A4,0,'z),polcoef(A4,1,'z)]);
  if(trace_pair(product_point(z,cube_point(z)))!=ab4 || !nfisisom(known,lift9(ab4[1],ab4[2])),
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

iferr(trivial_character();nontrivial_character();wild_three();small_prime_center(),E,print("FAILED: ",E);quit(1));
quit(0);
