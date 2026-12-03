\\ Run after gp -fq, or pass this file directly to gp -fq.
need(v,message)=if(!v,error(message));
sqclass(v)=core(numerator(v)*denominator(v));
branch(l,s)=(1-s*l)*(1+3*s*l);
pmul(v,w,k)=[v[1]*w[1]+k*v[2]*w[2],v[1]*w[2]+v[2]*w[1]];
tracefun(l,b)=l^3*b^2+(3*l^2-1)*b+3*l;

sieve_data(l)={
  my(chars=concat(apply(a->sqclass(branch(a,1)),l),apply(a->sqclass(branch(a,-1)),l)),S=6);
  for(i=1,2,S*=numerator(l[i])*denominator(l[i])*numerator(branch(l[i],1))*numerator(branch(l[i],-1)));
  [chars,abs(S)]
}
forbidden(p,dd)={
  my(chars=dd[1]);if(dd[2]%p==0,return(0));
  (kronecker(chars[1],p)==-1 || kronecker(chars[2],p)==-1) && (kronecker(chars[3],p)==-1 || kronecker(chars[4],p)==-1)
}
test_patterns(l)={
  my(dd=sieve_data(l),v=dd[1],basis=Set(vector(16,m,sqclass(prod(i=1,4,if(bittest(m-1,i-1),v[i],1))))),seen=vector(16),bad=0,eligible=0);
  forprime(p=5,100000,
    if(dd[2]%p==0,next);
    my(h=vector(4,i,kronecker(v[i],p)==-1));seen[1+sum(i=1,4,2^(i-1)*h[i])]++;
    eligible++;bad+=forbidden(p,dd)
  );
  print("slopes ",l," four squareclasses ",v," combined degree ",#basis," forbidden primes ",bad,"/",eligible);
  if(v[1]==1 && v[2]==1,need(bad==0,"square branch has no excluded primes"),need(#basis==16 && vecmin(seen)>0,"all sixteen characters occur"));
  dd
}

test_selberg(dd)={
  my(z=400,ds=List(),mu,gg,lam,G=0);
  for(d=1,z,if(!issquarefree(d),next);my(f=factor(d)[,1]);if(#select(p->!forbidden(p,dd),f),next);listput(ds,d);G+=1/d);
  ds=Vec(ds);mu=apply(moebius,ds);gg=apply(d->1/prod(i=1,matsize(factor(d))[1],factor(d)[i,1]+1),ds);
  lam=vector(#ds,i,mu[i]*prod(j=1,matsize(factor(ds[i]))[1],1+1/factor(ds[i])[j,1])*sum(j=1,#ds,if(ds[i]*ds[j]<=z && gcd(ds[i],ds[j])==1,1/ds[j],0))/G);
  need(lam[1]==1 && vecmax(apply(abs,lam))<=1,"normalized weights");
  my(Q=sum(i=1,#ds,sum(j=1,#ds,my(f=factor(lcm(ds[i],ds[j]))[,1]);lam[i]*lam[j]/prod(k=1,#f,f[k]+1))));
  need(Q==1/G,"exact finite sieve quadratic form");
  for(i=1,#ds,need(sum(j=1,#ds,if(ds[j]%ds[i]==0,lam[j]*gg[j],0))==mu[i]/(ds[i]*G),"Mobius diagonalization"));
  print("Selberg cutoff ",z,", indices ",#ds,", exact G*Q=",G*Q)
}

census(dd,bound)={
  my(rows=vector(3,i,[0,0,0]),first=vector(2,i,0));
  for(m=3,bound,
    if(quaddisc(-m)!=-m,next);
    my(K=bnfinit(quadpoly(-m),1));need(bnfcertify(K)==1,"quadratic class certificate");
    my(r=#select(a->a%3==0,K.cyc),t=3^r,n=(t-1)*(t-3)/48,rec=[1,t,n],f=factor(m)[,1]);rows[1]+=rec;
    for(i=1,2,if(!#select(p->forbidden(p,dd[i]),f),rows[i+1]+=rec,if(!first[i],first[i]=[-m,select(p->forbidden(p,dd[i]),f)[1]])))
  );
  print("class census through ",bound," [fields,sum 3^r,sum planes] all, first restriction, second restriction ",rows," first exclusions ",first);
  rows
}

worked_example(B,b,j)={
  my(M=Mod(0,1),base=[2,5,7,17,31,300319],ps=[11,19,23,47],vs=[2,2,1,1],units=[1,-1,1,-1]);
  for(i=1,#base,M=chinese(M,Mod(0,base[i]^12)));
  M=chinese(M,Mod(if(j==1,189,63),243));
  my(aux=[13,37,43],za=if(j==1,[7,21,32],[1,2,3]));
  for(i=1,3,M=chinese(M,Mod(za[i],aux[i])));
  for(i=1,#ps,
    my(p=ps[i],v=vs[i],tangent=Mod(-12*j*196000/25947,p),res=if(units[i]==1,1,lift(znprimroot(p))),a=lift(res/tangent));
    M=chinese(M,Mod(p^v*a,p^(v+1)))
  );
  my(zz=lift(M)/(1+M.mod^2),Bz=subst(B,x,zz),bz=apply(a->subst(a,x,zz),b),f=-3*(Bz^2-4));
  need(Bz>2 && zz>0 && zz<1,"real specialization interval");
  for(i=1,#ps,my(p=ps[i],v=valuation(f,p));need(v==vs[i] && kronecker(lift(Mod(f/p^v,p)),p)==units[i],"prescribed imaginary squareclass at the common parameter"));
  for(i=1,#base,my(p=base[i]);for(k=1,2,my(w=[2,5][k]);
    need(valuation(Bz-2,p)>6*valuation(w,p) && valuation(bz[k]-(w^3-1),p)>3*valuation(w,p),"cube valuations near the simultaneous rational branch")
  ));
  need(apply(a->lift(Mod(a,9)),concat([Bz],bz))==[0,0,0],"global parameter passes the inert test");
  for(i=1,3,need(lift(Mod(zz,aux[i]))==za[i],"global parameter keeps the three character signatures"));
  print("one simultaneous parameter for j=",j,", decimal height digits ",#Str(max(abs(numerator(zz)),denominator(zz))),", split 11, inert 19, ramified 23 and 47")
}

curve(j)={
  my(l=[3/7,6/31],b0=[7,124],h=apply(a->3*a^2-1,l),x0=[32/49,875/961],k=(l[2]/l[1])^3);
  my(v=[(1+k*x^2)/(1-k*x^2),2*x/(1-k*x^2)],w=[x0[2],x0[1]]);
  for(i=1,j,w=pmul(w,v,k));my(b=[(w[2]-h[1])/(2*l[1]^3),(w[1]-h[2])/(2*l[2]^3)]);
  my(B=tracefun(l[1],b[1]),F=numerator(B)^2-4*denominator(B)^2);
  need(B==tracefun(l[2],b[2]) && subst(B,x,0)==2 && subst(deriv(B),x,0)==j*196000/25947,"common trace and simple rational branch");
  need(poldegree(F)==8*j-1 && subst(F,x,0)==0 && poldegree(gcd(F,deriv(F)))==0,"all branch points simple");
  for(i=1,2,need(1+b[i]*B+b[i]^2==(1+l[i]*b[i])^3,"both norm identities"));
  my(z3=if(j==1,189,63),v3=vector(3,i,subst(concat([B],b)[i],x,z3)));
  need(apply(a->lift(Mod(a,9)),v3)==[0,0,0],"inert local cube at three");
  my(ps=[13,37,43],zs=if(j==1,[7,21,32],[1,2,3]),us=[9,33,39],omegas=[3,26,36],mat=matrix(3,3));
  for(i=1,3,my(p=ps[i],z=zs[i],bs=apply(v->Mod(subst(v,x,z),p),b),bp=Mod(subst(B,x,z),p),u=Mod(us[i],p),w=Mod(omegas[i],p));
    need(u^2-bp*u+1==0 && 2*u!=bp && w!=1 && w^3==1,"split unit root and cubic character");
    for(v=1,2,need(1+l[v]*bs[v]!=0,"local shift units"));
    my(uv=[u,u+bs[1],u+bs[2]]);
    for(v=1,3,my(cu=uv[v]^((p-1)/3));need(cu!=0,"character unit");mat[i,v]=if(cu==1,0,if(cu==w,1,2)))
  );
  need(mat==[2,1,2;2,1,0;0,2,1] && matdet(mat)%3,"independent signatures");
  my(exception=[2,3,5,7,13,17,31,37,43,300319],tested=0);
  forprime(p=5,250,if(setsearch(exception,p),next);
    my(tangent=Mod(-12*j*196000/25947,p),nonres=lift(znprimroot(p)),seen=Set([]));
    for(v=1,2,for(s=0,1,my(a=lift(nonres^s/tangent),z=a*p^v,Bp=subst(B,x,z),val=-3*(Bp^2-4));
      seen=setunion(seen,[[valuation(val,p)%2,kronecker(lift(Mod(val/p^valuation(val,p),p)),p)]])
    ));
    need(#seen==4,"all four local quadratic squareclasses");tested++
  );
  print("conic j=",j,", affine branch degree ",poldegree(F),", four local squareclasses at ",tested," primes, characters ",mat);
  worked_example(B,b,j)
}
run_checks()={
  my(d1=test_patterns([3/313,18/193]),d2=test_patterns([2,6]),d3=test_patterns([3/7,6/31]));
  need(d1[1]==[24955,1729,1501,29329] && d2[1]==[-7,-95,-15,-119] && d3[1]==[1,1,-5,481],"branch squareclasses");
  test_selberg(d1);test_selberg(d2);curve(1);curve(3);
  my(tab=census([d1,d2],100000));need(tab==[[30392,54676,214],[10733,19481,72],[9762,17680,77]],"independent all-field and prime-restriction censuses");
  print("All ramification and local specialization checks passed.")
}
run_checks();
