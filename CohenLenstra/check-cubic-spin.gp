\\ Compute the auxiliary-prime test without using a class number in the
\\ factorial product. Check independent norm equations in each ideal order.

factorial_spin(D,ell,chi) = {
  my(d=-D,inv=lift(1/Mod(d,ell)),pos=0,F=vector(ell),z=Mod(1,ell));
  F[1]=z;
  for(j=1,ell-1,F[j+1]=j*F[j]);
  for(a=1,d,
    pos=(pos+inv)%ell;
    if(chi[a],z*=F[if(pos,pos,ell)]^(-chi[a]))
  );
  return(z^((ell-1)/3))
}

unit_spin(D,ell,ord,h) = {
  my(b=D%2,c=(b^2-D)/4,rep=qfbsolve(Qfb(1,b,c),ell^ord,1));
  if(!#rep || gcd(rep[1][1],rep[1][2])!=1,error("primitive generator"));
  my(roots=polrootsmod('x^2-b*'x+c,ell));
  my(units=select(u->u!=0,apply(x->rep[1][1]+rep[1][2]*x,roots)));
  if(#units!=1,error("finite unit place"));
  return(units[1]^(-2*(h/ord)*(ell-1)/3))
}

spin_sample(D,limit) = {
  if(D>=-4 || !isfundamental(D),error("invalid discriminant"));
  my(K=bnfinit(quadpoly(D),1),h=K.no,chi=vector(-D,a,kronecker(D,a)));
  if(!bnfcertify(K),error("class group certificate"));
  my(rank=sum(i=1,#K.cyc,K.cyc[i]%3==0),byord=Map(),principal=[0,0],all=[0,0],checks=0);
  forprime(ell=7,limit,
    if(ell%9!=1 || kronecker(D,ell)!=1,next);
    my(value=factorial_spin(D,ell,chi),v=bnfisprincipal(K,idealprimedec(K,ell)[1],0),n=1);
    for(i=1,#v,n=lcm(n,K.cyc[i]/gcd(v[i],K.cyc[i])));
    my(count=[0,0]);mapisdefined(byord,n,&count);
    if(count[1]<16,
      if(unit_spin(D,ell,n,h)!=value,error("factorial and norm disagree ",[D,ell,n]));
      checks++
    );
    my(new=[1,value!=1]);all+=new;mapput(byord,n,count+new);if(n==1,principal+=new);
    if(value!=1 && (rank>=2 || (rank>0 && n%3!=0)),error("rank restriction"))
  );
  my(target=if(rank==0,2/3,if(rank==1,4/9,0)));
  print("D=",D," h=",h," rank=",rank," eligible and noncube=",all," principal=",principal,
    " nonprincipal=",all-principal," limiting noncube fraction=",target," norm checks=",checks);
  return([all[1],checks])
}

spin_run() = {
  my(result=[0,0]);
  foreach([-7,-15,-20,-47,-71,-84,-87,-419,-4027],D,result+=spin_sample(D,12000));
  print("Factorial prime products and independent norm comparisons=",result);
  print("All cubic spin checks passed")
}

default(parisizemax,768000000);
spin_run();
quit
