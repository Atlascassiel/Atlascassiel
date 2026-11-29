\\ Full multiplication-by-3 descent for E_d: y^2=x^3+16*d^3 at squarefree 3-adic units.
\\ The two independent tangent functions use Q(sqrt(d)) and Q(sqrt(-3*d)).

virtual_units(B) = {
  my(gens=List(), classes=[Mod(1,B.pol)]);
  for(i=1,#B.cyc,
    if(B.cyc[i]%3==0,
      my(a=bnfisprincipal(B,idealpow(B,B.gen[i],B.cyc[i]),3));
      if(a[1]!=0*a[1],error("nonprincipal class-group relation"));
      listput(gens,nfbasistoalg(B,a[2]))
    )
  );
  foreach(B.fu,u,listput(gens,u));
  foreach(Vec(gens),g,classes=concat(concat(classes,g*classes),g^2*classes));
  return(classes)
}

local_cubes(B,primes,a) = {
  for(i=1,#primes,if(!nfislocalpower(B,primes[i],a,3),return(0)));
  return(1)
}

in_local_image(A,B,pa,pb,u,L) = {
  foreach(L,v,
    if(local_cubes(A,pa,u[1]/v[1]) && local_cubes(B,pb,u[2]/v[2]),return(1))
  );
  return(0)
}

local_kummer_image(d,A,B,pa,pb) = {
  my(L=[[Mod(1,A.pol),Mod(1,B.pol)]],maxSize=if(d%3==1,9,3));
  my(s=Mod(x,A.pol),t=Mod(x,B.pol));
  for(k=1,81,
    my(rhs=k^3+16*d^3);
    if(!issquare(rhs+O(3^40)),next);
    my(y=lift(sqrt(rhs+O(3^40))));
    my(u=[y-4*d*s,y+2*(k+2*d)*t]);
    \\ The true square root agrees to at least 30 digits in these tests.
    \\ A relative error of valuation >2*v(3) preserves the local cube class.
    my(n=valuation(y^2-rhs,3)-valuation(2*y,3));
    if(n<30 || u[1]==0 || u[2]==0,next);
    if(vecmax(vector(#pa,i,idealval(A,u[1],pa[i])/pa[i].e))>=n-2,next);
    if(vecmax(vector(#pb,i,idealval(B,u[2],pb[i])/pb[i].e))>=n-2,next);
    if(in_local_image(A,B,pa,pb,u,L),next);
    my(old=L);
    L=concat(concat(old,vector(#old,i,[old[i][1]*u[1],old[i][2]*u[2]])),
      vector(#old,i,[old[i][1]*u[1]^2,old[i][2]*u[2]^2]));
    if(#L==maxSize,return(L))
  );
  error("failed to span the local Kummer image at d=",d)
}

twist_descent(d,verbose=1) = {
  if(d==1 || !issquarefree(abs(d)) || d%3==0,error("invalid twist parameter"));
  my(A=bnfinit(x^2-d,1),B=bnfinit(x^2+3*d,1));
  if(!bnfcertify(A) || !bnfcertify(B),error("uncertified class group"));
  my(pa=idealprimedec(A,3),pb=idealprimedec(B,3));
  my(U=virtual_units(A),V=virtual_units(B),L=local_kummer_image(d,A,B,pa,pb));
  my(count=0);
  foreach(U,u,foreach(V,v,if(in_local_image(A,B,pa,pb,[u,v],L),count++)));
  my(a=prod(i=1,#A.cyc,gcd(3,A.cyc[i])),b=prod(i=1,#B.cyc,gcd(3,B.cyc[i])));
  my(T=if(d<0,a,b),W=if(d<0,b,a),expected=if(abs(d)%3==1,T^2,3*W^2));
  if(count!=expected,error("full descent disagrees at d=",d," counts=",[count,expected]));
  my(E=ellinit([0,16*d^3]),local3=elllocalred(E,3),w=ellrootno(E));
  if(local3[2]!=2 || local3[4]!=1 || w!=if(abs(d)%3==1,1,-1),error("local reduction or sign"));
  if(verbose,print("d=",d," torsion [imag,real]=",[T,W]," local image=",#L,
    " global virtual pairs=",#U*#V," full Selmer size=",count," root=",w));
  return(count)
}

run_twist_checks(bound) = {
  my(n=0,E=ellinit([0,16],19),k3=1,k9=1);
  for(d=-bound,bound,
    if(d==0 || d==1 || d%3==0 || !issquarefree(abs(d)),next);
    twist_descent(d,0);n++
  );
  print("complete direct descent range |d|<=",bound," twists=",n);
  foreach([-31,-61,-4027,-3321607],d,
    twist_descent(d);
    if(abs(d)>61,next);
    my(R=ellrank(ellinit([0,16*d^3])));
    if(R[1]!=R[2] || R[1]!=if(d==-31,2,0),error("independent rational-rank check"));
    print("d=",d," rational rank=",R[1]," independent points=",R[4])
  );
  for(x0=0,18,for(y0=0,18,
    my(Q=[Mod(x0,19),Mod(y0,19)]);
    if(!ellisoncurve(E,Q),next);
    k3+=(ellmul(E,Q,3)==[0]);k9+=(ellmul(E,Q,9)==[0])
  ));
  if(k3!=9 || k9!=27 || ellcard(E)!=27,error("Frobenius obstruction at 19"));
  print("at 19: points killed by 3 and 9=",[k3,k9]," group=",ellgroup(E));
  print("all full descent checks passed")
}

default(parisizemax,512000000);
run_twist_checks(500);
quit
