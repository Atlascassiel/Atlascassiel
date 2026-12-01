\\ Check two distinct cubic fields with first inert prime 2 over the same discriminant.
\\ Run from CohenLenstra: gp -q check-first-prime-two-pairs.gp

fp2_data(s,v,{n=1},{m=3}) = {
  my(y=n*v,z=m*v,A=s*y,B=s*z,U=s^3+y^3-z^3,V=s^3-y^3+z^3);
  my(d=s^6-2*(n^3+m^3)*s^3*v^3+(n^3-m^3)^2*v^6);
  if(U^2-4*A^3!=d || V^2-4*B^3!=d,error("common quadratic discriminant"));
  my(fs=[x^3-3*A*x-U,x^3-3*B*x-V]);
  if(subst(fs[1],x,s+y)!=z^3 || subst(fs[2],x,s+z)!=y^3,error("index identities"));
  return([d,fs])
};

fp2_check(s,v,{full=0},{n=1},{m=3}) = {
  my(data=fp2_data(s,v,n,m),d=data[1],fs=data[2],D=-3*d);
  if(d<=0 || !issquarefree(d) || !isfundamental(D) || D%8!=1 || valuation(D,3)!=1,error("fundamental D"));
  for(i=1,2,my(K=nfinit(fs[i]),two=idealprimedec(K,2),five=idealprimedec(K,5));
    if(poldisc(fs[i])!=9*D || K.disc!=D || K.index!=3,error("common maximal discriminant"));
    if(#two!=1 || two[1].e!=1 || two[1].f!=3,error("inertia at 2"));
    if(i==1 && (#five!=1 || five[1].f!=3),error("first cubic at 5"));
    if(i==2 && (#five!=3 || sum(k=1,#five,five[k].f)!=3),error("second cubic at 5"))
  );
  if(!full,return(D));
  my(G=quadclassunit(D),C=qfbprimeform(D,2),h=qfbclassno(D),unit=qfbpow(C,0));
  if(G.no!=h || sum(i=1,#G.cyc,G.cyc[i]%3==0)<2,error("class group"));
  my(B=bnfinit(x^2-x+(1-D)/4,1));
  if(bnfcertify(B)!=1 || B.cyc!=G.cyc,error("unconditional group certificate"));
  return([D,Vec(G.cyc),valuation(h,3),qfbpow(C,h/3)==unit,fs])
};

fp2_run() = {
  my(total=0,uniq=Map());
  forstep(v=3,81,6,if(v%5==0,next);
    forstep(s=v,12*v\5,2,if(s%3==0 || (s+v)%5 || gcd(s,v)>1,next);
      my(d=fp2_data(s,v)[1]);if(!issquarefree(d),next);
      my(D=fp2_check(s,v));total++;mapput(uniq,D,1)
    )
  );print("squarefree parameters and distinct discriminants ",[total,#uniq]);
  foreach([[7,3],[11,9],[37,33]],u,print("explicit ",u," -> ",fp2_check(u[1],u[2],1)));
  my(D=-275511,fs=nflist("S3",-D,1),labels=List());
  if(#fs!=4,error("example must have four Hasse cubics"));
  foreach(fs,f,my(K=nfinit(f));if(K.disc!=D,error("cubic discriminant"));
    forprime(q=2,7,if(idealprimedec(K,q)[1].f==3,listput(labels,q);break))
  );
  if(vecsort(Vec(labels))!=[2,2,2,5],error("first-prime pattern"));
  print("four cubic first primes for D=-275511 ",vecsort(Vec(labels)));
  foreach([13,37,61,85,133,157,91837],d,
    if(!isfundamental(d) || d%3!=1,error("short-sum test parameters"));
    my(S=sum(n=1,d\3,kronecker(d,n)));
    if(2*S!=qfbclassno(-3*d),error("short character sum"));
    if(d==91837,if(S!=234 || S%27!=18,error("elementary test"));print("d=91837 short sum ",S," residue 18 modulo 27"))
  );
  foreach([101,103,107,109,111],n,my(m=3*n+10,found=0,v=3);
    forstep(s=n*v,12*n*v\5,2,if(s%3==0 || (s+n*v)%5,next);
      my(d=fp2_data(s,v,n,m)[1]);if(d<=0 || !issquarefree(d),next);
      fp2_check(s,v,0,n,m);found=1;break);
    if(!found,error("missing varying-slope example",n))
  );print("five varying slopes independently checked");
};
iferr(fp2_run(),e,print("FAIL ",e);quit(1));
quit(0);
