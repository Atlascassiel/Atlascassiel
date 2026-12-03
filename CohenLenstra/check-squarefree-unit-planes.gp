\\ Run gp -fq check-squarefree-unit-planes.gp.
need(v,msg)=if(!v,error(msg));
traceB(k,q,t)=k*(t^2+t+1)/q-q*(t-1)/k;
delta(k,q)=q^4-6*k^2*q^2-3*k^4;
lin(k,q,t)=2*k^2*t+k^2-q^2;

root_count(k,p)={
  if(p==7,return(2));
  if(p==2 || p==3 || p==5 || (k==3 && p==31),return(0));
  if(k==1,2+kronecker(15,p)+kronecker(2,p),3+kronecker(-5,p))
}

fixed_family(k,N,L)={
  my(t0=if(k==1,67,163),M=if(k==1,630,58590),T=t0+M*x);
  my(B=traceB(k,7,T),F=B^2-4,good=0,scale=10^25,low=scale,high=scale);
  need(denominator(B)==1 && gcd(F,deriv(F))==1,"separable integral polynomial");
  need(issquarefree(subst(F,x,0)),"initial squarefree value");
  forprime(p=2,101,
    my(modulus=p^2,r=0);for(n=0,modulus-1,if(subst(F,x,Mod(n,modulus))==0,r++));
    need(r==root_count(k,p),"direct local root count")
  );
  forprime(p=2,L,
    my(den=p^2,num=den-root_count(k,p));
    low=(low*num)\den;high=(high*num+den-1)\den
  );
  low=(low*(L-4))\L;
  for(n=0,N-1,
    my(v=subst(B,x,n),d=v^2-4);
    need(gcd(v-2,v+2)==1,"coprime neighboring factors");
    if(issquarefree(v-2) && issquarefree(v+2),
      good++;
      if(n<40,
        need(isfundamental(d) && isfundamental(-3*d),"both fundamental discriminants");
        my(u=quadunit(d));need(norm(u)==1 && abs(trace(u))==v,"minimal fundamental unit")
      )
    )
  );
  print("Fixed [k,N,squarefree,computed local factors through,lower and upper density bounds]: ",
        [k,N,good,L,low*1./scale,high*1./scale]);
  my(endpoints=if(k==1,[91464889,91468549],[89214280,89217850]));
  need(low*10^8>=scale*endpoints[1] && high*10^8<=scale*endpoints[2],"rigorous outward density bounds");
  good
}

variable_family(k,Y,primes) = {
  my(fixed=Mod(if(k==1,67,163),if(k==1,90,8370)),by_B=Map(),total=0,good=0);
  my(blocked=0,failed=0,upper=7*Y\5);
  foreach(primes,q,
    need(isprime(q) && (q-7)%15==0 && (k==1 || (q-7)%31==0),"prime progression");
    my(D=delta(k,q),root=znprimroot(q)^((q-1)/3));
    my(lo=(sqrtint(4*k^3*q*Y+D)+q^2-k^2)\(2*k^2)-1);
    my(hi=(sqrtint(4*k^3*q*upper+D)+q^2-k^2)\(2*k^2)+1);
    for(j=1,2,
      my(c=chinese(fixed,root^j),step=c.mod);
      forstep(t=lo+(lift(c)-lo)%step,hi,step,
        my(B=traceB(k,q,t));if(B<Y || B>upper,next);
        total++;need(denominator(B)==1 && B%2 && B%9==0 && B%5==4,"root progression");
        if(k==3,need(B%31==12 && (q*(t-1)/k)%31==6,"independence prime"));
        my(H=(q^2-k^2)*(q^2-9*k^2),fac=factor(H)[,1],bad=0);
        foreach(fac,p,if(gcd(p,step)==1 && ((q^2-k^2)%p==0 && t%p==0 || (B^2-4)%p==0),bad=1));
        if(bad,blocked++;next);
        need(gcd(t,q^2-k^2)==1,"primitive parameter");
        my(a=lin(k,q,t));
        need(a^2-4*k^3*q*(B-2)==(q-k)^3*(q+3*k),"negative shift");
        need(a^2-4*k^3*q*(B+2)==(q+k)^3*(q-3*k),"positive shift");
        if(!issquarefree(B-2) || !issquarefree(B+2),failed++;next);
        need(!mapisdefined(by_B,B) || mapget(by_B,B)[1]!=q,"strict increase per prime");
        good++;mapput(by_B,B,[q,t])
      )
    )
  );
  need(total==blocked+failed+good && good>0,"partition of parameter counts");
  print("Variable [k,Y,raw,bad-prime residues,remaining nonsquarefree,squarefree,distinct B]: ",
    [k,Y,total,blocked,failed,good,#Vec(by_B)]);
  [total,blocked,failed,good,#Vec(by_B)]
}

run()={
  my(N=5000,L=100000);
  forstep(k=1,3,2,
    need(fixed_family(k,N,L)==if(k==1,4573,4456),"fixed sample");
    my(check=variable_family(k,10^15,[25117,28837,30697,31627]));
    need(check==if(k==1,[3023,801,143,2079,2079],[20,8,1,11,11]),"variable-prime sample")
  );
  foreach([[1,7,72,19,372],[3,7,100,67,640]],v,
    my(k=v[1],p=v[2],t=v[3],q=v[4],z=v[5],B=traceB(k,p,t),a=lin(k,p,t),b=lin(k,q,z));
    need(B==traceB(k,q,z) && (q*a)^2-p*q*b^2==q*(q*delta(k,p)-p*delta(k,q)),"two-prime collision");
    need(q*delta(k,p)!=p*delta(k,q),"nonzero collision norm")
  );
  print("All squarefree-family checks passed.")
}
default(realprecision,22);
iferr(run(),E,print("FAILED: ",E);quit(1));
quit(0);
